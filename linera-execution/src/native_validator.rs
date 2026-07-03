// ----------------------------------------------------
// Nexus: Native Validator
// ----------------------------------------------------
use once_cell::sync::Lazy;
use rayon::prelude::*;
use serde_json::Value;
use std::collections::HashMap;
use std::sync::RwLock;
use std::fmt::Write;
use linera_base::hex;

// Cryptographic Primitives 
use bellperson::groth16::Proof;
use blstrs::{Bls12, Scalar, G1Affine, G2Affine, G1Projective};
use group::GroupEncoding;
use pairing::{MultiMillerLoop, Engine, MillerLoopResult};
use bellperson::SynthesisError;

// Sparse Merkle Tree
use sparse_merkle_tree::{CompiledMerkleProof, H256};
use sparse_merkle_tree::traits::Hasher;
use sha2::{Sha256, Digest};
use std::ops::Neg;

// Linera dependencies
use linera_views::context::Context;
use crate::ExecutionRuntimeContext;
use graphql_parser::query::{parse_query, Definition, OperationDefinition, Selection, Value as GqlValue};

// --- 1. NATIVE RUST CACHE STRUCTS ---
#[derive(Debug, Clone)]
pub struct NativeMerkleRule {
    pub rule_type: u8,
    pub idx_field: String,
    pub path_field: String,
    pub root_field: String,
    pub hash_target: String,
}

#[derive(Debug, Clone)]
pub struct NativeZkParameters {
    pub vk_id: String,
    pub inputs_csv: String,
    pub proof_field: String,
    pub alpha_g1: [u8; 48],
    pub beta_g2: [u8; 96],
    pub gamma_g2: [u8; 96],
    pub delta_g2: [u8; 96],
    pub ic_matrix: Vec<[u8; 48]>,
}

#[derive(Debug, Clone)]
pub struct NativeTxRules {
    //pub tx_type: String,
    pub zk_config: Option<NativeZkParameters>,
    pub merkle_rules: Vec<NativeMerkleRule>,
}

#[derive(Debug, Clone)]
pub struct CachedApp {
    pub wasm_hash: String,
    pub tx_rules: HashMap<String, NativeTxRules>,
}

pub static RULE_CACHE: Lazy<RwLock<HashMap<crate::ApplicationId, CachedApp>>> = 
    Lazy::new(|| RwLock::new(HashMap::new()));

pub async fn validate_transaction<C>(
    system: &crate::system::SystemExecutionStateView<C>,
    application_id: crate::ApplicationId,
    payload: &[u8],
) -> Result<bool, anyhow::Error>
where
    C: Context + Clone + Send + Sync + 'static,
    C::Extra: ExecutionRuntimeContext,
{
    // ==========================================
    // STEP 1: CACHE & APP VERIFICATION
    // ==========================================
    let desc_blob_id = application_id.description_blob_id();
    let blob_content = system.read_blob_content(desc_blob_id).await?;
    let description = bcs::from_bytes::<crate::ApplicationDescription>(blob_content.bytes())?;
    
    let wasm_blob_id = description.module_id.bytecode_blob_ids()
        .first()
        .cloned()
        .ok_or_else(|| anyhow::anyhow!("No Wasm bytecode found"))?;
        
    let current_wasm_hash = wasm_blob_id.hash.to_string();

    let needs_extraction = {
        let cache = RULE_CACHE.read().unwrap();
        match cache.get(&application_id) {
            Some(cached_app) => cached_app.wasm_hash != current_wasm_hash,
            None => true,
        }
    };

    if needs_extraction {
        tracing::info!("🔄 CACHE MISS/UPGRADE: Extracting rules for App [{}]", application_id);
        let wasm_blob = system.read_blob_content(wasm_blob_id).await?;
        let wasm_bytes = zstd::stream::decode_all(wasm_blob.bytes())?;
        extract_and_cache_rules(application_id, current_wasm_hash.clone(), &wasm_bytes)?;
    }

    let cache = RULE_CACHE.read().unwrap();
    let app_rules = cache.get(&application_id).unwrap();

    if app_rules.tx_rules.is_empty() {
        tracing::info!("⏭️ APP BYPASS: App [{}] has no rules. Passing transaction to standard WASM.", application_id);
        return Ok(true); 
    }

    // ==========================================
    // STEP 2: SMART PASS-THROUGH
    // ==========================================
    let payload_str = match String::from_utf8(payload.to_vec()) {
        Ok(s) => s,
        Err(_) => {
            tracing::info!("⏭️ BYPASS: Payload is not UTF-8 (Likely BCS). Passing to standard WASM.");
            return Ok(true); 
        }
    };

    let outer_json: serde_json::Value = match serde_json::from_str(&payload_str) {
        Ok(v) => v,
        Err(_) => {
            tracing::info!("⏭️ BYPASS: Payload is not JSON. Passing to standard WASM.");
            return Ok(true); 
        }
    };

    // ==========================================
    // STEP 3: STRICT GRAPHQL AST EXTRACTION
    // ==========================================
    let mut txns: Vec<serde_json::Value> = Vec::new();

    if let Some(query_str) = outer_json.get("query").and_then(|q| q.as_str()) {
        
        let ast = match parse_query::<&str>(query_str) {
            Ok(doc) => doc,
            Err(_) => {
                tracing::info!("⏭️ BYPASS: Malformed GraphQL syntax. Passing through.\n   📦 FULL RAW PAYLOAD: {}", payload_str);
                return Ok(true);
            }
        };

        for def in ast.definitions {
            if let Definition::Operation(OperationDefinition::Mutation(mutation)) = def {
                for item in mutation.selection_set.items {
                    if let Selection::Field(field) = item {
                        
                        // ----------------------------------------------------
                        // PATH A: BATCHED PAYLOAD (Your current JSON array)
                        // ----------------------------------------------------
                        if field.name == "batch" {
                            for (arg_name, arg_value) in field.arguments {
                                if arg_name == "payload" {
                                    if let GqlValue::String(s) = arg_value {
                                        let sanitized = s.replace('\\', "");
                                        if let Ok(parsed_data) = serde_json::from_str::<serde_json::Value>(&sanitized) {
                                            if let Some(array) = parsed_data.as_array() {
                                                txns.extend(array.clone());
                                                tracing::info!("✅ Extracted BATCH of {} transactions", array.len());
                                            }
                                        }
                                    }
                                }
                            }
                        } 
                        // ----------------------------------------------------
                        // PATH B: SINGLE NATIVE MUTATION (e.g. commitCash)
                        // ----------------------------------------------------
                        else {
                            // 1. Capitalize first letter (commitCash -> CommitCash)
                            // FIX: Use .to_string() instead of .clone() to convert &str to String
                            let mut tx_type = field.name.to_string();
                            if let Some(first) = tx_type.get_mut(0..1) {
                                first.make_ascii_uppercase();
                            }

                            let mut tx_data = serde_json::Map::new();

                            // 2. Extract arguments and convert to snake_case
                            for (arg_name, arg_value) in field.arguments {
                                // Convert "newRoot" -> "new_root" to match WASM structs
                                let snake_arg: String = arg_name.chars().enumerate().map(|(i, c)| {
                                    if c.is_uppercase() && i > 0 {
                                        format!("_{}", c.to_lowercase())
                                    } else {
                                        c.to_lowercase().to_string()
                                    }
                                }).collect();

                                // Extract the value safely (handles Strings and Ints/Enums passed as raw text)
                                let val_str = match arg_value {
                                    GqlValue::String(s) => s,
                                    GqlValue::Int(i) => i.as_i64().unwrap().to_string(),
                                    // FIX: Add .to_string() so it matches the owned String type of the other arms
                                    GqlValue::Enum(e) => e.to_string(), 
                                    _ => continue,
                                };

                                tx_data.insert(snake_arg, serde_json::Value::String(val_str));
                            }

                            // 3. Wrap it in the standard format {"CommitCash": { "new_root": "..." }}
                            // tx_type is now an owned String, so insert() will compile perfectly
                            let mut wrapper = serde_json::Map::new();
                            wrapper.insert(tx_type, serde_json::Value::Object(tx_data));
                            
                            tracing::info!("✅ Extracted SINGLE native mutation: [{}]", field.name);
                            txns.push(serde_json::Value::Object(wrapper));
                        }
                    }
                }
            }
        }

        // If it was a valid query but no transactions were extracted, pass it through.
        if txns.is_empty() {
            tracing::info!("⏭️ BYPASS: Valid GraphQL, but no recognizable ZK mutations found. Passing through.");
            return Ok(true);
        }

    } else {
        tracing::info!("⏭️ BYPASS: JSON payload missing 'query' field. Passing through.");
        return Ok(true); 
    };

    tracing::info!("✅ Ready to validate {} total strict ZK transactions", txns.len());

    // ==========================================
    // STEP 4: PARALLEL THREAD POOL VALIDATION 
    // ==========================================
    let all_valid = txns.par_iter().enumerate().all(|(tx_index, txn_wrapper)| {
        let mut log_block = String::new();
        
        writeln!(&mut log_block, "\n==================================================").unwrap();
        writeln!(&mut log_block, "🔍 VALIDATING TX #{}", tx_index).unwrap();

        let (tx_type, tx_data) = match txn_wrapper.as_object().and_then(|obj| obj.into_iter().next()) {
            Some((k, v)) => (k, v),
            None => {
                writeln!(&mut log_block, "❌ FAILED: Malformed JSON object.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }
        };

        writeln!(&mut log_block, "🎯 TX TYPE: [{}]", tx_type).unwrap();

        let rules = match app_rules.tx_rules.get(tx_type) {
            Some(r) => r,
            None => {
                writeln!(&mut log_block, " ⚠️ BYPASS: No rules found in WASM for Tx [{}] (Empty Rule Set).", tx_type).unwrap();
                tracing::info!("{}", log_block);
                return true; 
            }
        };

        let tx_map = match tx_data.as_object() {
            Some(map) => map,
            None => {
                writeln!(&mut log_block, "❌ FAILED: Transaction data is not a JSON object.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }
        };

        // 1. MERKLE CHECKS
        for (m_idx, m_rule) in rules.merkle_rules.iter().enumerate() {
            writeln!(&mut log_block, "   --------------------------------------------------").unwrap();
            let rule_type_str = if m_rule.rule_type == 0 { "BY_FIELD" } else { "BY_VALUE" };
            writeln!(&mut log_block, "   🌳 MERKLE RULE {} [{}]", m_idx, rule_type_str).unwrap();

            let root_hex = tx_data.get(&m_rule.root_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            let path_hex = tx_data.get(&m_rule.path_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            let idx_hex = tx_data.get(&m_rule.idx_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            
            let leaf_hex = if m_rule.rule_type == 0 {
                tx_data.get(&m_rule.hash_target).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON")
            } else {
                m_rule.hash_target.as_str() 
            };

            if root_hex == "MISSING_IN_JSON" || path_hex == "MISSING_IN_JSON" || idx_hex == "MISSING_IN_JSON" || leaf_hex == "MISSING_IN_JSON" {
                writeln!(&mut log_block, "      ❌ MERKLE REJECTED: Required fields missing from payload.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }

            writeln!(&mut log_block, "      [Merkle Inputs for Rule {}]:", m_idx).unwrap();
            writeln!(&mut log_block, "      -> Expected Root: {}", root_hex).unwrap();
            writeln!(&mut log_block, "      -> Leaf Hash:     {}", leaf_hex).unwrap();
            writeln!(&mut log_block, "      -> Key (Idx):     {}", idx_hex).unwrap();
            writeln!(&mut log_block, "      -> Path Data:     {}...", &path_hex.chars().take(64).collect::<String>()).unwrap();

            if !verify_path_ex2(root_hex.to_string(), leaf_hex.to_string(), idx_hex.to_string(), path_hex.to_string()) {
                writeln!(&mut log_block, "      ❌ MERKLE VERIFICATION FAILED on Rule {} (Crypto Mismatch)", m_idx).unwrap();
                tracing::error!("{}", log_block);
                return false;
            } else {
                writeln!(&mut log_block, "      ✅ MERKLE PASSED").unwrap();
            }
        }

        // 2. ZK CHECKS
        if let Some(zk) = &rules.zk_config {
            if !zk.vk_id.is_empty() && !zk.proof_field.is_empty() {
                writeln!(&mut log_block, "   --------------------------------------------------").unwrap();
                writeln!(&mut log_block, "   🛡️ ZK CHECK ACTIVE (vk: {})", zk.vk_id).unwrap();
                
                let proof_hex = tx_data.get(&zk.proof_field).and_then(|v| v.as_str());
                
                if let Some(proof_hex) = proof_hex {
                    let proof_res = parse_proof(proof_hex);
                    let public_inputs_res = parse_inputs(&zk.inputs_csv, tx_map);
                    
                    if proof_res.is_err() || public_inputs_res.is_err() {
                        writeln!(&mut log_block, "      ❌ ZK REJECTED: Failed to parse proof or inputs.").unwrap();
                        tracing::error!("{}", log_block);
                        return false;
                    }

                    let proof = proof_res.unwrap();
                    let public_inputs = public_inputs_res.unwrap();
                    
                    writeln!(&mut log_block, "      [ZK Inputs]:").unwrap();
                    writeln!(&mut log_block, "      -> Proof Hex: {}...", &proof_hex.chars().take(64).collect::<String>()).unwrap();
                    for (i, p_in) in public_inputs.iter().enumerate() {
                        writeln!(&mut log_block, "      -> Public Input [{}]: {:?}", i, p_in).unwrap(); 
                    }
                    
                    match verify_proof_direct(&proof, &public_inputs, &zk.alpha_g1, &zk.beta_g2, &zk.gamma_g2, &zk.delta_g2, &zk.ic_matrix) {
                        Ok(true) => {
                            writeln!(&mut log_block, "      ✅ ZK PROOF PASSED").unwrap();
                        },
                        Ok(false) => {
                            writeln!(&mut log_block, "      ❌ ZK VERIFICATION FAILED: Pairing check evaluated to false.").unwrap();
                            tracing::error!("{}", log_block);
                            return false;
                        },
                        Err(e) => {
                            writeln!(&mut log_block, "      ❌ ZK ENGINE ERROR: {:?}", e).unwrap();
                            tracing::error!("{}", log_block);
                            return false;
                        }
                    }
                } else {
                    writeln!(&mut log_block, "      ❌ ZK REJECTED: Proof field '{}' missing from payload.", zk.proof_field).unwrap();
                    tracing::error!("{}", log_block);
                    return false;
                }
            } else {
                writeln!(&mut log_block, "   ⏭️ BYPASS: ZK config identified but vk_id/proof_field is empty.").unwrap();
            }
        }

        writeln!(&mut log_block, "==================================================").unwrap();
        tracing::info!("{}", log_block);
        true 
    });

    Ok(all_valid)
}
/*
pub async fn validate_transaction<C>(
    system: &crate::system::SystemExecutionStateView<C>,
    application_id: crate::ApplicationId,
    payload: &[u8],
) -> Result<bool, anyhow::Error>
where
    C: Context + Clone + Send + Sync + 'static,
    C::Extra: ExecutionRuntimeContext,
{
    // STEP 1: CACHE & APP VERIFICATION
    let desc_blob_id = application_id.description_blob_id();
    let blob_content = system.read_blob_content(desc_blob_id).await?;
    let description = bcs::from_bytes::<crate::ApplicationDescription>(blob_content.bytes())?;
    
    let wasm_blob_id = description.module_id.bytecode_blob_ids()
        .first()
        .cloned()
        .ok_or_else(|| anyhow::anyhow!("No Wasm bytecode found"))?;
        
    let current_wasm_hash = wasm_blob_id.hash.to_string();

    let needs_extraction = {
        let cache = RULE_CACHE.read().unwrap();
        match cache.get(&application_id) {
            Some(cached_app) => cached_app.wasm_hash != current_wasm_hash,
            None => true,
        }
    };

    if needs_extraction {
        tracing::info!("🔄 CACHE MISS/UPGRADE: Extracting rules for App [{}]", application_id);
        let wasm_blob = system.read_blob_content(wasm_blob_id).await?;
        let wasm_bytes = zstd::stream::decode_all(wasm_blob.bytes())?;
        extract_and_cache_rules(application_id, current_wasm_hash.clone(), &wasm_bytes)?;
    }

    let cache = RULE_CACHE.read().unwrap();
    let app_rules = cache.get(&application_id).unwrap();

    if app_rules.tx_rules.is_empty() {
        tracing::info!("⏭️ APP BYPASS: App [{}] has no rules. Passing transaction to standard WASM.", application_id);
        return Ok(true); 
    }

    // ==========================================
    // STEP 2: SMART PASS-THROUGH & GRAPHQL EXTRACTOR
    // ==========================================
    // 1. If it's not UTF-8, it's standard binary (BCS). Pass it through.
    let payload_str = match String::from_utf8(payload.to_vec()) {
        Ok(s) => s,
        Err(_) => {
            tracing::info!("⏭️ BYPASS: Payload is not UTF-8 (Likely BCS). Passing to standard WASM.");
            return Ok(true); 
        }
    };

    // 2. If it's not JSON, pass it through.
    let outer_json: serde_json::Value = match serde_json::from_str(&payload_str) {
        Ok(v) => v,
        Err(_) => {
            tracing::info!("⏭️ BYPASS: Payload is not JSON. Passing to standard WASM.");
            return Ok(true); 
        }
    };

    // 3. Extract the transactions dynamically (NO REGEX)
    let txns: Vec<serde_json::Value> = if let Some(query_str) = outer_json.get("query").and_then(|q| q.as_str()) {
        
        let is_mutation = query_str.trim_start().starts_with("mutation");

        if is_mutation && query_str.contains("batch") && query_str.contains("payload") {
            
            let start = query_str.find('[');
            let end = query_str.rfind(']');

            if let (Some(s), Some(e)) = (start, end) {
                let raw_inner_payload = &query_str[s..=e];
                
                // 🔍 LOG: Exactly what the GraphQL layer handed us
                tracing::info!("🔍 DEBUG RAW PAYLOAD: {}", raw_inner_payload);

                // NUCLEAR UNESCAPE: Strips the garbage escaping injected by GraphQL
                let sanitized_payload = raw_inner_payload.replace('\\', "");

                // ✨ LOG: What the JSON parser is actually going to evaluate
                tracing::info!("✨ DEBUG CLEANED PAYLOAD: {}", sanitized_payload);

                match serde_json::from_str::<serde_json::Value>(&sanitized_payload) {
                    Ok(parsed_data) => {
                        if let Some(array) = parsed_data.as_array() {
                            array.clone()
                        } else {
                            tracing::error!("❌ REJECTED: Batch payload found, but inner JSON is not an array.");
                            return Ok(false);
                        }
                    },
                    Err(e) => {
                        tracing::error!("❌ REJECTED: Batch payload found but invalid JSON: {}", e);
                        return Ok(false); 
                    }
                }
            } else {
                tracing::info!("⏭️ BYPASS: Keywords found, but no array structure. Passing to standard WASM.");
                return Ok(true);
            }
        } else {
            tracing::info!("⏭️ BYPASS: Standard network operation detected. Passing through.\n   📦 FULL RAW PAYLOAD: {}", payload_str);
            return Ok(true); 
        }
    } else {
        tracing::info!("⏭️ BYPASS: JSON payload missing 'query' field. Passing through.\n   📦 FULL RAW PAYLOAD: {}", payload_str);
        return Ok(true); 
    };

    tracing::info!("✅ Successfully extracted {} strict ZK transactions", txns.len());

    // ==========================================
    // STEP 3: PARALLEL THREAD POOL VALIDATION 
    // ==========================================
    let all_valid = txns.par_iter().enumerate().all(|(tx_index, txn_wrapper)| {
        let mut log_block = String::new();
        
        writeln!(&mut log_block, "\n==================================================").unwrap();
        writeln!(&mut log_block, "🔍 VALIDATING TX #{}", tx_index).unwrap();

        let (tx_type, tx_data) = match txn_wrapper.as_object().and_then(|obj| obj.into_iter().next()) {
            Some((k, v)) => (k, v),
            None => {
                writeln!(&mut log_block, "❌ FAILED: Malformed JSON object.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }
        };

        writeln!(&mut log_block, "🎯 TX TYPE: [{}]", tx_type).unwrap();

        // ⚠️ THE BYPASS: If no rules exist for this Tx, accept it safely.
        let rules = match app_rules.tx_rules.get(tx_type) {
            Some(r) => r,
            None => {
                writeln!(&mut log_block, " ⚠️ BYPASS: No rules found in WASM for Tx [{}] (Empty Rule Set).", tx_type).unwrap();
                tracing::info!("{}", log_block);
                return true; 
            }
        };

        let tx_map = match tx_data.as_object() {
            Some(map) => map,
            None => {
                writeln!(&mut log_block, "❌ FAILED: Transaction data is not a JSON object.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }
        };

        // 1. MERKLE CHECKS
        for (m_idx, m_rule) in rules.merkle_rules.iter().enumerate() {
            writeln!(&mut log_block, "   --------------------------------------------------").unwrap();
            let rule_type_str = if m_rule.rule_type == 0 { "BY_FIELD" } else { "BY_VALUE" };
            writeln!(&mut log_block, "   🌳 MERKLE RULE {} [{}]", m_idx, rule_type_str).unwrap();

            let root_hex = tx_data.get(&m_rule.root_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            let path_hex = tx_data.get(&m_rule.path_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            let idx_hex = tx_data.get(&m_rule.idx_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            
            let leaf_hex = if m_rule.rule_type == 0 {
                tx_data.get(&m_rule.hash_target).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON")
            } else {
                m_rule.hash_target.as_str() 
            };

            if root_hex == "MISSING_IN_JSON" || path_hex == "MISSING_IN_JSON" || idx_hex == "MISSING_IN_JSON" || leaf_hex == "MISSING_IN_JSON" {
                writeln!(&mut log_block, "      ❌ MERKLE REJECTED: Required fields missing from payload.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }

            // EXHAUSTIVE MERKLE LOGGING
            writeln!(&mut log_block, "      [Merkle Inputs for Rule {}]:", m_idx).unwrap();
            writeln!(&mut log_block, "      -> Expected Root: {}", root_hex).unwrap();
            writeln!(&mut log_block, "      -> Leaf Hash:     {}", leaf_hex).unwrap();
            writeln!(&mut log_block, "      -> Key (Idx):     {}", idx_hex).unwrap();
            writeln!(&mut log_block, "      -> Path Data:     {}...", &path_hex.chars().take(64).collect::<String>()).unwrap();

            if !verify_path_ex2(root_hex.to_string(), leaf_hex.to_string(), idx_hex.to_string(), path_hex.to_string()) {
                writeln!(&mut log_block, "      ❌ MERKLE VERIFICATION FAILED on Rule {} (Crypto Mismatch)", m_idx).unwrap();
                tracing::error!("{}", log_block);
                return false;
            } else {
                writeln!(&mut log_block, "      ✅ MERKLE PASSED").unwrap();
            }
        }

        // 2. ZK CHECKS (OPTIONAL & SAFE)
        if let Some(zk) = &rules.zk_config {
            if !zk.vk_id.is_empty() && !zk.proof_field.is_empty() {
                writeln!(&mut log_block, "   --------------------------------------------------").unwrap();
                writeln!(&mut log_block, "   🛡️ ZK CHECK ACTIVE (vk: {})", zk.vk_id).unwrap();
                
                let proof_hex = tx_data.get(&zk.proof_field).and_then(|v| v.as_str());
                
                if let Some(proof_hex) = proof_hex {
                    let proof_res = parse_proof(proof_hex);
                    let public_inputs_res = parse_inputs(&zk.inputs_csv, tx_map);
                    
                    if proof_res.is_err() || public_inputs_res.is_err() {
                        writeln!(&mut log_block, "      ❌ ZK REJECTED: Failed to parse proof or inputs.").unwrap();
                        tracing::error!("{}", log_block);
                        return false;
                    }

                    let proof = proof_res.unwrap();
                    let public_inputs = public_inputs_res.unwrap();
                    
                    // EXHAUSTIVE ZK LOGGING
                    writeln!(&mut log_block, "      [ZK Inputs]:").unwrap();
                    writeln!(&mut log_block, "      -> Proof Hex: {}...", &proof_hex.chars().take(64).collect::<String>()).unwrap();
                    for (i, p_in) in public_inputs.iter().enumerate() {
                        writeln!(&mut log_block, "      -> Public Input [{}]: {:?}", i, p_in).unwrap(); 
                    }
                    
                    match verify_proof_direct(&proof, &public_inputs, &zk.alpha_g1, &zk.beta_g2, &zk.gamma_g2, &zk.delta_g2, &zk.ic_matrix) {
                        Ok(true) => {
                            writeln!(&mut log_block, "      ✅ ZK PROOF PASSED").unwrap();
                        },
                        Ok(false) => {
                            writeln!(&mut log_block, "      ❌ ZK VERIFICATION FAILED: Pairing check evaluated to false.").unwrap();
                            tracing::error!("{}", log_block);
                            return false;
                        },
                        Err(e) => {
                            writeln!(&mut log_block, "      ❌ ZK ENGINE ERROR: {:?}", e).unwrap();
                            tracing::error!("{}", log_block);
                            return false;
                        }
                    }
                } else {
                    writeln!(&mut log_block, "      ❌ ZK REJECTED: Proof field '{}' missing from payload.", zk.proof_field).unwrap();
                    tracing::error!("{}", log_block);
                    return false;
                }
            } else {
                writeln!(&mut log_block, "   ⏭️ BYPASS: ZK config identified but vk_id/proof_field is empty.").unwrap();
            }
        }

        writeln!(&mut log_block, "==================================================").unwrap();
        tracing::info!("{}", log_block);
        true 
    });

    Ok(all_valid)
}
*/


// --- 3. WASM EXTRACTION ENGINE ---
fn extract_and_cache_rules(app_id: crate::ApplicationId, wasm_hash: String, wasm_bytes: &[u8]) -> Result<(), anyhow::Error> {
    use wasmer::{Engine, Store, Module, Instance};
    
    let mut store = Store::new(Engine::default());
    let module = Module::from_binary(&store, wasm_bytes)?;
    
    let mut import_object = wasmer::Imports::new();
    for import_ty in module.imports() {
        if let wasmer::ExternType::Function(func_ty) = import_ty.ty() {
            let results = func_ty.results().to_vec();
            let func = wasmer::Function::new(&mut store, func_ty.clone(), move |_| {
                let mut ret = Vec::new();
                for ty in &results {
                    ret.push(match *ty {
                        wasmer::Type::I64 => wasmer::Value::I64(0),
                        wasmer::Type::F32 => wasmer::Value::F32(0.0),
                        wasmer::Type::F64 => wasmer::Value::F64(0.0),
                        _ => wasmer::Value::I32(0),
                    });
                }
                Ok(ret)
            });
            import_object.define(import_ty.module(), import_ty.name(), func);
        }
    }

    let instance = Instance::new(&mut store, &module, &import_object)?;
    let mut extracted_app_rules = HashMap::new();

    for (name, export) in instance.exports.iter() {
        if name.starts_with("export_rules_") {
            let tx_type = name
                .trim_start_matches("export_rules_")
                .trim_end_matches("Payload");
            
            if let wasmer::Extern::Function(func) = export {
                if let Ok(result) = func.call(&mut store, &[]) {
                    let ptr = result[0].i32().unwrap() as u32;

                    if ptr != 0 {
                        if let Ok(memory) = instance.exports.get_memory("memory") {
                            let view = memory.view(&store);
                            let mut export_buf = [0u8; std::mem::size_of::<WasmTxRulesExport>()];
                            
                            if view.read(ptr as u64, &mut export_buf).is_ok() {
                                let rules: WasmTxRulesExport = unsafe { std::mem::transmute(export_buf) };
                                
                                let mut log_block = String::new();
                                writeln!(&mut log_block, "\n==================================================").unwrap();
                                writeln!(&mut log_block, "🎯 TRANSACTION TYPE: [{}]", tx_type).unwrap();
                                writeln!(&mut log_block, "==================================================").unwrap();

                                let mut native_zk = None;
                                if rules.zk_ptr != 0 {
                                    let mut zk_buf = [0u8; std::mem::size_of::<WasmZkParameters>()];
                                    if view.read(rules.zk_ptr as u64, &mut zk_buf).is_ok() {
                                        let zk: WasmZkParameters = unsafe { std::mem::transmute(zk_buf) };
                                        
                                        let mut ic_matrix = Vec::with_capacity(zk.ic_len as usize);
                                        for j in 0..zk.ic_len {
                                            let arr = read_wasm_array::<48>(&view, zk.ic_ptr + (j * 48));
                                            ic_matrix.push(arr);
                                        }

                                        let n_zk = NativeZkParameters {
                                            vk_id: read_wasm_string(&view, zk.vk_id_ptr),
                                            inputs_csv: read_wasm_string(&view, zk.inputs_csv_ptr),
                                            proof_field: read_wasm_string(&view, zk.proof_field_ptr),
                                            alpha_g1: read_wasm_array::<48>(&view, zk.alpha_g1_ptr),
                                            beta_g2: read_wasm_array::<96>(&view, zk.beta_g2_ptr),
                                            gamma_g2: read_wasm_array::<96>(&view, zk.gamma_g2_ptr),
                                            delta_g2: read_wasm_array::<96>(&view, zk.delta_g2_ptr),
                                            ic_matrix,
                                        };

                                        writeln!(&mut log_block, "🛡️  #[zk_check] IDENTIFIED").unwrap();
                                        writeln!(&mut log_block, "   -> vk_id:       '{}'", n_zk.vk_id).unwrap();
                                        writeln!(&mut log_block, "   -> inputs_csv:  '{}'", n_zk.inputs_csv).unwrap();
                                        writeln!(&mut log_block, "   -> proof_field: '{}'", n_zk.proof_field).unwrap();
                                        writeln!(&mut log_block, "   -> alpha_g1:    {:?}", n_zk.alpha_g1).unwrap();
                                        writeln!(&mut log_block, "   -> beta_g2:     {:?}", n_zk.beta_g2).unwrap();
                                        writeln!(&mut log_block, "   -> gamma_g2:    {:?}", n_zk.gamma_g2).unwrap();
                                        writeln!(&mut log_block, "   -> delta_g2:    {:?}", n_zk.delta_g2).unwrap();
                                        
                                        writeln!(&mut log_block, "   -> ic matrix (Len: {}):", n_zk.ic_matrix.len()).unwrap();
                                        for (j, ic) in n_zk.ic_matrix.iter().enumerate() {
                                            writeln!(&mut log_block, "      ic[{}]: {:?}", j, ic).unwrap();
                                        }
                                        native_zk = Some(n_zk);
                                    }
                                }

                                writeln!(&mut log_block, "--------------------------------------------------").unwrap();
                                writeln!(&mut log_block, "🌳 MERKLE RULES: (Count: {})", rules.merkle_len).unwrap();

                                let mut native_merkle = Vec::with_capacity(rules.merkle_len as usize);
                                const RULE_SIZE: u64 = std::mem::size_of::<WasmMerkleRule>() as u64;
                                
                                for i in 0..rules.merkle_len {
                                    let mut rule_buf = [0u8; RULE_SIZE as usize];
                                    let offset = (rules.merkle_ptr as u64) + (i as u64 * RULE_SIZE);
                                    
                                    if view.read(offset, &mut rule_buf).is_ok() {
                                        let rule: WasmMerkleRule = unsafe { std::mem::transmute(rule_buf) };
                                        let n_merkle = NativeMerkleRule {
                                            rule_type: rule.rule_type,
                                            idx_field: read_wasm_string(&view, rule.idx_ptr),
                                            path_field: read_wasm_string(&view, rule.path_ptr),
                                            root_field: read_wasm_string(&view, rule.root_ptr),
                                            hash_target: read_wasm_string(&view, rule.hash_ptr),
                                        };
                                        
                                        let macro_name = if n_merkle.rule_type == 0 { "#[merkle_check_by_field]" } else { "#[merkle_check_by_value]" };
                                        writeln!(&mut log_block, "   ✅ [Rule {}] {}", i, macro_name).unwrap();
                                        writeln!(&mut log_block, "      -> idx:  '{}'", n_merkle.idx_field).unwrap();
                                        writeln!(&mut log_block, "      -> path: '{}'", n_merkle.path_field).unwrap();
                                        writeln!(&mut log_block, "      -> root: '{}'", n_merkle.root_field).unwrap();
                                        writeln!(&mut log_block, "      -> hash: '{}'", n_merkle.hash_target).unwrap();

                                        native_merkle.push(n_merkle);
                                    }
                                }

                                writeln!(&mut log_block, "==================================================").unwrap();
                                tracing::info!("{}", log_block);

                                extracted_app_rules.insert(tx_type.to_string(), NativeTxRules {
                                    //tx_type: tx_type.to_string(),
                                    zk_config: native_zk,
                                    merkle_rules: native_merkle,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    let mut cache = RULE_CACHE.write().unwrap();
    cache.insert(app_id, CachedApp { wasm_hash, tx_rules: extracted_app_rules });
    tracing::info!("✅ Rules cached for App [{}]", app_id);
    Ok(())
}


// --- 5. WASM MEMORY HELPERS & MACRO STRUCTS ---
#[repr(C)] #[derive(Clone, Copy)] pub struct WasmMerkleRule { pub rule_type: u8, _padding: [u8; 3], pub root_ptr: u32, pub hash_ptr: u32, pub path_ptr: u32, pub idx_ptr: u32 }
#[repr(C)] #[derive(Clone, Copy)] pub struct WasmZkParameters { pub vk_id_ptr: u32, pub inputs_csv_ptr: u32, pub proof_field_ptr: u32, pub alpha_g1_ptr: u32, pub beta_g2_ptr: u32, pub gamma_g2_ptr: u32, pub delta_g2_ptr: u32, pub ic_ptr: u32, pub ic_len: u32 }
#[repr(C)] #[derive(Clone, Copy)] pub struct WasmTxRulesExport { pub tx_name_ptr: u32, pub merkle_ptr: u32, pub merkle_len: u32, pub zk_ptr: u32 }

fn read_wasm_string(view: &wasmer::MemoryView, start_ptr: u32) -> String {
    if start_ptr == 0 { return String::new(); }
    let mut result = Vec::new();
    let mut curr_ptr = start_ptr as u64;
    let mut buf = [0u8; 1];
    while view.read(curr_ptr, &mut buf).is_ok() && buf[0] != 0 {
        result.push(buf[0]);
        curr_ptr += 1;
        if result.len() > 1024 { break; } 
    }
    String::from_utf8_lossy(&result).to_string()
}

fn read_wasm_array<const N: usize>(view: &wasmer::MemoryView, start_ptr: u32) -> [u8; N] {
    let mut buf = [0u8; N];
    if start_ptr != 0 { let _ = view.read(start_ptr as u64, &mut buf); }
    buf
}


// --- 6. CRYPTOGRAPHIC HELPERS ---
pub struct PoseidonHasher(Sha256);

impl Default for PoseidonHasher {
    fn default() -> Self { PoseidonHasher(Sha256::new()) }
}

impl Hasher for PoseidonHasher {
    fn write_h256(&mut self, h: &H256) { self.0.update(h.as_slice()); }
    fn write_byte(&mut self, b: u8) { self.0.update(&[b]); }
    fn finish(self) -> H256 {
        let final_hash_bytes: [u8; 32] = self.0.finalize().into();
        H256::from(final_hash_bytes)
    }
}

fn load_g1(bytes: &[u8; 48]) -> G1Affine {
    let mut repr = <G1Affine as GroupEncoding>::Repr::default();
    repr.as_mut().copy_from_slice(bytes);
    G1Affine::from_bytes(&repr).unwrap()
}

fn load_g2(bytes: &[u8; 96]) -> G2Affine {
    let mut repr = <G2Affine as GroupEncoding>::Repr::default();
    repr.as_mut().copy_from_slice(bytes);
    G2Affine::from_bytes(&repr).unwrap()
}

pub fn verify_proof_direct(
    proof: &Proof<Bls12>,
    public_inputs: &[Scalar],
    vk_alpha_g1: &[u8; 48],
    vk_beta_g2: &[u8; 96],
    vk_gamma_g2: &[u8; 96],
    vk_delta_g2: &[u8; 96],
    vk_ic: &[[u8; 48]], 
) -> Result<bool, SynthesisError> {
    
    if (public_inputs.len() + 1) != vk_ic.len() {
        return Err(SynthesisError::MalformedVerifyingKey);
    }

    let ic_0 = load_g1(&vk_ic[0]);
    let mut acc = G1Projective::from(ic_0);
    
    for (i, input) in public_inputs.iter().enumerate() {
        let ic_i = load_g1(&vk_ic[i + 1]);
        acc += ic_i * input;
    }
    let acc_aff = G1Affine::from(acc);

    let gamma = load_g2(vk_gamma_g2);
    let neg_gamma = gamma.neg();

    let delta = load_g2(vk_delta_g2);
    let neg_delta = delta.neg();

    let alpha = load_g1(vk_alpha_g1);
    let beta = load_g2(vk_beta_g2);
    let expected_alpha_beta = Bls12::pairing(&alpha, &beta);

    let ml_a_b = Bls12::multi_miller_loop(&[(&proof.a, &proof.b.into())]);
    let ml_c_delta = Bls12::multi_miller_loop(&[(&proof.c, &neg_delta.into())]);
    let ml_acc_gamma = Bls12::multi_miller_loop(&[(&acc_aff, &neg_gamma.into())]);

    let mut ml_all = ml_c_delta;
    ml_all += ml_a_b;
    ml_all += ml_acc_gamma;

    let actual = ml_all.final_exponentiation();

    Ok(actual == expected_alpha_beta)
}

pub fn verify_path_ex2(
    expected_root_hex: String, 
    leaf_hex: String, 
    idx_hex: String, 
    path_hex: String
) -> bool {
    let root_str = expected_root_hex.trim_start_matches("0x");
    let leaf_str = leaf_hex.trim_start_matches("0x");
    let idx_str = idx_hex.trim_start_matches("0x");
    let path_str = path_hex.trim_start_matches("0x");

    let Ok(root_vec) = hex::decode(root_str) else { return false };
    let Ok(leaf_vec) = hex::decode(leaf_str) else { return false };
    let Ok(idx_vec) = hex::decode(idx_str) else { return false };
    let Ok(path_bytes) = hex::decode(path_str) else { return false };

    if root_vec.len() != 32 || leaf_vec.len() != 32 || idx_vec.len() != 32 { return false; }

    let root_arr: [u8; 32] = root_vec.try_into().unwrap();
    let leaf_arr: [u8; 32] = leaf_vec.try_into().unwrap();
    let idx_arr: [u8; 32] = idx_vec.try_into().unwrap();

    let expected_root = H256::from(root_arr);
    let k = H256::from(idx_arr);
    let v = H256::from(leaf_arr);

    let proof = CompiledMerkleProof(path_bytes);
    proof.verify::<PoseidonHasher>(&expected_root, vec![(k, v)]).unwrap_or(false)
}

// --- 7. INPUT PARSERS ---
pub fn parse_proof(hex_str: &str) -> Result<Proof<Bls12>, anyhow::Error> {
    let clean_hex = hex_str.trim_start_matches("0x");
    let bytes = hex::decode(clean_hex).map_err(|e| anyhow::anyhow!("Proof is not valid hex: {}", e))?;
    Proof::<Bls12>::read(&bytes[..]).map_err(|e| anyhow::anyhow!("Failed to deserialize proof: {}", e))
}

fn bytes_to_scalar(bytes: &[u8]) -> Result<Scalar, anyhow::Error> {
    let arr: [u8; 32] = bytes.try_into()
        .map_err(|_| anyhow::anyhow!("Public input hex must be exactly 32 bytes"))?;
    
    Option::from(Scalar::from_bytes_le(&arr))
        .ok_or_else(|| anyhow::anyhow!("Input is NOT a valid BLS12-381 Scalar"))
}

pub fn parse_inputs(csv: &str, tx_map: &serde_json::Map<String, Value>) -> Result<Vec<Scalar>, anyhow::Error> {
    let mut scalars = Vec::new();
    for key in csv.split(',') {
        let key = key.trim();
        if key.is_empty() { continue; }
        
        let val_hex = tx_map.get(key)
            .and_then(|v| v.as_str())
            .ok_or_else(|| anyhow::anyhow!("Input key '{}' missing in JSON", key))?;
        
        let clean_hex = val_hex.trim_start_matches("0x");
        let bytes = hex::decode(clean_hex).map_err(|e| anyhow::anyhow!("Input hex decoding failed for '{}': {}", key, e))?;
        
        scalars.push(bytes_to_scalar(&bytes)?);
    }
    Ok(scalars)
}


/*
// --- TOP OF native_validator.rs ---
use once_cell::sync::Lazy;
use rayon::prelude::*;
use rayon::iter::IntoParallelRefIterator;
use serde_json::{Value, Map};
use std::collections::HashMap;
use std::sync::RwLock;
use std::fmt::Write;
use linera_base::hex;

// Cryptographic Primitives (Ensure these are in your Cargo.toml)
// --- YOUR BELLPERSON / BLSTRS STACK ---
use bellperson::groth16::{Proof, VerifyingKey};
use blstrs::{Bls12, Scalar, G1Affine, G2Affine, G1Projective};
use ff::PrimeField;
use group::GroupEncoding;
use pairing::{MultiMillerLoop, Engine, MillerLoopResult};
use bellperson::SynthesisError;

// --- YOUR SPARSE MERKLE TREE ---
use sparse_merkle_tree::{CompiledMerkleProof, H256};
use sparse_merkle_tree::traits::Hasher;
use sha2::{Sha256, Digest};

use std::ops::Neg;

// Project-specific types (Adjust these paths to your actual project structure)
use crate::{Query, ApplicationId, ApplicationDescription}; 
use crate::system::SystemExecutionStateView;
use linera_views::context::Context;
use crate::ExecutionRuntimeContext;
// If H256 and PoseidonHasher are in a specific base crate, import them:
// use linera_base::crypto::{H256, PoseidonHasher};
// use your_merkle_crate::CompiledMerkleProof;

// NOTE: Ensure your crypto primitives are imported here
// use your_crypto_crate::{G1Affine, G2Affine, Bls12, Proof, Scalar, H256, CompiledMerkleProof, GroupEncoding, etc...};

// --- 1. NATIVE RUST CACHE STRUCTS ---
#[derive(Debug, Clone)]
pub struct NativeMerkleRule {
    pub rule_type: u8,
    pub idx_field: String,
    pub path_field: String,
    pub root_field: String,
    pub hash_target: String,
}

#[derive(Debug, Clone)]
pub struct NativeZkParameters {
    pub vk_id: String,
    pub inputs_csv: String,
    pub proof_field: String,
    pub alpha_g1: [u8; 48],
    pub beta_g2: [u8; 96],
    pub gamma_g2: [u8; 96],
    pub delta_g2: [u8; 96],
    pub ic_matrix: Vec<[u8; 48]>,
}

#[derive(Debug, Clone)]
pub struct NativeTxRules {
    pub tx_type: String,
    pub zk_config: Option<NativeZkParameters>,
    pub merkle_rules: Vec<NativeMerkleRule>,
}

// --- 2. GLOBAL THREAD-SAFE CACHE ---
pub static RULE_CACHE: Lazy<RwLock<HashMap<String, HashMap<String, NativeTxRules>>>> = 
    Lazy::new(|| RwLock::new(HashMap::new()));


// --- 3. THE MAIN ENTRY POINT (Called by query_application) ---
//pub async fn validate_transaction<S>(
//    system: &S, 
pub async fn validate_transaction<C>(
    system: &crate::system::SystemExecutionStateView<C>,
    application_id: crate::ApplicationId,
    payload: &[u8], // ACCEPT THE QUERY OBJECT HERE
) -> Result<bool, anyhow::Error>
where
    C: Context + Clone + Send + Sync + 'static,
    C::Extra: ExecutionRuntimeContext,
//where
//    S: Send + Sync + crate::system::SystemApi,
{
    /*
    let bytes = if let Query::User { bytes, .. } = query {
        bytes
    } else {
        return Err(anyhow::anyhow!("Invalid query type"));
    };
    */

    // B. DECODE JSON FROM BYTES
    let payload_json = String::from_utf8(payload.to_vec())?;
    tracing::info!(payload = %payload_json, "📥 Received transaction payload");
    
    // A. FETCH BCS & GET WASM HASH
    let desc_blob_id = application_id.description_blob_id();
    let blob_content = system.read_blob_content(desc_blob_id).await?;
    let description = bcs::from_bytes::<crate::ApplicationDescription>(blob_content.bytes())?;
    
    let wasm_blob_id = description.module_id.bytecode_blob_ids()
        .first()
        .cloned()
        .ok_or_else(|| anyhow::anyhow!("No Wasm bytecode found"))?;
    
    let wasm_hash = wasm_blob_id.hash.to_string();

    // B. CHECK CACHE & EXTRACT IF MISSING
    let is_cached = { RULE_CACHE.read().unwrap().contains_key(&wasm_hash) };

    if !is_cached {
        tracing::info!("🔄 CACHE MISS: Wasm Hash [{}]. Extracting rules...", wasm_hash);
        let wasm_blob = system.read_blob_content(wasm_blob_id).await?;
        let wasm_bytes = zstd::stream::decode_all(wasm_blob.bytes())?;
        
        extract_and_cache_rules(&wasm_hash, &wasm_bytes)?;
    }

    // C. PARALLEL THREAD POOL VALIDATION
    let cache = RULE_CACHE.read().unwrap();
    let app_rules = cache.get(&wasm_hash).unwrap();
    
    let txns: Vec<Value> = serde_json::from_str(&payload_json)?;
    tracing::info!("⚡ Firing Rayon thread pool to validate {} transactions...", txns.len());

    let all_valid = txns.par_iter().enumerate().all(|(tx_index, txn_wrapper)| {
        let mut log_block = String::new();
        
        writeln!(&mut log_block, "\n==================================================").unwrap();
        writeln!(&mut log_block, "🔍 VALIDATING TX #{}", tx_index).unwrap();

        let (tx_type, tx_data) = match txn_wrapper.as_object().and_then(|obj| obj.into_iter().next()) {
            Some((k, v)) => (k, v),
            None => {
                writeln!(&mut log_block, "❌ FAILED: Malformed JSON object (no root key).").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }
        };

        writeln!(&mut log_block, "🎯 TX TYPE: [{}]", tx_type).unwrap();

        let rules = match app_rules.get(tx_type) {
            Some(r) => r,
            None => {
                writeln!(&mut log_block, "❌ FAILED: Unrecognized transaction type (Not in Wasm rules).").unwrap();
                tracing::error!("{}", log_block);
                return false; 
            }
        };

        let tx_map = match tx_data.as_object() {
            Some(map) => map,
            None => {
                writeln!(&mut log_block, "❌ FAILED: Transaction data is not a JSON object.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }
        };

        // 1. MERKLE CHECKS
        for (m_idx, m_rule) in rules.merkle_rules.iter().enumerate() {
            writeln!(&mut log_block, "   --------------------------------------------------").unwrap();
            
            let rule_type_str = if m_rule.rule_type == 0 { "BY_FIELD" } else { "BY_VALUE" };
            writeln!(&mut log_block, "   🌳 MERKLE RULE {} [{}]", m_idx, rule_type_str).unwrap();

            let root_hex = tx_data.get(&m_rule.root_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            let path_hex = tx_data.get(&m_rule.path_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            let idx_hex = tx_data.get(&m_rule.idx_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            
            let leaf_hex = if m_rule.rule_type == 0 {
                tx_data.get(&m_rule.hash_target).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON")
            } else {
                m_rule.hash_target.as_str() 
            };

            writeln!(&mut log_block, "      [Extract] IDX   (key: '{}'): {}", m_rule.idx_field, idx_hex).unwrap();
            writeln!(&mut log_block, "      [Extract] ROOT  (key: '{}'): {}", m_rule.root_field, root_hex).unwrap();
            writeln!(&mut log_block, "      [Extract] PATH  (key: '{}'): {}...", m_rule.path_field, &path_hex.chars().take(32).collect::<String>()).unwrap();
            
            if m_rule.rule_type == 0 {
                writeln!(&mut log_block, "      [Extract] HASH  (key: '{}'): {}", m_rule.hash_target, leaf_hex).unwrap();
            } else {
                writeln!(&mut log_block, "      [Extract] HASH  (Hardcoded): {}", leaf_hex).unwrap();
            }

            if root_hex == "MISSING_IN_JSON" || path_hex == "MISSING_IN_JSON" || idx_hex == "MISSING_IN_JSON" || leaf_hex == "MISSING_IN_JSON" {
                writeln!(&mut log_block, "      ❌ FAILED: Required fields missing from JSON payload.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }

            if !verify_path_ex2(root_hex.to_string(), leaf_hex.to_string(), idx_hex.to_string(), path_hex.to_string()) {
                writeln!(&mut log_block, "      ❌ FAILED: verify_path_ex2 returned false (Crypto mismatch).").unwrap();
                tracing::error!("{}", log_block);
                return false;
            } else {
                writeln!(&mut log_block, "      ✅ PASSED: Merkle Proof Valid").unwrap();
            }
        }

        // 2. ZK CHECKS (FULLY UNCOMMENTED AND ACTIVE)
        if let Some(zk) = &rules.zk_config {
            writeln!(&mut log_block, "   --------------------------------------------------").unwrap();
            writeln!(&mut log_block, "   🛡️ ZK CHECK").unwrap();
            
            let proof_hex = tx_data.get(&zk.proof_field).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
            writeln!(&mut log_block, "      [Extract] PROOF (key: '{}'): {}...", zk.proof_field, &proof_hex.chars().take(32).collect::<String>()).unwrap();
            
            writeln!(&mut log_block, "      [Extract] INPUTS CSV: '{}'", zk.inputs_csv).unwrap();
            let mut all_inputs_found = true;
            for input_key in zk.inputs_csv.split(',') {
                let input_key = input_key.trim();
                if !input_key.is_empty() {
                    let val = tx_data.get(input_key).and_then(|v| v.as_str()).unwrap_or("MISSING_IN_JSON");
                    writeln!(&mut log_block, "         -> {}: {}", input_key, val).unwrap();
                    if val == "MISSING_IN_JSON" { all_inputs_found = false; }
                }
            }

            if proof_hex == "MISSING_IN_JSON" || !all_inputs_found {
                writeln!(&mut log_block, "      ❌ FAILED: Required ZK fields missing from JSON payload.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            }

            // 👉 FIRING ACTUAL ZK CRYPTOGRAPHY
            let proof: Proof<Bls12> = parse_proof(proof_hex);
            let public_inputs: Vec<Scalar> = parse_inputs(&zk.inputs_csv, tx_map);
            
            if verify_proof_direct(&proof, &public_inputs, &zk.alpha_g1, &zk.beta_g2, &zk.gamma_g2, &zk.delta_g2, &zk.ic_matrix).is_err() {
                writeln!(&mut log_block, "      ❌ FAILED: verify_proof_direct rejected the proof.").unwrap();
                tracing::error!("{}", log_block);
                return false;
            } else {
                writeln!(&mut log_block, "      ✅ PASSED: ZK Proof Valid").unwrap();
            }
        }

        writeln!(&mut log_block, "==================================================").unwrap();
        
        tracing::info!("{}", log_block);
        true 
    });

    Ok(all_valid)
}


// --- 4. THE WASM EXTRACTION ENGINE ---
fn extract_and_cache_rules(wasm_hash: &str, wasm_bytes: &[u8]) -> Result<(), anyhow::Error> {
    use wasmer::{Engine, Store, Module, Instance};
    
    let mut store = Store::new(Engine::default());
    let module = Module::from_binary(&store, wasm_bytes)?;
    
    let mut import_object = wasmer::Imports::new();
    for import_ty in module.imports() {
        if let wasmer::ExternType::Function(func_ty) = import_ty.ty() {
            let results = func_ty.results().to_vec();
            let func = wasmer::Function::new(&mut store, func_ty.clone(), move |_| {
                let mut ret = Vec::new();
                for ty in &results {
                    ret.push(match *ty {
                        wasmer::Type::I64 => wasmer::Value::I64(0),
                        wasmer::Type::F32 => wasmer::Value::F32(0.0),
                        wasmer::Type::F64 => wasmer::Value::F64(0.0),
                        _ => wasmer::Value::I32(0),
                    });
                }
                Ok(ret)
            });
            import_object.define(import_ty.module(), import_ty.name(), func);
        }
    }

    let instance = Instance::new(&mut store, &module, &import_object)?;
    let mut extracted_app_rules = HashMap::new();

    for (name, export) in instance.exports.iter() {
        if name.starts_with("export_rules_") {
            let tx_type = name.trim_start_matches("export_rules_");
            
            if let wasmer::Extern::Function(func) = export {
                if let Ok(result) = func.call(&mut store, &[]) {
                    let ptr = result[0].i32().unwrap() as u32;

                    if ptr != 0 {
                        if let Ok(memory) = instance.exports.get_memory("memory") {
                            let view = memory.view(&store);
                            let mut export_buf = [0u8; std::mem::size_of::<WasmTxRulesExport>()];
                            
                            if view.read(ptr as u64, &mut export_buf).is_ok() {
                                let rules: WasmTxRulesExport = unsafe { std::mem::transmute(export_buf) };
                                
                                let mut log_block = String::new();
                                writeln!(&mut log_block, "\n==================================================").unwrap();
                                writeln!(&mut log_block, "🎯 TRANSACTION TYPE: [{}]", tx_type).unwrap();
                                writeln!(&mut log_block, "==================================================").unwrap();

                                let mut native_zk = None;
                                if rules.zk_ptr != 0 {
                                    let mut zk_buf = [0u8; std::mem::size_of::<WasmZkParameters>()];
                                    if view.read(rules.zk_ptr as u64, &mut zk_buf).is_ok() {
                                        let zk: WasmZkParameters = unsafe { std::mem::transmute(zk_buf) };
                                        
                                        let mut ic_matrix = Vec::with_capacity(zk.ic_len as usize);
                                        for j in 0..zk.ic_len {
                                            ic_matrix.push(read_wasm_array::<48>(&view, zk.ic_ptr + (j * 48)));
                                        }

                                        let n_zk = NativeZkParameters {
                                            vk_id: read_wasm_string(&view, zk.vk_id_ptr),
                                            inputs_csv: read_wasm_string(&view, zk.inputs_csv_ptr),
                                            proof_field: read_wasm_string(&view, zk.proof_field_ptr),
                                            alpha_g1: read_wasm_array::<48>(&view, zk.alpha_g1_ptr),
                                            beta_g2: read_wasm_array::<96>(&view, zk.beta_g2_ptr),
                                            gamma_g2: read_wasm_array::<96>(&view, zk.gamma_g2_ptr),
                                            delta_g2: read_wasm_array::<96>(&view, zk.delta_g2_ptr),
                                            ic_matrix,
                                        };

                                        writeln!(&mut log_block, "🛡️  #[zk_check] IDENTIFIED").unwrap();
                                        writeln!(&mut log_block, "   -> vk_id:       '{}'", n_zk.vk_id).unwrap();
                                        writeln!(&mut log_block, "   -> inputs_csv:  '{}'", n_zk.inputs_csv).unwrap();
                                        writeln!(&mut log_block, "   -> proof_field: '{}'", n_zk.proof_field).unwrap();
                                        writeln!(&mut log_block, "   -> alpha_g1:    {:?}", n_zk.alpha_g1).unwrap();
                                        writeln!(&mut log_block, "   -> beta_g2:     {:?}", n_zk.beta_g2).unwrap();
                                        writeln!(&mut log_block, "   -> gamma_g2:    {:?}", n_zk.gamma_g2).unwrap();
                                        writeln!(&mut log_block, "   -> delta_g2:    {:?}", n_zk.delta_g2).unwrap();
                                        
                                        writeln!(&mut log_block, "   -> ic matrix (Len: {}):", n_zk.ic_matrix.len()).unwrap();
                                        for (j, ic) in n_zk.ic_matrix.iter().enumerate() {
                                            writeln!(&mut log_block, "      ic[{}]: {:?}", j, ic).unwrap();
                                        }
                                        
                                        native_zk = Some(n_zk);
                                    }
                                }

                                writeln!(&mut log_block, "--------------------------------------------------").unwrap();
                                writeln!(&mut log_block, "🌳 MERKLE RULES: (Count: {})", rules.merkle_len).unwrap();

                                let mut native_merkle = Vec::with_capacity(rules.merkle_len as usize);
                                const RULE_SIZE: u64 = std::mem::size_of::<WasmMerkleRule>() as u64;
                                
                                for i in 0..rules.merkle_len {
                                    let mut rule_buf = [0u8; RULE_SIZE as usize];
                                    let offset = (rules.merkle_ptr as u64) + (i as u64 * RULE_SIZE);
                                    
                                    if view.read(offset, &mut rule_buf).is_ok() {
                                        let rule: WasmMerkleRule = unsafe { std::mem::transmute(rule_buf) };
                                        
                                        let n_merkle = NativeMerkleRule {
                                            rule_type: rule.rule_type,
                                            idx_field: read_wasm_string(&view, rule.idx_ptr),
                                            path_field: read_wasm_string(&view, rule.path_ptr),
                                            root_field: read_wasm_string(&view, rule.root_ptr),
                                            hash_target: read_wasm_string(&view, rule.hash_ptr),
                                        };

                                        let macro_name = if n_merkle.rule_type == 0 { "#[merkle_check_by_field]" } else { "#[merkle_check_by_value]" };
                                        writeln!(&mut log_block, "   ✅ [Rule {}] {}", i, macro_name).unwrap();
                                        writeln!(&mut log_block, "      -> idx:  '{}'", n_merkle.idx_field).unwrap();
                                        writeln!(&mut log_block, "      -> path: '{}'", n_merkle.path_field).unwrap();
                                        writeln!(&mut log_block, "      -> root: '{}'", n_merkle.root_field).unwrap();
                                        writeln!(&mut log_block, "      -> hash: '{}'", n_merkle.hash_target).unwrap();

                                        native_merkle.push(n_merkle);
                                    }
                                }

                                writeln!(&mut log_block, "==================================================").unwrap();
                                tracing::info!("{}", log_block);

                                extracted_app_rules.insert(tx_type.to_string(), NativeTxRules {
                                    tx_type: tx_type.to_string(),
                                    zk_config: native_zk,
                                    merkle_rules: native_merkle,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    let mut cache = RULE_CACHE.write().unwrap();
    cache.insert(wasm_hash.to_string(), extracted_app_rules);
    tracing::info!("✅ Rules cached successfully for [{}]", wasm_hash);

    Ok(())
}


// --- 5. WASM MEMORY HELPERS & MACRO STRUCTS ---
#[repr(C)] #[derive(Clone, Copy)] pub struct WasmMerkleRule { pub rule_type: u8, _padding: [u8; 3], pub root_ptr: u32, pub hash_ptr: u32, pub path_ptr: u32, pub idx_ptr: u32 }
#[repr(C)] #[derive(Clone, Copy)] pub struct WasmZkParameters { pub vk_id_ptr: u32, pub inputs_csv_ptr: u32, pub proof_field_ptr: u32, pub alpha_g1_ptr: u32, pub beta_g2_ptr: u32, pub gamma_g2_ptr: u32, pub delta_g2_ptr: u32, pub ic_ptr: u32, pub ic_len: u32 }
#[repr(C)] #[derive(Clone, Copy)] pub struct WasmTxRulesExport { pub tx_name_ptr: u32, pub merkle_ptr: u32, pub merkle_len: u32, pub zk_ptr: u32 }

fn read_wasm_string(view: &wasmer::MemoryView, start_ptr: u32) -> String {
    if start_ptr == 0 { return String::new(); }
    let mut result = Vec::new();
    let mut curr_ptr = start_ptr as u64;
    let mut buf = [0u8; 1];
    while view.read(curr_ptr, &mut buf).is_ok() && buf[0] != 0 {
        result.push(buf[0]);
        curr_ptr += 1;
        if result.len() > 1024 { break; } 
    }
    String::from_utf8_lossy(&result).to_string()
}

fn read_wasm_array<const N: usize>(view: &wasmer::MemoryView, start_ptr: u32) -> [u8; N] {
    let mut buf = [0u8; N];
    if start_ptr != 0 { let _ = view.read(start_ptr as u64, &mut buf); }
    buf
}


// --- 6. YOUR FOOLPROOF CRYPTOGRAPHIC HELPERS ---
pub struct PoseidonHasher(Sha256);

impl Default for PoseidonHasher {
    fn default() -> Self {
        PoseidonHasher(Sha256::new()) 
    }
}

// 2. Map your internal logic to the library's strict interface
impl Hasher for PoseidonHasher {
    fn write_h256(&mut self, h: &H256) {
        self.0.update(h.as_slice()); 
    }

    fn write_byte(&mut self, b: u8) {
        self.0.update(&[b]);
    }

    fn finish(self) -> H256 {
        let final_hash_bytes: [u8; 32] = self.0.finalize().into();
        H256::from(final_hash_bytes)
    }
}

fn load_g1(bytes: &[u8; 48]) -> G1Affine {
    let mut repr = <G1Affine as GroupEncoding>::Repr::default();
    repr.as_mut().copy_from_slice(bytes);
    G1Affine::from_bytes(&repr).unwrap()
}

fn load_g2(bytes: &[u8; 96]) -> G2Affine {
    let mut repr = <G2Affine as GroupEncoding>::Repr::default();
    repr.as_mut().copy_from_slice(bytes);
    G2Affine::from_bytes(&repr).unwrap()
}

pub fn verify_proof_direct(
    proof: &Proof<Bls12>,
    public_inputs: &[Scalar],
    vk_alpha_g1: &[u8; 48],
    vk_beta_g2: &[u8; 96],
    vk_gamma_g2: &[u8; 96],
    vk_delta_g2: &[u8; 96],
    vk_ic: &[[u8; 48]], 
) -> Result<bool, SynthesisError> {
    
    if (public_inputs.len() + 1) != vk_ic.len() {
        return Err(SynthesisError::MalformedVerifyingKey);
    }

    let ic_0 = load_g1(&vk_ic[0]);
    let mut acc = G1Projective::from(ic_0);
    
    for (i, input) in public_inputs.iter().enumerate() {
        let ic_i = load_g1(&vk_ic[i + 1]);
        acc += ic_i * input;
    }
    let acc_aff = G1Affine::from(acc);

    let gamma = load_g2(vk_gamma_g2);
    let neg_gamma = gamma.neg();

    let delta = load_g2(vk_delta_g2);
    let neg_delta = delta.neg();

    let alpha = load_g1(vk_alpha_g1);
    let beta = load_g2(vk_beta_g2);
    let expected_alpha_beta = Bls12::pairing(&alpha, &beta);

    let ml_a_b = Bls12::multi_miller_loop(&[(&proof.a, &proof.b.into())]);
    let ml_c_delta = Bls12::multi_miller_loop(&[(&proof.c, &neg_delta.into())]);
    let ml_acc_gamma = Bls12::multi_miller_loop(&[(&acc_aff, &neg_gamma.into())]);

    let mut ml_all = ml_c_delta;
    ml_all += ml_a_b;
    ml_all += ml_acc_gamma;

    let actual = ml_all.final_exponentiation();

    Ok(actual == expected_alpha_beta)
}

pub fn verify_path_ex2(
    expected_root_hex: String, 
    leaf_hex: String, 
    idx_hex: String, 
    path_hex: String
) -> bool {
    let root_str = expected_root_hex.trim_start_matches("0x");
    let leaf_str = leaf_hex.trim_start_matches("0x");
    let idx_str = idx_hex.trim_start_matches("0x");
    let path_str = path_hex.trim_start_matches("0x");

    let Ok(root_vec) = hex::decode(root_str) else { return false };
    let Ok(leaf_vec) = hex::decode(leaf_str) else { return false };
    let Ok(idx_vec) = hex::decode(idx_str) else { return false };
    let Ok(path_bytes) = hex::decode(path_str) else { return false };

    if root_vec.len() != 32 || leaf_vec.len() != 32 || idx_vec.len() != 32 { 
        return false; 
    }

    let root_arr: [u8; 32] = root_vec.try_into().unwrap();
    let leaf_arr: [u8; 32] = leaf_vec.try_into().unwrap();
    let idx_arr: [u8; 32] = idx_vec.try_into().unwrap();

    let expected_root = H256::from(root_arr);
    let k = H256::from(idx_arr);
    let v = H256::from(leaf_arr);

    let proof = CompiledMerkleProof(path_bytes);
    proof.verify::<PoseidonHasher>(&expected_root, vec![(k, v)]).unwrap_or(false)
}

// --- 7. INPUT PARSERS (Hook up your specific crate implementations here) ---

pub fn parse_proof(hex_str: &str) -> Proof<Bls12> {
    let clean_hex = hex_str.trim_start_matches("0x");
    let bytes = hex::decode(clean_hex).expect("Proof is not valid hex");
    
    // Pass the byte slice directly. 
    // The 'Read' trait import allows the slice to be treated as the 'reader'.
    Proof::<Bls12>::read(&bytes[..])
        .expect("Failed to deserialize proof from bytes")
}

fn bytes_to_scalar(bytes: &[u8]) -> Scalar {
    let arr: [u8; 32] = bytes.try_into()
        .expect("Public input hex must be exactly 32 bytes");
    
    // This is the direct equivalent of the client-side `BlsScalar::from_bytes_le(...).unwrap()`
    // We use .expect() to provide a clear error message in the logs if this fails.
    Option::from(Scalar::from_bytes_le(&arr))
        .expect("Input is NOT a valid BLS12-381 Scalar - check the GraphQL payload for byte mangling")
}

pub fn parse_inputs(csv: &str, tx_map: &serde_json::Map<String, Value>) -> Vec<Scalar> {
    csv.split(',')
        .filter(|k| !k.trim().is_empty())
        .map(|key| {
            let val_hex = tx_map.get(key.trim())
                .and_then(|v| v.as_str())
                .expect("Input key missing in JSON");
            
            let clean_hex = val_hex.trim_start_matches("0x");
            let bytes = hex::decode(clean_hex).expect("Input hex decoding failed");
            
            // Standard Scalar conversion
            bytes_to_scalar(&bytes)
        })
        .collect()
}
*/