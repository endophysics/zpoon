//! Granular historical NU5–NU7 primitive provider.
//!
//! This is deliberately a byte-bound primitive service: it parses one original
//! candidate block, projects it, then evaluates only the requested primitive jobs.
//! It never calls a block semantic verifier or mutates chain state.

use std::{
    collections::BTreeMap,
    convert::TryFrom,
    io::Cursor,
    path::Path,
    sync::Arc,
};

use incrementalmerkletree::frontier::Frontier;
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use tower::ServiceExt;
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::{Block, ChainHistoryBlockTxAuthCommitmentHash, ChainHistoryMmrRootHash, Height},
    parameters::{Network, NetworkUpgrade},
    primitives::zcash_history::{BlockCommitmentTreeRoots, Entry, Tree, V2, V3},
    serialization::{ZcashDeserialize, ZcashSerialize},
    transaction::{HashType, Transaction, TxVersion},
    transparent,
};
use zebra_script::{CachedFfiTransaction, Sigops};

use super::profile;

const MAX_BLOCK_BYTES: usize = 2_000_000;
const MAX_JOBS: usize = 4_096;
const HISTORY_V1_ENTRY_BYTES: usize = 180;
const HISTORY_V2_ENTRY_BYTES: usize = 253;
const HISTORY_V3_ENTRY_BYTES: usize = 326;
const NU6_BRANCH: u32 = 0xc8e7_1055;
const NU6_1_BRANCH: u32 = 0x4dec_4df0;
const NU6_2_BRANCH: u32 = 0x5437_f330;
const NU6_3_BRANCH: u32 = 0x37a5_165b;
const NU7_BRANCH: u32 = 0x7719_0ad9;

/// The in-memory session behind `historical-canopy-reference --primitives`.
pub(super) struct Session {
    loaded: validation_core::historical::LoadedProfile,
    network: Network,
    candidate: Option<Candidate>,
}

struct Candidate {
    block: Arc<Block>,
    raw_sha256: String,
    block_hash: String,
    parent_hash: String,
}

#[derive(Clone, Copy)]
enum ActionPool {
    Orchard,
    Ironwood,
}

impl ActionPool {
    fn name(self) -> &'static str {
        match self {
            Self::Orchard => "Orchard",
            Self::Ironwood => "Ironwood",
        }
    }

    fn proof_code(self) -> &'static str {
        match self {
            Self::Orchard => "orchard_proof_length",
            Self::Ironwood => "ironwood_proof_length",
        }
    }

    fn invalid_code(self) -> &'static str {
        match self {
            Self::Orchard => "orchard",
            Self::Ironwood => "ironwood",
        }
    }
}

fn is_ironwood_onward(upgrade: NetworkUpgrade) -> bool {
    matches!(upgrade, NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7)
}

impl Session {
    pub(super) fn initialize(profile_path: &Path, prefix_index: Option<&Path>) -> Result<Self, String> {
        let loaded = validation_core::historical::LoadedProfile::load(profile_path)
            .map_err(|error| format!("loading primitive profile: {error:#}"))?;
        let network = profile::primitive_network(&loaded, prefix_index).map_err(|error| error.to_string())?;
        Ok(Self {
            loaded,
            network,
            candidate: None,
        })
    }

    pub(super) fn hello(&self) -> Value {
        let orchard = zebra_chain::orchard::tree::NoteCommitmentTree::default();
        let orchard_root = display_hash(<[u8; 32]>::from(&orchard.root()));
        let orchard_frontier = orchard_frontier_bytes(&orchard).expect("empty Orchard frontier is canonical");
        let nu7 = profile::supports_upgrade(&self.loaded.document, NetworkUpgrade::Nu7);
        json!({
            "schemaVersion": 2,
            "outcome": "ok",
            "profileId": self.loaded.document.profile_id,
            "profileSha256": self.loaded.sha256,
            "sourcePin": validation_core::historical::ZEBRA_PIN,
            "capabilities": {
                "granularPrimitives": true,
                "nu5": true,
                "nu6": true,
                "nu6_1": true,
                "nu6_2": true,
                "nu6_3": true,
                "nu7": nu7,
                "v4": true,
                "v5": true,
                "v6": true,
                "orchardCircuits": ["InsecurePreNu6_2", "FixedPostNu6_2", "PostNu6_3"],
                "ironwoodCircuits": ["PostNu6_3"],
                "orchardFrontier": "write_frontier_v1",
                "ironwoodFrontier": "write_frontier_v1",
                "historyV2EntryBytes": HISTORY_V2_ENTRY_BYTES,
                "historyV3EntryBytes": HISTORY_V3_ENTRY_BYTES,
                "nu7BranchId": NU7_BRANCH,
                "nu7HistoryVersion": "V3",
                "nu7ActionCircuit": "PostNu6_3",
                "nu7V4Eligible": false,
                "nu7V5Eligible": nu7,
                "nu7V6Eligible": nu7,
            },
            "emptyOrchardRoot": orchard_root,
            "emptyOrchardFrontier": hex::encode(orchard_frontier),
        })
    }

    pub(super) fn project(&mut self, raw_block: &str) -> Result<Value, String> {
        self.candidate = None;
        let raw = decode_hex(raw_block, "rawBlock", MAX_BLOCK_BYTES)?;
        let block = match Block::zcash_deserialize(raw.as_slice()) {
            Ok(block) => block,
            Err(error) => return Ok(project_rejection(&error.to_string())),
        };
        let mut canonical = Vec::with_capacity(raw.len());
        block.zcash_serialize(&mut canonical)
            .map_err(|error| format!("serializing parsed block: {error}"))?;
        if canonical != raw {
            return Ok(project_rejection("rawBlock did not round-trip exactly"));
        }
        // A claimed coinbase height is untrusted. Only Lean's accepted parent
        // establishes the context for admission and primitive selection.
        let candidate = Candidate {
            raw_sha256: hex::encode(Sha256::digest(&raw)),
            block_hash: display_hash(block.hash().0),
            parent_hash: display_hash(block.header.previous_block_hash.0),
            block: Arc::new(block),
        };
        let projection = project_block(&candidate, raw.len())?;
        self.candidate = Some(candidate);
        Ok(reply(json!({ "block": projection })))
    }

    pub(super) async fn execute(&self, jobs: &Value) -> Result<Value, String> {
        let candidate = self
            .candidate
            .as_ref()
            .ok_or_else(|| "execute requires immediately preceding project".to_owned())?;
        let jobs = jobs
            .as_array()
            .ok_or_else(|| "jobs must be an array".to_owned())?;
        if jobs.len() > MAX_JOBS {
            return Err("jobs exceeds primitive service bound".into());
        }

        let mut receipts = Vec::with_capacity(jobs.len());
        for job in jobs {
            let bound = BoundJob::parse(job, candidate, &self.loaded.sha256)?;
            let upgrade = supported_upgrade(&self.loaded.document, &self.network, Height(bound.height))?;
            let receipt = self.execute_one(candidate, &bound, upgrade).await?;
            let ok = receipt
                .get("ok")
                .and_then(Value::as_bool)
                .ok_or_else(|| "internal receipt omitted ok".to_owned())?;
            receipts.push(receipt);
            if !ok {
                break;
            }
        }
        Ok(reply(json!({ "receipts": receipts })))
    }

    async fn execute_one(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        match job.kind {
            0 => self.header(candidate, job),
            1 => self.scripts(candidate, job, upgrade),
            2 => self.joinsplit_signature(candidate, job, upgrade).await,
            3 => Err("PHGR is outside the supported primitive domain".into()),
            4 => self.sprout_append(candidate, job),
            5 => self.sprout_groth16(candidate, job),
            6 => self.sapling(candidate, job, upgrade),
            7 => self.sapling_append(candidate, job),
            8 => self.sprout_anchor_trace(candidate, job),
            9 => self.history_append(candidate, job, upgrade),
            10 => self.sapling_coinbase_recovery(candidate, job),
            11 => self.orchard(candidate, job, upgrade),
            12 => self.orchard_append(candidate, job),
            13 => self.history_auth_commitment(candidate, job, upgrade),
            14 => self.orchard_coinbase_recovery(candidate, job, upgrade),
            15 => self.ironwood(candidate, job, upgrade),
            16 => self.ironwood_append(candidate, job),
            17 => self.ironwood_coinbase_recovery(candidate, job, upgrade),
            _ => Err("unknown primitive job kind".into()),
        }
    }

    fn header(&self, candidate: &Candidate, job: &BoundJob) -> Result<Value, String> {
        job.require_header_context()?;
        let block = candidate.block.as_ref();
        let height = Height(job.height);
        if zebra_consensus::block::check::equihash_solution_is_valid(&block.header).is_err() {
            return Ok(receipt(job, false, "equihash"));
        }
        if zebra_consensus::block::check::difficulty_is_valid(
            &block.header,
            &self.network,
            &height,
            &block.hash(),
        )
        .is_err()
        {
            return Ok(receipt(job, false, "proof_of_work"));
        }
        let (merkle_root, mutated) = transaction_merkle_and_mutation(block);
        let sigops = block
            .transactions
            .iter()
            .try_fold(0u64, |total, transaction| {
                transaction
                    .sigops()
                    .map_err(|error| error.to_string())
                    .and_then(|count| total.checked_add(u64::from(count)).ok_or_else(|| "legacy sigops overflow".into()))
            })?;
        let mut result = receipt(job, merkle_root == block.header.merkle_root.0 && !mutated, "ok");
        result["sigops"] = json!(sigops);
        result["merkleRoot"] = json!(display_hash(merkle_root));
        result["mutated"] = json!(mutated);
        if merkle_root != block.header.merkle_root.0 {
            result["ok"] = json!(false);
            result["code"] = json!("merkle");
        } else if mutated {
            result["ok"] = json!(false);
            result["code"] = json!("mutated");
        }
        Ok(result)
    }

    fn scripts(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        job.require_no_shielded_context("script")?;
        let transaction = job.transaction(candidate)?;
        if transaction.is_coinbase() {
            if !job.previous_outputs.is_empty() {
                return Ok(receipt(job, false, "foreign_previous_outputs"));
            }
            return Ok(receipt(job, true, "ok"));
        }
        let previous = job.previous_outputs()?;
        if previous.len() != transaction.inputs().len() {
            return Err("previousOutputs must bind every transparent input".into());
        }
        let cached = CachedFfiTransaction::new(Arc::clone(transaction), previous, upgrade)
            .map_err(|error| format!("creating script verifier: {error}"))?;
        for index in 0..transaction.inputs().len() {
            if let Err(error) = cached.is_valid(index) {
                if offline_native::primitives::classify_script_verifier_error(&error)
                    == validation_core::offline::types::OfflinePrimitiveErrorCode::Script
                {
                    return Ok(receipt(job, false, "script"));
                }
                return Err(format!("script backend failure: {error}"));
            }
        }
        let mut result = receipt(job, true, "ok");
        result["sigops"] = json!(cached.p2sh_sigops());
        Ok(result)
    }


    async fn joinsplit_signature(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        job.require_empty_previous_outputs("JoinSplit signature")?;
        if job.joinsplit_index != 0 {
            return Err("JoinSplit signature has a nonzero joinSplitIndex".into());
        }
        job.require_empty_hex("sproutFrontier", &job.sprout_frontier)?;
        job.require_empty_hex("saplingFrontier", &job.sapling_frontier)?;
        job.require_empty_hex("orchardFrontier", &job.orchard_frontier)?;
        job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        let transaction = job.transaction(candidate)?;
        if transaction.tx_version() != TxVersion::V4 {
            return Err("JoinSplit signature is only available for V4 transactions".into());
        }
        let Some(bundle) = transaction.sprout_bundle() else {
            return Err("JoinSplit signature targets a transaction without JoinSplits".into());
        };
        let sighash = transaction
            .sighash(upgrade, HashType::ALL, Arc::new(Vec::new()), None)
            .map_err(|error| format!("computing legacy JoinSplit sighash: {error}"))?;
        let key = zebra_chain::primitives::ed25519::VerificationKeyBytes::from(bundle.joinsplit_pubkey);
        let signature = zebra_chain::primitives::ed25519::Signature::from(bundle.joinsplit_sig);
        let valid = zebra_consensus::ed25519::VERIFIER
            .clone()
            .oneshot((key, signature, &sighash).into())
            .await
            .is_ok();
        Ok(receipt(job, valid, if valid { "ok" } else { "joinsplit_signature" }))
    }

    fn sprout_append(&self, candidate: &Candidate, job: &BoundJob) -> Result<Value, String> {
        job.require_empty_previous_outputs("Sprout append")?;
        job.require_empty_hex("saplingFrontier", &job.sapling_frontier)?;
        job.require_empty_hex("orchardFrontier", &job.orchard_frontier)?;
        job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        let mut frontier = parse_sprout_frontier(&job.sprout_frontier)?;
        for commitment in candidate.block.sprout_note_commitments() {
            if !frontier.append(commitment.into()) {
                return Err("Sprout note commitment tree is full".into());
            }
        }
        let root = bytes_from_json_node(&serde_json::to_value(frontier.root()).map_err(|error| error.to_string())?)?;
        let mut result = receipt(job, true, "ok");
        result["sproutRoot"] = json!(display_hash(root));
        result["sproutFrontier"] = json!(hex::encode(write_sprout_frontier(&frontier)?));
        Ok(result)
    }

    fn sprout_groth16(&self, candidate: &Candidate, job: &BoundJob) -> Result<Value, String> {
        job.require_empty_previous_outputs("Sprout Groth16")?;
        job.require_no_tree_context("Sprout Groth16")?;
        let transaction = job.transaction(candidate)?;
        if transaction.tx_version() != TxVersion::V4 {
            return Err("Sprout Groth16 is only available for V4 transactions".into());
        }
        let bundle = transaction
            .sprout_bundle()
            .ok_or_else(|| "Sprout Groth16 targets a transaction without JoinSplits".to_owned())?;
        let joinsplit = bundle
            .joinsplits
            .get(job.joinsplit_index as usize)
            .ok_or_else(|| "JoinSplit index out of range".to_owned())?;
        use bellman::VerificationError;
        use zebra_consensus::{error::TransactionError, groth16};

        let valid = match groth16::joinsplit_to_item(joinsplit, &bundle.joinsplit_pubkey) {
            Ok(item) => match item.verify_single(groth16::SPROUT.prepared_verifying_key()) {
                Ok(()) => true,
                Err(VerificationError::InvalidProof) => false,
                Err(error) => return Err(format!("verifying Sprout Groth16 item: {error}")),
            },
            Err(TransactionError::MalformedGroth16(_)) => false,
            Err(error) => return Err(format!("constructing Sprout Groth16 item: {error}")),
        };
        let mut result = receipt(job, valid, if valid { "ok" } else { "sprout_groth16" });
        result["proofs"] = json!(1);
        Ok(result)
    }

    fn sapling(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        job.require_empty_hex("sproutFrontier", &job.sprout_frontier)?;
        job.require_empty_hex("orchardFrontier", &job.orchard_frontier)?;
        job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        let transaction = job.transaction(candidate)?;
        let bundle = transaction
            .sapling_bundle()
            .ok_or_else(|| "Sapling primitive targets a transaction without a bundle".to_owned())?;
        let previous = match transaction.tx_version() {
            TxVersion::V4 => {
                job.require_empty_previous_outputs("V4 Sapling")?;
                Arc::new(Vec::new())
            }
            TxVersion::V5 | TxVersion::V6 => job.previous_outputs()?,
            _ => return Err("Sapling primitive supports only V4, V5, or V6 transactions".into()),
        };
        if matches!(transaction.tx_version(), TxVersion::V5 | TxVersion::V6)
            && !transaction.is_coinbase()
            && previous.len() != transaction.inputs().len()
        {
            return Err("V5/V6 Sapling needs every transparent previous output".into());
        }
        let sighash = transaction
            .sighash(upgrade, HashType::ALL, previous, None)
            .map_err(|error| format!("computing Sapling sighash: {error}"))?;
        let proof_count = bundle
            .shielded_spends()
            .len()
            .checked_add(bundle.shielded_outputs().len())
            .ok_or_else(|| "Sapling proof count overflowed".to_owned())?;
        let mut verifier = sapling_crypto::BatchValidator::new();
        if !verifier.check_bundle(bundle.clone(), sighash.0) {
            return Ok(receipt(job, false, "sapling"));
        }
        let (spend_key, output_key) = zebra_consensus::sapling_prover().verifying_keys();
        if !verifier.validate(&spend_key, &output_key, rand::rng()) {
            return Ok(receipt(job, false, "sapling"));
        }
        let mut result = receipt(job, true, "ok");
        result["proofs"] = json!(proof_count);
        result["spendSignatures"] = json!(bundle.shielded_spends().len());
        result["bindingSignatures"] = json!(1);
        Ok(result)
    }

    fn sapling_append(&self, candidate: &Candidate, job: &BoundJob) -> Result<Value, String> {
        job.require_empty_previous_outputs("Sapling append")?;
        job.require_empty_hex("sproutFrontier", &job.sprout_frontier)?;
        job.require_empty_hex("orchardFrontier", &job.orchard_frontier)?;
        job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        let mut frontier = parse_sapling_frontier(&job.sapling_frontier)?;
        for commitment in candidate.block.sapling_note_commitments() {
            if !frontier.append(sapling_crypto::Node::from_cmu(&commitment)) {
                return Err("Sapling note commitment tree is full".into());
            }
        }
        let mut result = receipt(job, true, "ok");
        result["saplingRoot"] = json!(display_hash(frontier.root().to_bytes()));
        result["saplingFrontier"] = json!(hex::encode(write_sapling_frontier(&frontier)?));
        Ok(result)
    }

    fn sprout_anchor_trace(&self, candidate: &Candidate, job: &BoundJob) -> Result<Value, String> {
        job.require_empty_previous_outputs("Sprout anchor trace")?;
        job.require_empty_hex("saplingFrontier", &job.sapling_frontier)?;
        job.require_empty_hex("orchardFrontier", &job.orchard_frontier)?;
        job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        let mut trees = BTreeMap::new();
        for anchor in &job.sprout_anchor_trees {
            let tree = parse_sprout_frontier_bytes(&anchor.frontier)?;
            let root = bytes_from_json_node(&serde_json::to_value(tree.root()).map_err(|error| error.to_string())?)?;
            if display_hash(root) != anchor.root || trees.insert(anchor.root.clone(), tree).is_some() {
                return Err("invalid or duplicate Sprout anchor tree".into());
            }
        }
        let mut trace = Vec::new();
        for (transaction_index, transaction) in candidate.block.transactions.iter().enumerate() {
            let mut intermediates = BTreeMap::new();
            for (joinsplit_index, joinsplit) in transaction.sprout_joinsplit_descriptions().enumerate() {
                let input_root = display_hash(*joinsplit.anchor());
                let tree = intermediates
                    .get(&input_root)
                    .or_else(|| trees.get(&input_root));
                let Some(tree) = tree else {
                    return Ok(receipt(job, false, "sprout_anchor"));
                };
                let mut next = tree.clone();
                for commitment in joinsplit.commitments() {
                    let commitment = zebra_chain::sprout::NoteCommitment::from(*commitment);
                    if !next.append(commitment.into()) {
                        return Err("Sprout anchor trace overfilled tree".into());
                    }
                }
                let output_root = display_hash(bytes_from_json_node(&serde_json::to_value(next.root()).map_err(|error| error.to_string())?)?);
                trace.push(json!({
                    "txIndex": transaction_index,
                    "joinSplitIndex": joinsplit_index,
                    "inputRoot": input_root,
                    "inputFrontier": hex::encode(write_sprout_frontier(tree)?),
                    "outputRoot": output_root,
                    "outputFrontier": hex::encode(write_sprout_frontier(&next)?),
                }));
                intermediates.entry(output_root).or_insert(next);
            }
        }
        let mut result = receipt(job, true, "ok");
        result["anchorTrace"] = Value::Array(trace);
        Ok(result)
    }

    fn history_append(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        job.require_history_context()?;
        if job.orchard_frontier.is_empty() || job.sapling_frontier.is_empty() {
            return Err("NU5–NU7 history append requires both note frontiers".into());
        }
        if is_ironwood_onward(upgrade) {
            if job.ironwood_frontier.is_empty() {
                return Err("NU6.3/NU7 history append requires the Ironwood frontier".into());
            }
        } else {
            job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        }
        let history = history_append(candidate, &self.network, job, upgrade)?;
        let mut result = receipt(job, true, "ok");
        result["history"] = history;
        Ok(result)
    }

    fn sapling_coinbase_recovery(&self, candidate: &Candidate, job: &BoundJob) -> Result<Value, String> {
        job.require_coinbase_context()?;
        let transaction = job.transaction(candidate)?;
        if !transaction.is_coinbase() {
            return Ok(receipt(job, false, "not_coinbase"));
        }
        let enforcement = sapling_crypto::note_encryption::Zip212Enforcement::On;
        let ovk = sapling_crypto::keys::OutgoingViewingKey([0; 32]);
        let mut recovered = Vec::new();
        for (index, output) in transaction.sapling_outputs().enumerate() {
            let Some((note, recipient, _)) = sapling_crypto::note_encryption::try_sapling_output_recovery(
                &ovk,
                output,
                enforcement,
            ) else {
                return Ok(receipt(job, false, "coinbase_recovery"));
            };
            recovered.push(json!({
                "outputIndex": index,
                "recipient": hex::encode(recipient.to_bytes()),
                "value": note.value().inner(),
                "plaintextVersion": 2,
            }));
        }
        let mut result = receipt(job, true, "ok");
        result["recoveredOutputs"] = Value::Array(recovered);
        Ok(result)
    }

    fn orchard(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        self.verify_action_bundle(candidate, job, upgrade, ActionPool::Orchard)
    }

    fn ironwood(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        self.verify_action_bundle(candidate, job, upgrade, ActionPool::Ironwood)
    }

    fn verify_action_bundle(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
        pool: ActionPool,
    ) -> Result<Value, String> {
        job.require_no_tree_context(pool.name())?;
        if job.joinsplit_index != 0 {
            return Err(format!("{} verification has a nonzero joinSplitIndex", pool.name()));
        }
        let transaction = job.transaction(candidate)?;
        let version_is_allowed = match pool {
            ActionPool::Orchard => matches!(transaction.tx_version(), TxVersion::V5 | TxVersion::V6),
            ActionPool::Ironwood => transaction.tx_version() == TxVersion::V6,
        };
        if !version_is_allowed {
            return Err(format!(
                "{} primitive targets an unsupported transaction version",
                pool.name()
            ));
        }
        if transaction.tx_version() == TxVersion::V6 && !is_ironwood_onward(upgrade) {
            return Err("V6 Action bundle is outside its post-NU6.3 branch".into());
        }
        let bundle = match pool {
            ActionPool::Orchard => transaction.orchard_bundle(),
            ActionPool::Ironwood => transaction.ironwood_bundle(),
        }
        .ok_or_else(|| format!("{} primitive targets a transaction without a bundle", pool.name()))?;
        if matches!(pool, ActionPool::Orchard)
            && self.network.is_orchard_temporarily_disabled(Height(job.height))
        {
            return Ok(receipt(job, false, pool.invalid_code()));
        }
        // The length rule starts at NU6.2; older parsed bundles deliberately retain
        // their byte-exact, lenient historical representation.
        if matches!(
            upgrade,
            NetworkUpgrade::Nu6_2 | NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7
        )
            && bundle.authorization().proof().as_ref().len()
                != orchard::Proof::expected_proof_size(bundle.actions().len())
        {
            return Ok(receipt(job, false, pool.proof_code()));
        }
        if transaction.network_upgrade() != Some(upgrade) {
            return Err("Action bundle consensus branch does not match the bound job upgrade".into());
        }
        if bundle.bundle_version() != action_bundle_version(pool, upgrade)? {
            return Err("Action bundle pool/version does not match the bound job upgrade".into());
        }
        if transaction.is_coinbase() && !job.previous_outputs.is_empty() {
            return Err(format!("{} coinbase verification has previous outputs", pool.name()));
        }
        let previous = job.previous_outputs()?;
        if !transaction.is_coinbase() && previous.len() != transaction.inputs().len() {
            return Err(format!(
                "{} verification needs every transparent previous output",
                pool.name()
            ));
        }
        // The authenticated raw bundle supplies flags, anchor, Actions, proof, and signatures.
        // `sighash` rejects a branch mismatch and commits to the complete previous-output context.
        let sighash = transaction
            .sighash(upgrade, HashType::ALL, previous, None)
            .map_err(|error| format!("computing {} sighash: {error}", pool.name()))?;
        let item = zebra_consensus::halo2::Item::new(bundle.clone(), sighash);
        let valid = match upgrade {
            NetworkUpgrade::Nu5 | NetworkUpgrade::Nu6 | NetworkUpgrade::Nu6_1 => {
                item.verify_single(&zebra_consensus::halo2::VERIFYING_KEY_PRE_NU6_2)
            }
            NetworkUpgrade::Nu6_2 => item.verify_single(&zebra_consensus::halo2::VERIFYING_KEY_NU6_2),
            NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7 => {
                item.verify_single(&zebra_consensus::halo2::VERIFYING_KEY_NU6_3_ONWARD)
            }
            _ => return Err("Action primitive has no selected verifying key".into()),
        };
        if !valid {
            return Ok(receipt(job, false, pool.invalid_code()));
        }
        let mut result = receipt(job, true, "ok");
        result["proofs"] = json!(1);
        result["spendSignatures"] = json!(bundle.actions().len());
        result["bindingSignatures"] = json!(1);
        Ok(result)
    }

    fn orchard_append(&self, candidate: &Candidate, job: &BoundJob) -> Result<Value, String> {
        job.require_empty_previous_outputs("Orchard append")?;
        job.require_empty_hex("sproutFrontier", &job.sprout_frontier)?;
        job.require_empty_hex("saplingFrontier", &job.sapling_frontier)?;
        job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        let mut frontier = parse_orchard_frontier_hex(&job.orchard_frontier)?;
        for commitment in candidate.block.orchard_note_commitments() {
            if !frontier.append(zebra_chain::orchard::tree::Node::from(commitment)) {
                return Err("Orchard note commitment tree is full".into());
            }
        }
        let root = orchard_node_display(&frontier.root());
        let frontier_bytes = write_action_frontier(&frontier, "Orchard")?;
        let mut result = receipt(job, true, "ok");
        result["orchardRoot"] = json!(root);
        result["orchardFrontier"] = json!(hex::encode(frontier_bytes));
        Ok(result)
    }

    fn ironwood_append(&self, candidate: &Candidate, job: &BoundJob) -> Result<Value, String> {
        job.require_empty_previous_outputs("Ironwood append")?;
        job.require_empty_hex("sproutFrontier", &job.sprout_frontier)?;
        job.require_empty_hex("saplingFrontier", &job.sapling_frontier)?;
        job.require_empty_hex("orchardFrontier", &job.orchard_frontier)?;
        let mut frontier = parse_ironwood_frontier_hex(&job.ironwood_frontier)?;
        for commitment in candidate.block.ironwood_note_commitments() {
            if !frontier.append(zebra_chain::orchard::tree::Node::from(commitment)) {
                return Err("Ironwood note commitment tree is full".into());
            }
        }
        let root = orchard_node_display(&frontier.root());
        let frontier_bytes = write_action_frontier(&frontier, "Ironwood")?;
        let mut result = receipt(job, true, "ok");
        result["ironwoodRoot"] = json!(root);
        result["ironwoodFrontier"] = json!(hex::encode(frontier_bytes));
        Ok(result)
    }

    fn history_auth_commitment(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        _upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        job.require_history_context()?;
        job.require_empty_hex("saplingFrontier", &job.sapling_frontier)?;
        job.require_empty_hex("orchardFrontier", &job.orchard_frontier)?;
        job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        // This deliberately verifies the predecessor epoch. At NU6.3 and NU7 the candidate
        // still commits to the accepted parent before the V3 history epoch is reset.
        parent_history_branch(&self.network, job)?;
        let history = job.history.as_ref().ok_or_else(|| "ZIP-244 commitment requires parent history".to_owned())?;
        let root = parse_display_hash(history.required_string("root")?)?;
        let history_root = ChainHistoryMmrRootHash::from(root);
        let auth = candidate.block.auth_data_root();
        let commitment: [u8; 32] = ChainHistoryBlockTxAuthCommitmentHash::from_commitments(&history_root, &auth).into();
        let mut result = receipt(job, true, "ok");
        result["blockCommitment"] = json!(display_hash(commitment));
        Ok(result)
    }

    fn orchard_coinbase_recovery(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        job.require_coinbase_context()?;
        let transaction = job.transaction(candidate)?;
        if !transaction.is_coinbase() {
            return Ok(receipt(job, false, "not_coinbase"));
        }
        let Some(bundle) = transaction.orchard_bundle() else {
            let mut result = receipt(job, true, "ok");
            result["recoveredOutputs"] = Value::Array(Vec::new());
            return Ok(result);
        };
        if !matches!(transaction.tx_version(), TxVersion::V5 | TxVersion::V6) {
            return Err("Orchard coinbase recovery requires a V5 or V6 transaction".into());
        }
        if transaction.network_upgrade() != Some(upgrade) {
            return Err("Orchard coinbase recovery branch does not match the bound job upgrade".into());
        }
        if bundle.bundle_version() != action_bundle_version(ActionPool::Orchard, upgrade)? {
            return Err("Orchard coinbase recovery bundle version does not match the bound job upgrade".into());
        }
        let ovk = orchard::keys::OutgoingViewingKey::from([0; 32]);
        let mut recovered = Vec::new();
        for index in 0..bundle.actions().len() {
            let Some((note, recipient, _)) = bundle.recover_output_with_ovk(index, &ovk) else {
                return Ok(receipt(job, false, "coinbase_recovery"));
            };
            recovered.push(json!({
                "outputIndex": index,
                "recipient": hex::encode(recipient.to_raw_address_bytes()),
                "value": note.value().inner(),
                "plaintextVersion": 2,
            }));
        }
        let mut result = receipt(job, true, "ok");
        result["recoveredOutputs"] = Value::Array(recovered);
        Ok(result)
    }

    fn ironwood_coinbase_recovery(
        &self,
        candidate: &Candidate,
        job: &BoundJob,
        upgrade: NetworkUpgrade,
    ) -> Result<Value, String> {
        job.require_coinbase_context()?;
        let transaction = job.transaction(candidate)?;
        if !transaction.is_coinbase() {
            return Ok(receipt(job, false, "not_coinbase"));
        }
        if transaction.tx_version() != TxVersion::V6 {
            return Err("Ironwood coinbase recovery requires a V6 transaction".into());
        }
        let Some(bundle) = transaction.ironwood_bundle() else {
            let mut result = receipt(job, true, "ok");
            result["recoveredOutputs"] = Value::Array(Vec::new());
            return Ok(result);
        };
        if transaction.network_upgrade() != Some(upgrade) {
            return Err("Ironwood coinbase recovery branch does not match the bound job upgrade".into());
        }
        if bundle.bundle_version() != action_bundle_version(ActionPool::Ironwood, upgrade)? {
            return Err("Ironwood coinbase recovery bundle version does not match the bound job upgrade".into());
        }
        if bundle.flags().spends_enabled() {
            return Ok(receipt(job, false, "coinbase_recovery"));
        }
        let ovk = orchard::keys::OutgoingViewingKey::from([0; 32]);
        let mut recovered = Vec::new();
        for (index, action) in bundle.actions().iter().enumerate() {
            let Some((note, recipient, _)) = zcash_note_encryption::try_output_recovery_with_ovk(
                &orchard::note_encryption::IronwoodDomain::for_action(action),
                &ovk,
                action,
                action.cv_net(),
                &action.encrypted_note().out_ciphertext,
            ) else {
                return Ok(receipt(job, false, "coinbase_recovery"));
            };
            if note.version() != orchard::NoteVersion::V3 {
                return Ok(receipt(job, false, "coinbase_recovery"));
            }
            recovered.push(json!({
                "outputIndex": index,
                "recipient": hex::encode(recipient.to_raw_address_bytes()),
                "value": note.value().inner(),
                "plaintextVersion": 3,
            }));
        }
        let mut result = receipt(job, true, "ok");
        result["recoveredOutputs"] = Value::Array(recovered);
        Ok(result)
    }
}

fn action_bundle_version(
    pool: ActionPool,
    upgrade: NetworkUpgrade,
) -> Result<orchard::bundle::BundleVersion, String> {
    match pool {
        ActionPool::Orchard => match upgrade {
            NetworkUpgrade::Nu5 | NetworkUpgrade::Nu6 | NetworkUpgrade::Nu6_1 => {
                Ok(orchard::bundle::BundleVersion::orchard_insecure_v1())
            }
            NetworkUpgrade::Nu6_2 => Ok(orchard::bundle::BundleVersion::orchard_v2()),
            NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7 => Ok(orchard::bundle::BundleVersion::orchard_v3()),
            _ => Err("Orchard bundle has no supported circuit revision".into()),
        },
        ActionPool::Ironwood => match upgrade {
            NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7 => Ok(orchard::bundle::BundleVersion::ironwood_v3()),
            _ => Err("Ironwood bundle is outside the post-NU6.3 era".into()),
        },
    }
}

fn write_action_frontier(
    frontier: &Frontier<zebra_chain::orchard::tree::Node, 32>,
    pool: &str,
) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    zcash_primitives::merkle_tree::write_frontier_v1(&mut bytes, frontier)
        .map_err(|error| format!("writing {pool} write_frontier_v1: {error}"))?;
    Ok(bytes)
}

/// Produces the canonical NU5 Orchard `write_frontier_v1` projection from a
/// Zebra tree. The tree's public RPC serialization is a different legacy wire
/// format and must not be substituted here.
pub(super) fn orchard_frontier_bytes(
    tree: &zebra_chain::orchard::tree::NoteCommitmentTree,
) -> Result<Vec<u8>, String> {
    let value = serde_json::to_value(tree).map_err(|error| format!("serializing Orchard tree: {error}"))?;
    let frontier = frontier_from_tree_json::<zebra_chain::orchard::tree::Node>(&value, 32)?;
    let mut bytes = Vec::new();
    zcash_primitives::merkle_tree::write_frontier_v1(&mut bytes, &frontier)
        .map_err(|error| format!("writing Orchard frontier: {error}"))?;
    let decoded = parse_orchard_frontier(&bytes)?;
    if decoded != frontier {
        return Err("Orchard write_frontier_v1 roundtrip changed the tree".into());
    }
    Ok(bytes)
}

/// Projects Zebra's version-maximal history entry storage into the historical
/// fixed-width encoding used by the primitive wire protocol.
pub(super) fn historical_history_entry_hex(entry: &Entry, is_nu5: bool) -> Result<String, String> {
    historical_history_entry_hex_width(
        entry,
        if is_nu5 {
            HISTORY_V2_ENTRY_BYTES
        } else {
            HISTORY_V1_ENTRY_BYTES
        },
    )
}

fn historical_history_entry_hex_width(entry: &Entry, width: usize) -> Result<String, String> {
    let value = serde_json::to_value(entry).map_err(|error| format!("serializing history entry: {error}"))?;
    let bytes = value
        .get("inner")
        .and_then(Value::as_array)
        .ok_or_else(|| "history entry omitted its canonical byte array".to_owned())?
        .iter()
        .map(|value| value.as_u64().and_then(|value| u8::try_from(value).ok()))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| "history entry contained a non-byte".to_owned())?;
    let (historical, inactive) = bytes
        .split_at_checked(width)
        .ok_or_else(|| "history entry is shorter than its era wire width".to_owned())?;
    if inactive.iter().any(|byte| *byte != 0) {
        return Err("history entry has nonzero data beyond its era wire width".into());
    }
    Ok(hex::encode(historical))
}

struct BoundJob {
    original: Value,
    kind: u64,
    height: u32,
    tx_index: u32,
    joinsplit_index: u32,
    previous_outputs: Vec<Value>,
    sprout_frontier: String,
    sapling_frontier: String,
    orchard_frontier: String,
    ironwood_frontier: String,
    sprout_anchor_trees: Vec<AnchorTree>,
    history: Option<Object>,
}

struct AnchorTree {
    root: String,
    frontier: Vec<u8>,
}

type Object = Map<String, Value>;

impl BoundJob {
    fn parse(value: &Value, candidate: &Candidate, profile_sha256: &str) -> Result<Self, String> {
        let object = value.as_object().ok_or_else(|| "primitive job must be an object".to_owned())?;
        let required = [
            "blockHash", "height", "history", "joinSplitIndex", "kind", "parentHash", "previousOutputs",
            "profileSha256", "rawSha256", "saplingFrontier", "sproutAnchorTrees", "sproutFrontier", "txIndex",
        ];
        for key in object.keys() {
            if !required.contains(&key.as_str()) && key != "orchardFrontier" && key != "ironwoodFrontier" {
                return Err(format!("primitive job has unknown field {key}"));
            }
        }
        for key in required {
            if !object.contains_key(key) {
                return Err(format!("primitive job omitted {key}"));
            }
        }
        let kind = natural(object.required_u64("kind")?, "kind", 17)?;
        let height = u32::try_from(object.required_u64("height")?).map_err(|_| "height exceeds u32".to_owned())?;
        let tx_index = u32::try_from(object.required_u64("txIndex")?).map_err(|_| "txIndex exceeds u32".to_owned())?;
        let joinsplit_index = u32::try_from(object.required_u64("joinSplitIndex")?).map_err(|_| "joinSplitIndex exceeds u32".to_owned())?;
        let block_hash = object.required_string("blockHash")?;
        let parent_hash = object.required_string("parentHash")?;
        if block_hash != candidate.block_hash
            || parent_hash != candidate.parent_hash
            || candidate.block.coinbase_height() != Some(Height(height))
            || object.required_string("rawSha256")? != candidate.raw_sha256
            || object.required_string("profileSha256")? != profile_sha256
        {
            return Err("primitive job does not bind projected profile/raw block/height".into());
        }
        let previous_outputs = object
            .get("previousOutputs")
            .and_then(Value::as_array)
            .ok_or_else(|| "previousOutputs must be an array".to_owned())?
            .clone();
        let sprout_frontier = object.required_string("sproutFrontier")?.to_owned();
        let sapling_frontier = object.required_string("saplingFrontier")?.to_owned();
        let orchard_frontier = object
            .get("orchardFrontier")
            .map(|value| value.as_str().map(str::to_owned).ok_or_else(|| "orchardFrontier must be a string".to_owned()))
            .transpose()?
            .unwrap_or_default();
        let ironwood_frontier = object
            .get("ironwoodFrontier")
            .map(|value| value.as_str().map(str::to_owned).ok_or_else(|| "ironwoodFrontier must be a string".to_owned()))
            .transpose()?
            .unwrap_or_default();
        let sprout_anchor_trees = object
            .get("sproutAnchorTrees")
            .and_then(Value::as_array)
            .ok_or_else(|| "sproutAnchorTrees must be an array".to_owned())?
            .iter()
            .map(|value| {
                let object = exact_object(value, &["frontier", "root"], "sprout anchor tree")?;
                Ok(AnchorTree {
                    root: object.required_string("root")?.to_owned(),
                    frontier: decode_hex(object.required_string("frontier")?, "anchor frontier", 4096)?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let history = match object.get("history") {
            Some(Value::Null) => None,
            Some(Value::Object(history)) => Some(history.clone()),
            _ => return Err("history must be null or an object".into()),
        };
        Ok(Self {
            original: value.clone(),
            kind,
            height,
            tx_index,
            joinsplit_index,
            previous_outputs,
            sprout_frontier,
            sapling_frontier,
            orchard_frontier,
            ironwood_frontier,
            sprout_anchor_trees,
            history,
        })
    }

    fn transaction<'a>(&self, candidate: &'a Candidate) -> Result<&'a Arc<Transaction>, String> {
        candidate
            .block
            .transactions
            .get(self.tx_index as usize)
            .ok_or_else(|| "job txIndex out of range".to_owned())
    }

    fn previous_outputs(&self) -> Result<Arc<Vec<transparent::Output>>, String> {
        let mut outputs = Vec::with_capacity(self.previous_outputs.len());
        for output in &self.previous_outputs {
            let object = exact_object(output, &["scriptPubKey", "value"], "previous output")?;
            let value = object.required_i64("value")?;
            let value = Amount::<NonNegative>::try_from(value)
                .map_err(|error| format!("previous output value is invalid: {error}"))?;
            let script = decode_hex(object.required_string("scriptPubKey")?, "previous output scriptPubKey", 10_000)?;
            outputs.push(transparent::Output {
                value,
                lock_script: transparent::Script::new(&script),
            });
        }
        Ok(Arc::new(outputs))
    }

    fn require_header_context(&self) -> Result<(), String> {
        if self.tx_index != 0 || self.joinsplit_index != 0 || !self.previous_outputs.is_empty()
            || !self.sprout_anchor_trees.is_empty() || self.history.is_some()
        {
            return Err("header has foreign context".into());
        }
        self.require_empty_hex("sproutFrontier", &self.sprout_frontier)?;
        self.require_empty_hex("saplingFrontier", &self.sapling_frontier)?;
        self.require_empty_hex("orchardFrontier", &self.orchard_frontier)?;
        self.require_empty_hex("ironwoodFrontier", &self.ironwood_frontier)
    }

    fn require_no_shielded_context(&self, name: &str) -> Result<(), String> {
        if self.joinsplit_index != 0 {
            return Err(format!("{name} job has a nonzero joinSplitIndex"));
        }
        self.require_no_tree_context(name)
    }

    fn require_no_tree_context(&self, name: &str) -> Result<(), String> {
        if !self.sprout_anchor_trees.is_empty() || self.history.is_some() {
            return Err(format!("{name} job has foreign context"));
        }
        self.require_empty_hex("sproutFrontier", &self.sprout_frontier)?;
        self.require_empty_hex("saplingFrontier", &self.sapling_frontier)?;
        self.require_empty_hex("orchardFrontier", &self.orchard_frontier)?;
        self.require_empty_hex("ironwoodFrontier", &self.ironwood_frontier)
    }

    fn require_empty_previous_outputs(&self, name: &str) -> Result<(), String> {
        if self.previous_outputs.is_empty() {
            Ok(())
        } else {
            Err(format!("{name} has previous output context"))
        }
    }

    fn require_empty_hex(&self, field: &str, value: &str) -> Result<(), String> {
        if value.is_empty() {
            Ok(())
        } else {
            Err(format!("{field} is foreign context"))
        }
    }

    fn require_history_context(&self) -> Result<(), String> {
        if self.tx_index != 0 || self.joinsplit_index != 0 || !self.previous_outputs.is_empty()
            || !self.sprout_anchor_trees.is_empty() || !self.sprout_frontier.is_empty()
        {
            return Err("history job has foreign context".into());
        }
        Ok(())
    }

    fn require_coinbase_context(&self) -> Result<(), String> {
        if self.tx_index != 0 || self.joinsplit_index != 0 || !self.previous_outputs.is_empty()
            || !self.sprout_anchor_trees.is_empty() || self.history.is_some()
        {
            return Err("coinbase recovery has foreign context".into());
        }
        self.require_empty_hex("sproutFrontier", &self.sprout_frontier)?;
        self.require_empty_hex("saplingFrontier", &self.sapling_frontier)?;
        self.require_empty_hex("orchardFrontier", &self.orchard_frontier)?;
        self.require_empty_hex("ironwoodFrontier", &self.ironwood_frontier)
    }
}

fn history_append(
    candidate: &Candidate,
    network: &Network,
    job: &BoundJob,
    upgrade: NetworkUpgrade,
) -> Result<Value, String> {
    let branch = upgrade
        .branch_id()
        .map(u32::from)
        .ok_or_else(|| "history upgrade has no consensus branch id".to_owned())?;
    let expected_branch = match upgrade {
        NetworkUpgrade::Nu6 => Some(NU6_BRANCH),
        NetworkUpgrade::Nu6_1 => Some(NU6_1_BRANCH),
        NetworkUpgrade::Nu6_2 => Some(NU6_2_BRANCH),
        NetworkUpgrade::Nu6_3 => Some(NU6_3_BRANCH),
        NetworkUpgrade::Nu7 => Some(NU7_BRANCH),
        _ => None,
    };
    if let Some(expected) = expected_branch {
        if branch != expected {
            return Err(format!("pinned Zebra {upgrade:?} branch id changed"));
        }
        if upgrade.activation_height(network) == Some(Height(job.height)) && job.history.is_some() {
            return Err(format!("{upgrade:?} history append must start a new history epoch"));
        }
    }
    let mut sapling = parse_sapling_frontier(&job.sapling_frontier)?;
    let mut orchard = parse_orchard_frontier_hex(&job.orchard_frontier)?;
    let mut ironwood = if is_ironwood_onward(upgrade) {
        parse_ironwood_frontier_hex(&job.ironwood_frontier)?
    } else {
        job.require_empty_hex("ironwoodFrontier", &job.ironwood_frontier)?;
        Frontier::empty()
    };
    for commitment in candidate.block.sapling_note_commitments() {
        if !sapling.append(sapling_crypto::Node::from_cmu(&commitment)) {
            return Err("Sapling tree is full while constructing history leaf".into());
        }
    }
    for commitment in candidate.block.orchard_note_commitments() {
        if !orchard.append(zebra_chain::orchard::tree::Node::from(commitment)) {
            return Err("Orchard tree is full while constructing history leaf".into());
        }
    }
    if is_ironwood_onward(upgrade) {
        for commitment in candidate.block.ironwood_note_commitments() {
            if !ironwood.append(zebra_chain::orchard::tree::Node::from(commitment)) {
                return Err("Ironwood tree is full while constructing history leaf".into());
            }
        }
    }
    let sapling_root = zebra_chain::sapling::tree::Root::try_from(sapling.root().to_bytes())
        .map_err(|error| format!("invalid Sapling root for history: {error}"))?;
    let orchard_root = zebra_chain::orchard::tree::Root::try_from(orchard.root().to_repr())
        .map_err(|error| format!("invalid Orchard root for history: {error}"))?;
    let ironwood_root = zebra_chain::orchard::tree::Root::try_from(ironwood.root().to_repr())
        .map_err(|error| format!("invalid Ironwood root for history: {error}"))?;
    let roots = BlockCommitmentTreeRoots {
        sapling: &sapling_root,
        orchard: &orchard_root,
        ironwood: &ironwood_root,
    };

    if is_ironwood_onward(upgrade) {
        history_append_version::<V3>(candidate, network, job, upgrade, branch, roots, HISTORY_V3_ENTRY_BYTES, "V3")
    } else {
        history_append_version::<V2>(candidate, network, job, upgrade, branch, roots, HISTORY_V2_ENTRY_BYTES, "V2")
    }
}

fn history_append_version<V: zebra_chain::primitives::zcash_history::Version>(
    candidate: &Candidate,
    network: &Network,
    job: &BoundJob,
    upgrade: NetworkUpgrade,
    branch: u32,
    roots: BlockCommitmentTreeRoots,
    entry_width: usize,
    history_version: &str,
) -> Result<Value, String> {
    match &job.history {
        None => {
            let (tree, entry) = Tree::<V>::new_from_block(network, Arc::clone(&candidate.block), roots)
                .map_err(|error| format!("creating {history_version} history tree: {error}"))?;
            let root: [u8; 32] = tree.hash().into();
            Ok(json!({
                "branchId": branch,
                "leafCount": 1,
                "nodeCount": 1,
                "root": display_hash(root),
                "peaks": [{ "index": 0, "entry": historical_history_entry_hex_width(&entry, entry_width)? }],
            }))
        }
        Some(parent) => {
            let parent_branch = u32::try_from(parent.required_u64("branchId")?)
                .map_err(|_| "history branchId exceeds u32".to_owned())?;
            if parent_branch != branch {
                return Err("history branch does not match the bound job upgrade".into());
            }
            let leaves = u32::try_from(parent.required_u64("leafCount")?)
                .map_err(|_| "history leafCount exceeds u32".to_owned())?;
            let nodes = u32::try_from(parent.required_u64("nodeCount")?)
                .map_err(|_| "history nodeCount exceeds u32".to_owned())?;
            if leaves == 0 || nodes != history_node_count(leaves as u64)? {
                return Err("history has invalid MMR geometry".into());
            }
            let expected_parent = parse_display_hash(parent.required_string("root")?)?;
            let peaks = parent
                .get("peaks")
                .and_then(Value::as_array)
                .ok_or_else(|| "history peaks must be an array".to_owned())?;
            let expected = history_peaks_for_leaves(leaves as u64)?;
            if peaks.len() != expected.len() {
                return Err("history peak count does not match MMR geometry".into());
            }
            let mut entries = BTreeMap::new();
            for (peak, expected_index) in peaks.iter().zip(expected) {
                let peak = exact_object(peak, &["entry", "index"], "history peak")?;
                let index = u32::try_from(peak.required_u64("index")?)
                    .map_err(|_| "history peak index exceeds u32".to_owned())?;
                if index != expected_index {
                    return Err("history peak index does not match MMR geometry".into());
                }
                let bytes = decode_hex(peak.required_string("entry")?, "history peak entry", entry_width)?;
                if bytes.len() != entry_width {
                    return Err(format!("{history_version} history peak has wrong fixed width"));
                }
                entries.insert(index, Entry::from_raw_bytes_padded(&bytes));
            }
            let mut tree = Tree::<V>::new_from_cache(network, upgrade, nodes, &entries, &BTreeMap::new())
                .map_err(|error| format!("reconstructing {history_version} history MMR: {error}"))?;
            let reconstructed_parent: [u8; 32] = tree.hash().into();
            if reconstructed_parent != expected_parent {
                return Err("history peaks do not reconstruct the claimed parent root".into());
            }
            let appended = tree
                .append_leaf(Arc::clone(&candidate.block), roots)
                .map_err(|error| format!("appending {history_version} history MMR: {error}"))?;
            let root: [u8; 32] = tree.hash().into();
            let next_leaves = leaves.checked_add(1).ok_or_else(|| "history leaf count overflowed".to_owned())?;
            let next_nodes = history_node_count(next_leaves as u64)?;
            let next_peaks = history_peaks_for_leaves(next_leaves as u64)?;
            if appended.is_empty() || next_peaks.len() > appended.len() + entries.len() {
                return Err(format!("{history_version} history append returned impossible peak set"));
            }
            // `Tree` returns all newly created leaf/internal nodes. Existing peaks remain available
            // in `entries`; replace only the right-hand portion determined by MMR append geometry.
            let mut result_peaks = entries;
            let mut next_position = nodes;
            let leaf = appended.first().ok_or_else(|| "history append omitted leaf".to_owned())?;
            result_peaks.insert(next_position, leaf.clone());
            next_position = next_position.checked_add(1).ok_or_else(|| "history node position overflowed".to_owned())?;
            let mut appended_index = 1usize;
            let mut low = leaves;
            while low & 1 == 1 {
                let node = appended.get(appended_index).ok_or_else(|| "history append omitted parent".to_owned())?;
                result_peaks.insert(next_position, node.clone());
                next_position = next_position.checked_add(1).ok_or_else(|| "history node position overflowed".to_owned())?;
                appended_index += 1;
                low >>= 1;
            }
            let peaks = next_peaks
                .into_iter()
                .map(|index| {
                    let entry = result_peaks
                        .get(&index)
                        .ok_or_else(|| "history append omitted expected peak".to_owned())?;
                    Ok(json!({
                        "index": index,
                        "entry": historical_history_entry_hex_width(entry, entry_width)?,
                    }))
                })
                .collect::<Result<Vec<_>, String>>()?;
            Ok(json!({
                "branchId": branch,
                "leafCount": next_leaves,
                "nodeCount": next_nodes,
                "root": display_hash(root),
                "peaks": peaks,
            }))
        }
    }
}

fn supported_upgrade(
    profile: &validation_core::historical::HistoricalProfile,
    network: &Network,
    height: Height,
) -> Result<NetworkUpgrade, String> {
    let upgrade = NetworkUpgrade::current(network, height);
    if upgrade >= NetworkUpgrade::Nu5 && profile::supports_upgrade(profile, upgrade) {
        Ok(upgrade)
    } else {
        Err("bound job is outside the profile's supported historical primitive domain".into())
    }
}

fn parent_history_branch(network: &Network, job: &BoundJob) -> Result<(), String> {
    let parent = job
        .history
        .as_ref()
        .ok_or_else(|| "ZIP-244 commitment requires parent history".to_owned())?;
    let parent_branch = u32::try_from(parent.required_u64("branchId")?)
        .map_err(|_| "history branchId exceeds u32".to_owned())?;
    let parent_height = job
        .height
        .checked_sub(1)
        .ok_or_else(|| "ZIP-244 commitment has no parent height".to_owned())?;
    let expected = NetworkUpgrade::current(network, Height(parent_height));
    let expected_branch = expected
        .branch_id()
        .map(u32::from)
        .ok_or_else(|| "parent history upgrade has no consensus branch id".to_owned())?;
    if parent_branch != expected_branch {
        return Err("ZIP-244 commitment history does not match the accepted parent epoch".into());
    }
    Ok(())
}

fn reply(fields: Value) -> Value {
    let mut object = Map::new();
    object.insert("schemaVersion".into(), json!(2));
    object.insert("outcome".into(), json!("ok"));
    if let Value::Object(fields) = fields {
        object.extend(fields);
    }
    Value::Object(object)
}

fn receipt(job: &BoundJob, ok: bool, code: &str) -> Value {
    json!({
        "job": job.original,
        "ok": ok,
        "code": code,
        "sigops": 0,
        "merkleRoot": "",
        "mutated": false,
        "sproutRoot": "",
        "sproutFrontier": "",
        "saplingRoot": "",
        "saplingFrontier": "",
        "anchorTrace": [],
        "history": Value::Null,
        "recoveredOutputs": [],
        "proofs": 0,
        "spendSignatures": 0,
        "bindingSignatures": 0,
    })
}

fn project_rejection(reason: &str) -> Value {
    json!({"schemaVersion": 2, "outcome": "rejected", "stage": "parse",
        "reasonCode": "non_canonical_block", "reason": reason})
}

fn project_block(candidate: &Candidate, raw_size: usize) -> Result<Value, String> {
    let header = candidate.block.header.as_ref();
    let transactions = candidate.block
        .transactions
        .iter()
        .map(|transaction| project_transaction(transaction))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(json!({
        "rawSha256": candidate.raw_sha256,
        "hash": candidate.block_hash,
        "parentHash": candidate.parent_hash,
        "version": header.version,
        "time": header.time.timestamp(),
        "nBits": u32::from_be_bytes(header.difficulty_threshold.bytes_in_display_order()),
        "merkleRoot": display_hash(header.merkle_root.0),
        "commitment": display_hash(header.commitment_bytes.0),
        "rawSize": raw_size,
        "transactions": transactions,
    }))
}

fn project_transaction(transaction: &Transaction) -> Result<Value, String> {
    let inputs = transaction
        .inputs()
        .into_iter()
        .map(|input| match input {
            transparent::Input::PrevOut { outpoint, unlock_script, sequence } => Ok(json!({
                "prevHash": display_hash(outpoint.hash.0),
                "index": outpoint.index,
                "sequence": sequence,
                "scriptSig": hex::encode(unlock_script.as_raw_bytes()),
            })),
            transparent::Input::Coinbase { sequence, .. } => Ok(json!({
                "prevHash": "0000000000000000000000000000000000000000000000000000000000000000",
                "index": u32::MAX,
                "sequence": sequence,
                "scriptSig": hex::encode(input.coinbase_script().ok_or_else(|| "coinbase script is not canonical".to_owned())?),
            })),
        })
        .collect::<Result<Vec<_>, String>>()?;
    let outputs = transaction
        .outputs()
        .iter()
        .map(|output| {
            let value = i64::try_from(output.value.zatoshis()).map_err(|_| "transparent output value exceeds i64".to_owned())?;
            Ok(json!({ "value": value, "scriptPubKey": hex::encode(output.lock_script.as_raw_bytes()) }))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let joinsplits = transaction
        .sprout_joinsplit_descriptions()
        .map(|joinsplit| json!({
            "vpubOld": i64::from(joinsplit.vpub_old()),
            "vpubNew": i64::from(joinsplit.vpub_new()),
            "anchor": display_hash(*joinsplit.anchor()),
            "nullifiers": joinsplit.nullifiers().iter().map(|value| display_hash(*value)).collect::<Vec<_>>(),
            "commitments": joinsplit.commitments().iter().map(|value| display_hash(*value)).collect::<Vec<_>>(),
        }))
        .collect::<Vec<_>>();
    let sapling_spends = transaction
        .sapling_spends()
        .map(|spend| json!({
            "anchor": display_hash(spend.anchor().to_bytes()),
            "nullifier": display_hash(spend.nullifier().0),
        }))
        .collect::<Vec<_>>();
    let sapling_commitments = transaction
        .sapling_note_commitments()
        .map(|commitment| display_hash(commitment.to_bytes()))
        .collect::<Vec<_>>();
    let project_bundle = |bundle: &orchard::Bundle<orchard::bundle::Authorized, zcash_protocol::value::ZatBalance>| {
        let proof_length = u32::try_from(bundle.authorization().proof().as_ref().len())
            .map_err(|_| "serialized Action proof field exceeds u32".to_owned())?;
        Ok::<_, String>(json!({
            "enableSpends": bundle.flags().spends_enabled(),
            "enableOutputs": bundle.flags().outputs_enabled(),
            "enableCrossAddress": bundle.flag_byte() & 4 != 0,
            "valueBalance": i64::from(*bundle.value_balance()),
            "anchor": display_hash(bundle.anchor().to_bytes()),
            "actions": bundle.actions().iter().map(|action| json!({
                "nullifier": display_hash(action.nullifier().to_bytes()),
                "commitment": orchard_commitment_display(action.cmx().to_bytes()),
            })).collect::<Vec<_>>(),
            "proofLength": proof_length,
        }))
    };
    let orchard = transaction.orchard_bundle().map(project_bundle).transpose()?;
    let ironwood = transaction.ironwood_bundle().map(project_bundle).transpose()?;
    let version = transaction.version();
    let consensus_branch_id = match transaction.tx_version() {
        TxVersion::V5 | TxVersion::V6 => Some(u32::from(transaction.consensus_branch_id())),
        _ => None,
    };
    let auth_digest = transaction.auth_digest().map(|digest| display_hash(digest.0));
    Ok(json!({
        "hash": display_hash(transaction.hash().0),
        "version": version,
        "overwintered": transaction.is_overwintered(),
        "versionGroupId": transaction.version_group_id(),
        "expiryHeight": transaction.expiry_height().map(u32::from).unwrap_or(0),
        "saplingBalance": i64::from(transaction.sapling_value_balance().sapling_amount()),
        "rawSize": transaction.zcash_serialized_size(),
        "lockTime": transaction.raw_lock_time(),
        "inputs": inputs,
        "outputs": outputs,
        "joinSplits": joinsplits,
        "saplingSpends": sapling_spends,
        "saplingCommitments": sapling_commitments,
        "consensusBranchId": consensus_branch_id,
        "authDigest": auth_digest,
        "orchard": orchard,
        "ironwood": ironwood,
    }))
}

fn transaction_merkle_and_mutation(block: &Block) -> ([u8; 32], bool) {
    let mut hashes = block.transactions.iter().map(|transaction| transaction.hash().0).collect::<Vec<_>>();
    let mut mutated = false;
    while hashes.len() > 1 {
        let mut next = Vec::with_capacity(hashes.len().div_ceil(2));
        for pair in hashes.chunks(2) {
            if pair.len() == 2 && pair[0] == pair[1] {
                mutated = true;
            }
            next.push(double_sha256(&pair[0], pair.get(1).unwrap_or(&pair[0])));
        }
        hashes = next;
    }
    (hashes[0], mutated)
}

fn double_sha256(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut first = Sha256::new();
    first.update(left);
    first.update(right);
    let first = first.finalize();
    Sha256::digest(first).into()
}

fn parse_sprout_frontier(bytes: &str) -> Result<Frontier<zebra_chain::sprout::tree::Node, 29>, String> {
    parse_sprout_frontier_bytes(&decode_hex(bytes, "sproutFrontier", 4096)?)
}

fn parse_sprout_frontier_bytes(
    bytes: &[u8],
) -> Result<Frontier<zebra_chain::sprout::tree::Node, 29>, String> {
    parse_cdata_frontier(bytes, 29, |raw| {
        serde_json::from_value(Value::Array(raw.into_iter().map(|byte| json!(byte)).collect()))
            .map_err(|error| format!("invalid Sprout frontier node: {error}"))
    })
}

fn write_sprout_frontier(frontier: &Frontier<zebra_chain::sprout::tree::Node, 29>) -> Result<Vec<u8>, String> {
    write_cdata_frontier(frontier, |node| {
        bytes_from_json_node(&serde_json::to_value(node).map_err(|error| error.to_string())?)
    })
}

fn parse_sapling_frontier(bytes: &str) -> Result<Frontier<sapling_crypto::Node, 32>, String> {
    parse_cdata_frontier(&decode_hex(bytes, "saplingFrontier", 4096)?, 32, |raw| {
        Option::<sapling_crypto::Node>::from(sapling_crypto::Node::from_bytes(raw))
            .ok_or_else(|| "Sapling frontier contains a noncanonical node".to_owned())
    })
}

fn write_sapling_frontier(frontier: &Frontier<sapling_crypto::Node, 32>) -> Result<Vec<u8>, String> {
    write_cdata_frontier(frontier, |node| Ok(node.to_bytes()))
}

fn parse_orchard_frontier_hex(
    text: &str,
) -> Result<Frontier<zebra_chain::orchard::tree::Node, 32>, String> {
    parse_action_frontier(&decode_hex(text, "orchardFrontier", 4096)?, "orchardFrontier", "Orchard")
}

fn parse_ironwood_frontier_hex(
    text: &str,
) -> Result<Frontier<zebra_chain::orchard::tree::Node, 32>, String> {
    parse_action_frontier(&decode_hex(text, "ironwoodFrontier", 4096)?, "ironwoodFrontier", "Ironwood")
}

fn parse_orchard_frontier(bytes: &[u8]) -> Result<Frontier<zebra_chain::orchard::tree::Node, 32>, String> {
    parse_action_frontier(bytes, "orchardFrontier", "Orchard")
}

fn parse_action_frontier(
    bytes: &[u8],
    field: &str,
    pool: &str,
) -> Result<Frontier<zebra_chain::orchard::tree::Node, 32>, String> {
    if bytes.is_empty() {
        return Err(format!("{field} must be nonempty canonical hex"));
    }
    let mut reader = Cursor::new(bytes);
    let frontier = zcash_primitives::merkle_tree::read_frontier_v1(&mut reader)
        .map_err(|error| format!("reading {pool} write_frontier_v1: {error}"))?;
    if reader.position() != bytes.len() as u64 {
        return Err(format!("{pool} frontier has trailing bytes"));
    }
    let canonical = write_action_frontier(&frontier, pool)?;
    if canonical != bytes {
        return Err(format!("{pool} frontier is not canonical write_frontier_v1"));
    }
    Ok(frontier)
}

fn parse_cdata_frontier<N, const DEPTH: u8>(
    bytes: &[u8],
    depth: u8,
    mut decode_node: impl FnMut([u8; 32]) -> Result<N, String>,
) -> Result<Frontier<N, DEPTH>, String>
where
    N: Clone,
{
    let mut offset = 0usize;
    let left = read_cdata_option(bytes, &mut offset, &mut decode_node)?;
    let right = read_cdata_option(bytes, &mut offset, &mut decode_node)?;
    let parent_count = read_compact_size(bytes, &mut offset)?;
    if parent_count >= u64::from(depth) {
        return Err("note frontier parent count exceeds tree depth".into());
    }
    let mut parents = Vec::with_capacity(parent_count as usize);
    for _ in 0..parent_count {
        parents.push(read_cdata_option(bytes, &mut offset, &mut decode_node)?);
    }
    if offset != bytes.len() {
        return Err("note frontier has trailing bytes".into());
    }
    let Some(left) = left else {
        if right.is_some() || parent_count != 0 {
            return Err("empty note frontier contains right leaf or parents".into());
        }
        return Ok(Frontier::empty());
    };
    let mut position = if right.is_some() { 1u64 } else { 0u64 };
    let mut ommers = Vec::new();
    let leaf = match right {
        Some(right) => {
            ommers.push(left);
            right
        }
        None => left,
    };
    for (index, parent) in parents.into_iter().enumerate() {
        if let Some(parent) = parent {
            let bit = u32::try_from(index + 1).map_err(|_| "frontier bit index overflowed".to_owned())?;
            position |= 1u64.checked_shl(bit).ok_or_else(|| "frontier position overflowed".to_owned())?;
            ommers.push(parent);
        }
    }
    Frontier::from_parts(position.into(), leaf, ommers)
        .map_err(|_| "invalid note frontier geometry".into())
}

fn write_cdata_frontier<N, const DEPTH: u8>(
    frontier: &Frontier<N, DEPTH>,
    mut encode_node: impl FnMut(&N) -> Result<[u8; 32], String>,
) -> Result<Vec<u8>, String>
where
    N: Clone,
{
    let Some(inner) = frontier.value() else {
        return Ok(vec![0, 0, 0]);
    };
    let position = u64::from(inner.position());
    let mut ommers = inner.ommers().iter();
    let (left, right) = if position & 1 == 1 {
        (
            Some(ommers.next().ok_or_else(|| "right frontier omitted left leaf".to_owned())?),
            Some(inner.leaf()),
        )
    } else {
        (Some(inner.leaf()), None)
    };
    let parent_count = if position < 2 { 0 } else { 64 - position.leading_zeros() - 1 };
    if parent_count >= u32::from(DEPTH) {
        return Err("note frontier exceeds tree depth".into());
    }
    let mut bytes = Vec::new();
    write_cdata_option(&mut bytes, left, &mut encode_node)?;
    write_cdata_option(&mut bytes, right, &mut encode_node)?;
    write_compact_size(&mut bytes, u64::from(parent_count));
    for index in 0..parent_count {
        let bit = index + 1;
        let node = if (position >> bit) & 1 == 1 {
            Some(ommers.next().ok_or_else(|| "frontier omitted required parent".to_owned())?)
        } else {
            None
        };
        write_cdata_option(&mut bytes, node, &mut encode_node)?;
    }
    if ommers.next().is_some() {
        return Err("frontier has excess ommers".into());
    }
    Ok(bytes)
}

fn read_cdata_option<N>(
    bytes: &[u8],
    offset: &mut usize,
    decode_node: &mut impl FnMut([u8; 32]) -> Result<N, String>,
) -> Result<Option<N>, String> {
    let tag = *bytes.get(*offset).ok_or_else(|| "truncated note frontier option".to_owned())?;
    *offset += 1;
    match tag {
        0 => Ok(None),
        1 => {
            let raw: [u8; 32] = bytes
                .get(*offset..offset.saturating_add(32))
                .ok_or_else(|| "truncated note frontier node".to_owned())?
                .try_into()
                .map_err(|_| "note frontier node does not have 32 bytes".to_owned())?;
            *offset += 32;
            decode_node(raw).map(Some)
        }
        _ => Err("noncanonical note frontier option".into()),
    }
}

fn write_cdata_option<N>(
    bytes: &mut Vec<u8>,
    node: Option<&N>,
    encode_node: &mut impl FnMut(&N) -> Result<[u8; 32], String>,
) -> Result<(), String> {
    match node {
        None => bytes.push(0),
        Some(node) => {
            bytes.push(1);
            bytes.extend_from_slice(&encode_node(node)?);
        }
    }
    Ok(())
}

fn frontier_from_tree_json<N>(value: &Value, depth: u8) -> Result<Frontier<N, 32>, String>
where
    N: Clone + for<'de> serde::Deserialize<'de>,
{
    let frontier = value
        .get("inner")
        .and_then(|value| value.get("frontier"))
        .ok_or_else(|| "note tree omitted its canonical frontier".to_owned())?;
    if frontier.is_null() {
        return Ok(Frontier::empty());
    }
    let position = frontier
        .get("position")
        .and_then(Value::as_u64)
        .ok_or_else(|| "note tree frontier omitted position".to_owned())?;
    if position >= 1u64.checked_shl(u32::from(depth)).unwrap_or(u64::MAX) {
        return Err("note tree position exceeds depth".into());
    }
    let leaf = frontier
        .get("leaf")
        .and_then(Value::as_object)
        .ok_or_else(|| "note tree frontier omitted leaf".to_owned())?;
    let (leaf, mut ommers) = if let Some(left) = leaf.get("Left") {
        (node_from_json(left)?, Vec::new())
    } else if let Some(right) = leaf.get("Right").and_then(Value::as_array) {
        if right.len() != 2 {
            return Err("right note frontier leaf has wrong arity".into());
        }
        (node_from_json(&right[1])?, vec![node_from_json(&right[0])?])
    } else {
        return Err("note tree frontier has unknown leaf form".into());
    };
    let additional = frontier
        .get("ommers")
        .and_then(Value::as_array)
        .ok_or_else(|| "note tree frontier omitted ommers".to_owned())?;
    ommers.extend(additional.iter().map(node_from_json).collect::<Result<Vec<N>, _>>()?);
    Frontier::from_parts(position.into(), leaf, ommers)
        .map_err(|_| "note tree frontier has invalid geometry".into())
}

fn node_from_json<N>(value: &Value) -> Result<N, String>
where
    N: for<'de> serde::Deserialize<'de>,
{
    serde_json::from_value(value.clone()).map_err(|error| format!("invalid note tree node: {error}"))
}

fn bytes_from_json_node(value: &Value) -> Result<[u8; 32], String> {
    let bytes = value
        .as_array()
        .ok_or_else(|| "note node is not a byte array".to_owned())?
        .iter()
        .map(|value| value.as_u64().and_then(|value| u8::try_from(value).ok()))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| "note node contains a non-byte".to_owned())?;
    bytes.try_into().map_err(|_| "note node does not have 32 bytes".into())
}

fn read_compact_size(bytes: &[u8], offset: &mut usize) -> Result<u64, String> {
    let tag = *bytes.get(*offset).ok_or_else(|| "truncated CompactSize".to_owned())?;
    *offset += 1;
    let (width, minimum) = match tag {
        0..=252 => return Ok(u64::from(tag)),
        253 => (2usize, 253u64),
        254 => (4usize, 65_536u64),
        255 => (8usize, 4_294_967_296u64),
    };
    let raw = bytes
        .get(*offset..offset.saturating_add(width))
        .ok_or_else(|| "truncated CompactSize".to_owned())?;
    *offset += width;
    let mut padded = [0u8; 8];
    padded[..width].copy_from_slice(raw);
    let value = u64::from_le_bytes(padded);
    if value < minimum {
        return Err("noncanonical CompactSize".into());
    }
    Ok(value)
}

fn write_compact_size(bytes: &mut Vec<u8>, value: u64) {
    match value {
        0..=252 => bytes.push(value as u8),
        253..=0xffff => {
            bytes.push(253);
            bytes.extend_from_slice(&(value as u16).to_le_bytes());
        }
        0x1_0000..=0xffff_ffff => {
            bytes.push(254);
            bytes.extend_from_slice(&(value as u32).to_le_bytes());
        }
        _ => {
            bytes.push(255);
            bytes.extend_from_slice(&value.to_le_bytes());
        }
    }
}

fn history_node_count(leaves: u64) -> Result<u32, String> {
    let nodes = leaves
        .checked_mul(2)
        .and_then(|value| value.checked_sub(u64::from(leaves.count_ones())))
        .ok_or_else(|| "history node count overflowed".to_owned())?;
    u32::try_from(nodes).map_err(|_| "history node count exceeds u32".to_owned())
}

fn history_peaks_for_leaves(leaves: u64) -> Result<Vec<u32>, String> {
    let mut peaks = Vec::new();
    let mut prefix = 0u64;
    for height in (0..64).rev() {
        let span = 1u64 << height;
        if leaves & span == 0 {
            continue;
        }
        let end = prefix.checked_add(span).ok_or_else(|| "history peak prefix overflowed".to_owned())?;
        let position = u64::from(history_node_count(end)?)
            .checked_sub(1)
            .ok_or_else(|| "history peak position underflowed".to_owned())?;
        peaks.push(u32::try_from(position).map_err(|_| "history peak position exceeds u32".to_owned())?);
        prefix = end;
    }
    Ok(peaks)
}

fn exact_object<'a>(value: &'a Value, keys: &[&str], label: &str) -> Result<&'a Object, String> {
    let object = value.as_object().ok_or_else(|| format!("{label} must be an object"))?;
    if object.len() != keys.len() || keys.iter().any(|key| !object.contains_key(*key)) {
        return Err(format!("{label} has an invalid field shape"));
    }
    Ok(object)
}

trait ObjectExt {
    fn required_string(&self, key: &str) -> Result<&str, String>;
    fn required_u64(&self, key: &str) -> Result<u64, String>;
    fn required_i64(&self, key: &str) -> Result<i64, String>;
}

impl ObjectExt for Object {
    fn required_string(&self, key: &str) -> Result<&str, String> {
        self.get(key)
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{key} must be a string"))
    }

    fn required_u64(&self, key: &str) -> Result<u64, String> {
        self.get(key)
            .and_then(Value::as_u64)
            .ok_or_else(|| format!("{key} must be a natural number"))
    }

    fn required_i64(&self, key: &str) -> Result<i64, String> {
        self.get(key)
            .and_then(Value::as_i64)
            .ok_or_else(|| format!("{key} must be a signed integer"))
    }
}

fn natural(value: u64, label: &str, maximum: u64) -> Result<u64, String> {
    if value <= maximum {
        Ok(value)
    } else {
        Err(format!("{label} exceeds its primitive range"))
    }
}

fn decode_hex(text: &str, label: &str, maximum: usize) -> Result<Vec<u8>, String> {
    if text.len() % 2 != 0 || text.len() / 2 > maximum {
        return Err(format!("{label} has invalid hex length"));
    }
    hex::decode(text).map_err(|error| format!("{label} is not hex: {error}"))
}

fn parse_display_hash(text: &str) -> Result<[u8; 32], String> {
    let mut bytes: [u8; 32] = decode_hex(text, "hash", 32)?
        .try_into()
        .map_err(|_| "hash must have 32 bytes".to_owned())?;
    bytes.reverse();
    Ok(bytes)
}

fn display_hash(mut bytes: [u8; 32]) -> String {
    bytes.reverse();
    hex::encode(bytes)
}

fn orchard_commitment_display(mut bytes: [u8; 32]) -> String {
    bytes.reverse();
    hex::encode(bytes)
}

fn orchard_node_display(node: &zebra_chain::orchard::tree::Node) -> String {
    display_hash(node.to_repr())
}
