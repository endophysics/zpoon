use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::Arc,
    time::Duration,
};

use serde_json::{json, Value};
use tokio::time::timeout;
use tower::ServiceExt;
use validation_core::historical::{HistoricalProfile, PrefixEntry, HISTORICAL_HEADER_CAPACITY};
use zebra_chain::{
    block::{Block, Hash, Height},
    history_tree::NonEmptyHistoryTree,
    parameters::{Network, NetworkUpgrade},
    primitives::zcash_history::{BlockCommitmentTreeRoots, Entry},
    serialization::BytesInDisplayOrder,
    sprout,
    transparent::OutPoint,
    work::difficulty::Work,
};
use zebra_state::{ReadRequest, ReadResponse, ReadStateService};

const STATE_REQUEST_TIMEOUT: Duration = Duration::from_secs(60);
const SNAPSHOT_PAGE_ENTRIES: usize = 256;
const HISTORY_V1_ENTRY_BYTES: usize = 180;
const HISTORY_V3_ENTRY_BYTES: usize = 326;

#[derive(Clone, Debug)]
pub struct CommittedBlock {
    pub height: u32,
    pub block_hash: String,
    pub raw_sha256: String,
}

pub struct Snapshot<'a> {
    metadata: Value,
    stored_nsm_value_balance: i64,
    headers: &'a VecDeque<HeaderEntry>,
    utxos: &'a BTreeMap<(String, u32), TrackedUtxo>,
    sprout_anchors: &'a BTreeMap<String, Value>,
    sprout_nullifiers: &'a BTreeSet<String>,
    sapling_anchors: &'a BTreeSet<String>,
    sapling_nullifiers: &'a BTreeSet<String>,
    orchard: Option<(&'a BTreeSet<String>, &'a BTreeSet<String>)>,
    ironwood: Option<(&'a BTreeSet<String>, &'a BTreeSet<String>)>,
    history_peaks: Vec<Value>,
    prefix: &'a [PrefixEntry],
    candidates: &'a [CommittedBlock],
    read_state: ReadStateService,
}

impl Snapshot<'_> {
    pub fn metadata(&self) -> &Value {
        &self.metadata
    }

    /// The amount persisted by the reference state, before the NU7 seed interpretation.
    pub fn stored_nsm_value_balance(&self) -> i64 {
        self.stored_nsm_value_balance
    }

    pub fn counts(&self) -> Value {
        let mut counts = json!({
            "headers": self.headers.len(),
            "utxos": self.utxos.len(),
            "sproutAnchors": self.sprout_anchors.len(),
            "sproutNullifiers": self.sprout_nullifiers.len(),
            "saplingAnchors": self.sapling_anchors.len(),
            "saplingNullifiers": self.sapling_nullifiers.len(),
            "historyPeaks": self.history_peaks.len(),
            "prefix": self.prefix.len() + self.candidates.len(),
        });
        if let Some((anchors, nullifiers)) = self.orchard {
            counts["orchardAnchors"] = json!(anchors.len());
            counts["orchardNullifiers"] = json!(nullifiers.len());
        }
        if let Some((anchors, nullifiers)) = self.ironwood {
            counts["ironwoodAnchors"] = json!(anchors.len());
            counts["ironwoodNullifiers"] = json!(nullifiers.len());
        }
        counts
    }

    pub async fn visit_pages<F>(&self, mut emit: F) -> Result<(), String>
    where
        F: FnMut(&str, u64, &[Value]) -> Result<(), String>,
    {
        emit_values(
            "headers",
            self.headers.iter().map(|header| {
                json!({
                    "hash": display_hex(header.hash.bytes_in_display_order()),
                    "time": header.time,
                    "nBits": header.n_bits,
                })
            }),
            &mut emit,
        )?;
        emit_utxos(&self.read_state, &self.utxos, &mut emit).await?;
        emit_values("sproutAnchors", self.sprout_anchors.values().cloned(), &mut emit)?;
        emit_values(
            "sproutNullifiers",
            self.sprout_nullifiers.iter().cloned().map(Value::String),
            &mut emit,
        )?;
        emit_values(
            "saplingAnchors",
            self.sapling_anchors.iter().cloned().map(Value::String),
            &mut emit,
        )?;
        emit_values(
            "saplingNullifiers",
            self.sapling_nullifiers.iter().cloned().map(Value::String),
            &mut emit,
        )?;
        emit_values("historyPeaks", self.history_peaks.iter().cloned(), &mut emit)?;
        emit_values(
            "prefix",
            self.prefix.iter().map(|entry| (entry.height, entry.block_hash.as_str(), entry.raw_sha256.as_str()))
                .chain(self.candidates.iter().map(|entry| (entry.height, entry.block_hash.as_str(), entry.raw_sha256.as_str())))
                .map(|(height, hash, sha256)| json!({
                    "height": height, "blockHash": hash, "rawSha256": sha256,
                })),
            &mut emit,
        )?;
        // The native oracle owns sets, whose expected Lean map payload is the key itself.
        let map_entry = |key: &String| json!({"key": key, "value": key});
        if let Some((anchors, nullifiers)) = self.orchard {
            emit_values("orchardAnchors", anchors.iter().map(map_entry), &mut emit)?;
            emit_values(
                "orchardNullifiers",
                nullifiers.iter().map(map_entry),
                &mut emit,
            )?;
        }
        if let Some((anchors, nullifiers)) = self.ironwood {
            emit_values("ironwoodAnchors", anchors.iter().map(map_entry), &mut emit)?;
            emit_values(
                "ironwoodNullifiers",
                nullifiers.iter().map(map_entry),
                &mut emit,
            )?;
        }
        Ok(())
    }
}

pub async fn capture<'a>(
    profile: &HistoricalProfile,
    profile_sha256: &str,
    collector: &'a Collector,
    prefix: &'a [PrefixEntry],
    candidates: &'a [CommittedBlock],
    read_state: &ReadStateService,
) -> Result<Snapshot<'a>, String> {

    let ReadResponse::ChainInfo(chain_info) = state_request(read_state, ReadRequest::ChainInfo).await?
    else {
        return Err("Zebra returned the wrong response for chain information".into());
    };
    let tip = collector
        .tip
        .as_ref()
        .ok_or_else(|| "snapshot cannot export an empty chain".to_owned())?;
    if chain_info.tip_height.0 != tip.height || chain_info.tip_hash != tip.hash {
        return Err("Zebra chain tip differs from the canonical raw replay".into());
    }

    let ReadResponse::SaplingTree(Some(actual_sapling)) = state_request(
        read_state,
        ReadRequest::AnyChainSaplingTree(tip.hash),
    )
    .await?
    else {
        return Err("Zebra did not expose the active Sapling tree for the committed tip".into());
    };
    if actual_sapling.root() != collector.sapling.root()
        || actual_sapling.count() != collector.sapling.count()
    {
        return Err("Zebra Sapling tree differs from the canonical raw replay".into());
    }

    let finalized_sprout = read_state.db().sprout_tree_for_tip();
    if collector.candidate_count == 0 && finalized_sprout.root() != collector.sprout.root() {
        return Err("Zebra finalized Sprout tree differs from the canonical raw replay".into());
    }

    let history = collector.history.as_ref().map(|current| {
        json!({
            "branchId": profile.consensus.activations.branch_at(tip.height),
            "leafCount": collector.history_leaf_count,
            "nodeCount": current.size(),
            "root": display_hex(current.hash().bytes_in_display_order()),
        })
    });
    let observed_history = chain_info
        .chain_history_root
        .map(|root| display_hex(root.bytes_in_display_order()));
    if history.as_ref().and_then(|value| value.get("root")).and_then(Value::as_str)
        != observed_history.as_deref()
    {
        return Err("Zebra history root differs from the canonical raw replay".into());
    }

    let history_peaks = collector.history_peaks()?;

    let pools = chain_info.chain_value_pools;
    // Zebra installs the reserve in block A; the logical state has the configured seed at A - 1.
    let stored_nsm_value_balance = i64::try_from(u64::from(pools.nsm_amount()))
        .map_err(|_| "Zebra NSM value balance exceeds the historical signed domain".to_owned())?;
    let nu7_predecessor = profile
        .consensus
        .activations
        .nu7
        .map(|activation| {
            activation
                .checked_sub(1)
                .ok_or_else(|| "NU7 activation at genesis has no logical reserve predecessor".to_owned())
        })
        .transpose()?;
    let nsm_value_balance = if Some(tip.height) == nu7_predecessor {
        profile
            .consensus
            .nu7
            .as_ref()
            .map(|nu7| nu7.initial_nsm_value_balance)
            .unwrap_or(stored_nsm_value_balance)
    } else {
        stored_nsm_value_balance
    };
    if nsm_value_balance < 0 {
        return Err("historical logical NSM value balance is negative".into());
    }
    let mut metadata = json!({
        "profileId": profile.profile_id,
        "profileSha256": profile_sha256,
        "height": tip.height,
        "tip": display_hex(tip.hash.bytes_in_display_order()),
        "era": profile.consensus.activations.era_at(tip.height),
        "chainWork": collector.chain_work.to_string(),
        "sproutRoot": display_hex(collector.sprout.root().bytes_in_display_order()),
        "sproutFrontier": hex::encode(sprout_frontier_to_cdata(&collector.sprout)?),
        "sproutLeafCount": collector.sprout.count(),
        "sproutValueBalance": u64::from(pools.sprout_amount()),
        "saplingRoot": display_hex(actual_sapling.root().bytes_in_display_order()),
        "saplingFrontier": hex::encode(canonical_sapling_frontier(actual_sapling.to_rpc_bytes())?),
        "saplingLeafCount": actual_sapling.count(),
        "saplingValueBalance": u64::from(pools.sapling_amount()),
        "transparentValueBalance": u64::from(pools.transparent_amount()),
        "deferredValueBalance": u64::from(pools.deferred_amount()),
        "nsmValueBalance": nsm_value_balance,
        "history": history,
        "inactiveComponents": ["orchard", "ironwood"],
    });
    let orchard = if profile.consensus.activations.nu5.is_some_and(|activation| tip.height >= activation) {
        let ReadResponse::OrchardTree(Some(actual)) =
            state_request(read_state, ReadRequest::AnyChainOrchardTree(tip.hash)).await?
        else {
            return Err("Zebra did not expose the active Orchard tree for its accepted tip".into());
        };
        if actual.root() != collector.orchard.root() || actual.count() != collector.orchard.count() {
            return Err("Zebra Orchard frontier disagrees with the independently collected canonical blocks".into());
        }
        metadata["orchardRoot"] = json!(orchard_root_display(actual.root()));
        metadata["orchardFrontier"] = json!(hex::encode(super::nu5_primitives::orchard_frontier_bytes(&actual)?));
        metadata["orchardLeafCount"] = json!(actual.count());
        metadata["orchardValueBalance"] = json!(u64::from(pools.orchard_amount()));
        metadata["inactiveComponents"] = json!(["ironwood"]);
        Some((&collector.orchard_anchors, &collector.orchard_nullifiers))
    } else {
        None
    };
    let ironwood = if profile.consensus.activations.nu6_3.is_some_and(|activation| tip.height >= activation) {
        let ReadResponse::IronwoodTree(Some(actual)) =
            state_request(read_state, ReadRequest::AnyChainIronwoodTree(tip.hash)).await?
        else {
            return Err("Zebra did not expose the active Ironwood tree for its accepted tip".into());
        };
        if actual.root() != collector.ironwood.root() || actual.count() != collector.ironwood.count() {
            return Err("Zebra Ironwood tree differs from the canonical raw replay".into());
        }
        metadata["ironwoodRoot"] = json!(orchard_root_display(actual.root()));
        metadata["ironwoodFrontier"] = json!(hex::encode(super::nu5_primitives::orchard_frontier_bytes(&actual)?));
        metadata["ironwoodLeafCount"] = json!(actual.count());
        metadata["ironwoodValueBalance"] = json!(u64::from(pools.ironwood_amount()));
        metadata["inactiveComponents"] = json!([]);
        Some((&collector.ironwood_anchors, &collector.ironwood_nullifiers))
    } else {
        None
    };
    Ok(Snapshot {
        metadata,
        stored_nsm_value_balance,
        headers: &collector.headers,
        utxos: &collector.utxos,
        sprout_anchors: &collector.sprout_anchors,
        sprout_nullifiers: &collector.sprout_nullifiers,
        sapling_anchors: &collector.sapling_anchors,
        sapling_nullifiers: &collector.sapling_nullifiers,
        orchard,
        ironwood,
        history_peaks,
        prefix,
        candidates,
        read_state: read_state.clone(),
    })
}

// Zebra's RPC encoding includes every absent parent slot. The original SDK's
// appendable CDataStream frontier ends at the last populated parent instead.
fn canonical_sapling_frontier(mut encoded: Vec<u8>) -> Result<Vec<u8>, String> {
    fn node(bytes: &[u8], cursor: &mut usize) -> Result<bool, String> {
        match bytes.get(*cursor) {
            Some(0) => {
                *cursor += 1;
                Ok(false)
            }
            Some(1) if bytes.len() - *cursor >= 33 => {
                *cursor += 33;
                Ok(true)
            }
            _ => Err("Zebra returned a malformed Sapling optional node".into()),
        }
    }
    let mut cursor = 0;
    node(&encoded, &mut cursor)?;
    node(&encoded, &mut cursor)?;
    let count_offset = cursor;
    let count = *encoded.get(cursor).ok_or("Zebra omitted the Sapling parent count")?;
    if count > 31 {
        return Err("Zebra Sapling parent count exceeds the source tree depth".into());
    }
    cursor += 1;
    let mut retained_end = cursor;
    let mut retained_count = 0;
    for index in 0..count {
        if node(&encoded, &mut cursor)? {
            retained_end = cursor;
            retained_count = index + 1;
        }
    }
    if cursor != encoded.len() {
        return Err("Zebra Sapling frontier has trailing bytes".into());
    }
    encoded[count_offset] = retained_count;
    encoded.truncate(retained_end);
    Ok(encoded)
}

#[cfg(test)]
mod sapling_frontier_tests {
    use super::canonical_sapling_frontier;

    #[test]
    fn canonical_sapling_frontier_matches_original_two_leaf_state() {
        // Original fully validated200,9 Heartwood parent, retained at height9.
        let original = hex::decode(concat!(
            "012c779a83844109830f16bece057bd33e1ec7b5c327d94610aba967fc117f121f",
            "016f01c8eb5f7d961caecfe357e7552369cdf8f13730e3c476c9b26a0e1badcd3a00"
        )).expect("retained original frontier");
        let mut rpc = original[..original.len() - 1].to_vec();
        rpc.push(31);
        rpc.extend_from_slice(&[0; 31]);
        assert_eq!(canonical_sapling_frontier(rpc).expect("RPC frontier"), original);
    }

    #[test]
    fn canonical_sapling_frontier_preserves_internal_empty_parents() {
        let node = hex::decode("2c779a83844109830f16bece057bd33e1ec7b5c327d94610aba967fc117f121f")
            .expect("retained Sapling node");
        let mut expected = vec![1];
        expected.extend_from_slice(&node);
        expected.extend_from_slice(&[0, 2, 0, 1]);
        expected.extend_from_slice(&node);
        let mut rpc = expected.clone();
        rpc[34] = 4;
        rpc.extend_from_slice(&[0, 0]);
        assert_eq!(canonical_sapling_frontier(rpc).expect("RPC frontier"), expected);
    }
}

pub(super) struct Collector {
    network: Network,
    tip: Option<Tip>,
    chain_work: u128,
    headers: VecDeque<HeaderEntry>,
    utxos: BTreeMap<(String, u32), TrackedUtxo>,
    sprout: sprout::tree::NoteCommitmentTree,
    sprout_anchors: BTreeMap<String, Value>,
    sprout_nullifiers: BTreeSet<String>,
    sapling: zebra_chain::sapling::tree::NoteCommitmentTree,
    sapling_anchors: BTreeSet<String>,
    sapling_nullifiers: BTreeSet<String>,
    orchard: zebra_chain::orchard::tree::NoteCommitmentTree,
    orchard_anchors: BTreeSet<String>,
    orchard_nullifiers: BTreeSet<String>,
    ironwood: zebra_chain::orchard::tree::NoteCommitmentTree,
    ironwood_anchors: BTreeSet<String>,
    ironwood_nullifiers: BTreeSet<String>,
    history: Option<NonEmptyHistoryTree>,
    history_leaf_count: u64,
    candidate_count: usize,
}

struct Tip {
    height: u32,
    hash: Hash,
}

struct HeaderEntry {
    hash: Hash,
    time: u32,
    n_bits: u32,
}

struct TrackedUtxo {
    serialized_hash: [u8; 32],
    origin_version: u32,
}

impl Collector {
    pub(super) fn new(network: &Network) -> Self {
        let ironwood = zebra_chain::orchard::tree::NoteCommitmentTree::default();
        let mut ironwood_anchors = BTreeSet::new();
        ironwood_anchors.insert(orchard_root_display(ironwood.root()));
        Self {
            network: network.clone(),
            tip: None,
            chain_work: 0,
            headers: VecDeque::with_capacity(HISTORICAL_HEADER_CAPACITY),
            utxos: BTreeMap::new(),
            sprout: Default::default(),
            sprout_anchors: BTreeMap::new(),
            sprout_nullifiers: BTreeSet::new(),
            sapling: Default::default(),
            sapling_anchors: BTreeSet::new(),
            sapling_nullifiers: BTreeSet::new(),
            orchard: Default::default(),
            orchard_anchors: BTreeSet::new(),
            orchard_nullifiers: BTreeSet::new(),
            ironwood,
            ironwood_anchors,
            ironwood_nullifiers: BTreeSet::new(),
            history: None,
            history_leaf_count: 0,
            candidate_count: 0,
        }
    }


    pub(super) fn push(
        &mut self,
        expected_height: u32,
        expected_hash: &str,
        original_prefix: bool,
        block: Arc<Block>,
    ) -> Result<(), String> {
        let height = block
            .coinbase_height()
            .ok_or_else(|| "canonical raw block has no coinbase height".to_owned())?;
        if height.0 != expected_height || display_hex(block.hash().bytes_in_display_order()) != expected_hash {
            return Err("raw block does not bind its indexed height and hash".into());
        }
        if self.tip.as_ref().is_some_and(|tip| height.0 != tip.height.saturating_add(1)) {
            return Err("raw snapshot input has a non-contiguous height sequence".into());
        }
        if self.tip.is_none() && height != Height::MIN {
            return Err("raw snapshot input does not start at genesis".into());
        }
        if !original_prefix {
            self.candidate_count = self.candidate_count.saturating_add(1);
        }

        let work = Work::try_from(
            block
                .header
                .difficulty_threshold
                .to_expanded()
                .ok_or_else(|| "accepted block has an invalid compact difficulty".to_owned())?,
        )
        .map_err(|_| "accepted block work exceeds Zebra's representable work domain".to_owned())?;
        self.chain_work = self
            .chain_work
            .checked_add(work.as_u128())
            .ok_or_else(|| "chain work overflow".to_owned())?;
        self.headers.push_back(HeaderEntry {
            hash: block.hash(),
            time: u32::try_from(block.header.time.timestamp()).map_err(|_| "accepted block timestamp is outside uint32")?,
            n_bits: u32::from_be_bytes(block.header.difficulty_threshold.bytes_in_display_order()),
        });
        if self.headers.len() > HISTORICAL_HEADER_CAPACITY {
            self.headers.pop_front();
        }

        for transaction in &block.transactions {
            for input in transaction.inputs() {
                if let Some(outpoint) = input.outpoint() {
                    self.utxos
                        .remove(&(display_hex(outpoint.hash.bytes_in_display_order()), outpoint.index));
                }
            }
            let tx_hash = transaction.hash();
            let serialized_hash = tx_hash.bytes_in_serialized_order();
            let display_hash = display_hex(tx_hash.bytes_in_display_order());
            for (index, output) in transaction.outputs().iter().enumerate() {
                let script = output.lock_script.as_raw_bytes();
                if height == Height::MIN || script.first() == Some(&0x6a) || script.len() > 10_000 {
                    continue;
                }
                let index = u32::try_from(index)
                    .map_err(|_| "transaction output index does not fit uint32".to_owned())?;
                self.utxos.insert(
                    (display_hash.clone(), index),
                    TrackedUtxo {
                        serialized_hash,
                        origin_version: transaction.version(),
                    },
                );
            }
            for nullifier in transaction.sprout_nullifiers() {
                self.sprout_nullifiers
                    .insert(display_hex(nullifier.bytes_in_display_order()));
            }
            for nullifier in transaction.sapling_nullifiers() {
                self.sapling_nullifiers
                    .insert(display_hex(reverse_bytes(<[u8; 32]>::from(nullifier))));
            }
            for nullifier in transaction.orchard_nullifiers() {
                self.orchard_nullifiers.insert(hex::encode(reverse_bytes(<[u8; 32]>::from(nullifier))));
            }
            for nullifier in transaction.ironwood_nullifiers() {
                self.ironwood_nullifiers.insert(hex::encode(reverse_bytes(<[u8; 32]>::from(nullifier))));
            }
        }

        for commitment in block.sprout_note_commitments() {
            self.sprout
                .append(commitment)
                .map_err(|error| format!("appending Sprout commitment: {error}"))?;
        }
        let sprout_root = display_hex(self.sprout.root().bytes_in_display_order());
        self.sprout_anchors.insert(
            sprout_root.clone(),
            json!({
                "root": sprout_root,
                "frontier": hex::encode(sprout_frontier_to_cdata(&self.sprout)?),
                "leafCount": self.sprout.count(),
            }),
        );

        for commitment in block.sapling_note_commitments() {
            self.sapling
                .append(commitment)
                .map_err(|error| format!("appending Sapling commitment: {error}"))?;
        }
        self.sapling_anchors
            .insert(display_hex(self.sapling.root().bytes_in_display_order()));
        let sapling_root = self.sapling.root();
        if let Some(activation) = NetworkUpgrade::Nu5.activation_height(&self.network) {
            if height == activation {
                self.orchard_anchors.insert(orchard_root_display(self.orchard.root()));
            }
            if height >= activation {
                for commitment in block.orchard_note_commitments() {
                    self.orchard.append(commitment).map_err(|error| format!("appending Orchard commitment: {error}"))?;
                }
                self.orchard_anchors.insert(orchard_root_display(self.orchard.root()));
            }
        }
        let orchard_root = self.orchard.root();
        for commitment in block.ironwood_note_commitments() {
            self.ironwood.append(commitment).map_err(|error| format!("appending Ironwood commitment: {error}"))?;
        }
        self.ironwood_anchors.insert(orchard_root_display(self.ironwood.root()));
        let ironwood_root = self.ironwood.root();

        let roots = BlockCommitmentTreeRoots {
            sapling: &sapling_root,
            orchard: &orchard_root,
            ironwood: &ironwood_root,
        };
        let heartwood = NetworkUpgrade::Heartwood.activation_height(&self.network);
        if heartwood.is_some_and(|activation| activation == height) {
            self.history = Some(
                NonEmptyHistoryTree::from_block(&self.network, block.clone(), roots)
                    .map_err(|error| format!("creating Canopy history tree: {error}"))?,
            );
            self.history_leaf_count = 1;
        } else if heartwood.is_some_and(|activation| height > activation) {
            let history = self
                .history
                .as_mut()
                .ok_or_else(|| "history tree is absent after Heartwood activation".to_owned())?;
            history
                .push(block.clone(), roots)
                .map_err(|error| format!("updating Canopy history tree: {error}"))?;
            // Zebra initializes a fresh epoch as a single MMR node.
            self.history_leaf_count = if history.size() == 1 {
                1
            } else {
                self.history_leaf_count.saturating_add(1)
            };
        } else if self.history.is_some() {
            return Err("history tree exists before Heartwood activation".into());
        }
        self.tip = Some(Tip {
            height: height.0,
            hash: block.hash(),
        });
        Ok(())
    }

    fn history_peaks(&self) -> Result<Vec<Value>, String> {
        let Some(history) = self.history.as_ref() else {
            return Ok(Vec::new());
        };
        let upgrade = NetworkUpgrade::current(&self.network, history.current_height());
        history
            .peaks()
            .iter()
            .map(|(index, entry)| {
                let entry = match upgrade {
                    NetworkUpgrade::Heartwood | NetworkUpgrade::Canopy => entry_hex(entry)?,
                    NetworkUpgrade::Nu5
                    | NetworkUpgrade::Nu6
                    | NetworkUpgrade::Nu6_1
                    | NetworkUpgrade::Nu6_2 => super::nu5_primitives::historical_history_entry_hex(entry, true)?,
                    NetworkUpgrade::Nu6_3 | NetworkUpgrade::Nu7 => history_v3_entry_hex(entry)?,
                    _ => return Err(format!("history tree exists at unsupported upgrade {upgrade:?}")),
                };
                Ok(json!({
                    "index": index,
                    "entry": entry,
                }))
            })
            .collect()
    }
}

fn emit_values<F, I>(component: &str, values: I, emit: &mut F) -> Result<(), String>
where
    F: FnMut(&str, u64, &[Value]) -> Result<(), String>,
    I: IntoIterator<Item = Value>,
{
    let mut ordinal = 0_u64;
    let mut page = Vec::with_capacity(SNAPSHOT_PAGE_ENTRIES);
    for value in values {
        page.push(value);
        if page.len() == SNAPSHOT_PAGE_ENTRIES {
            emit(component, ordinal, &page)?;
            page.clear();
            ordinal = ordinal
                .checked_add(1)
                .ok_or_else(|| "snapshot page ordinal overflow".to_owned())?;
        }
    }
    if !page.is_empty() {
        emit(component, ordinal, &page)?;
    }
    Ok(())
}

async fn emit_utxos<F>(
    read_state: &ReadStateService,
    tracked: &BTreeMap<(String, u32), TrackedUtxo>,
    emit: &mut F,
) -> Result<(), String>
where
    F: FnMut(&str, u64, &[Value]) -> Result<(), String>,
{
    let mut ordinal = 0_u64;
    let mut page = Vec::with_capacity(SNAPSHOT_PAGE_ENTRIES);
    for ((hash, index), tracked) in tracked {
        let outpoint = OutPoint {
            hash: zebra_chain::transaction::Hash::from(tracked.serialized_hash),
            index: *index,
        };
        let ReadResponse::UnspentBestChainUtxo(Some(utxo)) = state_request(
            read_state,
            ReadRequest::UnspentBestChainUtxo(outpoint),
        )
        .await?
        else {
            return Err("Zebra omitted a UTXO derived from a committed canonical block".into());
        };
        page.push(json!({
            "hash": hash,
            "index": index,
            "value": u64::from(utxo.output.value),
            "scriptPubKey": hex::encode(utxo.output.lock_script.as_raw_bytes()),
            "originHeight": utxo.height.0,
            "coinbase": utxo.from_coinbase,
            "originVersion": tracked.origin_version,
        }));
        if page.len() == SNAPSHOT_PAGE_ENTRIES {
            emit("utxos", ordinal, &page)?;
            page.clear();
            ordinal = ordinal
                .checked_add(1)
                .ok_or_else(|| "snapshot page ordinal overflow".to_owned())?;
        }
    }
    if !page.is_empty() {
        emit("utxos", ordinal, &page)?;
    }
    Ok(())
}

pub(super) async fn state_request(
    read_state: &ReadStateService,
    request: ReadRequest,
) -> Result<ReadResponse, String> {
    timeout(STATE_REQUEST_TIMEOUT, read_state.clone().oneshot(request))
        .await
        .map_err(|_| "Zebra read-state request timed out".to_owned())?
        .map_err(|error| format!("Zebra read-state request failed: {error}"))
}

fn orchard_root_display(root: zebra_chain::orchard::tree::Root) -> String {
    hex::encode(reverse_bytes(<[u8; 32]>::from(root)))
}


fn entry_hex(entry: &Entry) -> Result<String, String> {
    history_entry_hex(entry, HISTORY_V1_ENTRY_BYTES, "original V1")
}

fn history_v3_entry_hex(entry: &Entry) -> Result<String, String> {
    history_entry_hex(entry, HISTORY_V3_ENTRY_BYTES, "NU6.3 V3")
}

fn history_entry_hex(entry: &Entry, width: usize, version: &str) -> Result<String, String> {
    let bytes = history_entry_bytes(entry)?;
    // `Entry` is stored at Zebra's maximum width. Older entries must have a
    // zero tail, while V3 occupies the full 326-byte pinned cache width.
    let (historical, inactive) = bytes
        .split_at_checked(width)
        .ok_or_else(|| format!("history peak is shorter than the {version} entry width"))?;
    if inactive.iter().any(|byte| *byte != 0) {
        return Err(format!("history peak contains nonzero data beyond its {version} entry width"));
    }
    Ok(hex::encode(historical))
}

fn history_entry_bytes(entry: &Entry) -> Result<Vec<u8>, String> {
    let value = serde_json::to_value(entry).map_err(|error| format!("serializing history peak: {error}"))?;
    value
        .get("inner")
        .and_then(Value::as_array)
        .ok_or_else(|| "history peak did not expose its canonical entry bytes".to_owned())?
        .iter()
        .map(|value| value.as_u64().and_then(|value| u8::try_from(value).ok()))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| "history peak contains a non-byte entry value".to_owned())
}

#[cfg(test)]
mod history_entry_tests {
    use super::{entry_hex, history_entry_bytes, history_v3_entry_hex, Entry, HISTORY_V3_ENTRY_BYTES};

    #[test]
    fn history_entry_matches_original_v1_width() {
        // Original accepted200,9 Heartwood h9 peak, including child positions.
        let historical = hex::decode(concat!(
            "000000000001000000a1f6dc94683f9f9035fb9cf4ef4dbfb8d205e4e200d7175cb83201ab4b829b97",
            "70221358bb2213580f0f0f200f0f0f20b6074504622b9ddc1e3dff28768f721b8d1bab7eac7f6c62860e03d8a692f15d",
            "5a2c9ae3259dc3b62a6f22a161f3b737e0ff12cd034a332030b74524b37c166b2200000000000000000000000000000000000000000000000000000000000000080902000000000000000000000000000000000000000000000000"
        )).expect("retained original history entry");
        assert_eq!(historical.len(), 180);
        let native = Entry::from_raw_bytes_padded(&historical);
        assert_eq!(entry_hex(&native).expect("V1 history projection"), hex::encode(historical));
    }

    #[test]
    fn history_entry_does_not_discard_nonzero_new_epoch_data() {
        let mut raw = vec![0; 181];
        raw[180] = 1;
        let native = Entry::from_raw_bytes_padded(&raw);
        assert!(entry_hex(&native).is_err());
    }

    #[test]
    fn history_entry_matches_v3_padded_cache_width() {
        let historical = vec![0xa5; HISTORY_V3_ENTRY_BYTES];
        let native = Entry::from_raw_bytes_padded(&historical);
        assert_eq!(history_entry_bytes(&native).expect("native V3 entry bytes").len(), HISTORY_V3_ENTRY_BYTES);
        assert_eq!(history_v3_entry_hex(&native).expect("V3 history projection"), hex::encode(historical));
    }
}

fn sprout_frontier_to_cdata(tree: &sprout::tree::NoteCommitmentTree) -> Result<Vec<u8>, String> {
    let value = serde_json::to_value(tree)
        .map_err(|error| format!("serializing Sprout frontier: {error}"))?;
    let frontier = value
        .get("inner")
        .and_then(|value| value.get("frontier"))
        .ok_or_else(|| "Sprout tree omitted its canonical frontier field".to_owned())?;
    let mut encoded = Vec::with_capacity(1 + 1 + 1 + 28 * 33);
    if frontier.is_null() {
        encoded.extend_from_slice(&[0, 0, 0]);
        return Ok(encoded);
    }
    let position = frontier
        .get("position")
        .and_then(Value::as_u64)
        .ok_or_else(|| "Sprout frontier has no canonical position".to_owned())?;
    let leaf = frontier
        .get("leaf")
        .and_then(Value::as_object)
        .ok_or_else(|| "Sprout frontier has no canonical leaf".to_owned())?;
    let (left, right) = if let Some(node) = leaf.get("Left") {
        (node_bytes(node)?, None)
    } else if let Some(nodes) = leaf.get("Right").and_then(Value::as_array) {
        if nodes.len() != 2 {
            return Err("Sprout right frontier leaf has the wrong arity".into());
        }
        (node_bytes(&nodes[0])?, Some(node_bytes(&nodes[1])?))
    } else {
        return Err("Sprout frontier leaf has an unknown canonical form".into());
    };
    write_option_node(&mut encoded, Some(left));
    write_option_node(&mut encoded, right);

    let ommers = frontier
        .get("ommers")
        .and_then(Value::as_array)
        .ok_or_else(|| "Sprout frontier has no canonical ommer list".to_owned())?;
    let parent_count = if position < 2 {
        0
    } else {
        64 - position.leading_zeros() - 1
    };
    if parent_count >= 29 || ommers.len() > 28 {
        return Err("Sprout frontier exceeds its depth-29 CDataStream domain".into());
    }
    encoded.push(u8::try_from(parent_count).map_err(|_| "Sprout parent count overflow".to_owned())?);
    let mut ommers = ommers.iter();
    for index in 0..parent_count {
        if ((position >> (index + 1)) & 1) == 1 {
            write_option_node(&mut encoded, Some(node_bytes(ommers.next().ok_or_else(|| {
                "Sprout frontier ommer count does not match its position"
            })?)?));
        } else {
            write_option_node(&mut encoded, None);
        }
    }
    if ommers.next().is_some() {
        return Err("Sprout frontier has extra canonical ommers".into());
    }
    Ok(encoded)
}

fn node_bytes(value: &Value) -> Result<[u8; 32], String> {
    let values = value.as_array().ok_or_else(|| "Sprout node is not a byte array".to_owned())?;
    if values.len() != 32 {
        return Err("Sprout node is not 32 bytes".into());
    }
    let mut bytes = [0; 32];
    for (slot, value) in bytes.iter_mut().zip(values) {
        *slot = value.as_u64().and_then(|value| u8::try_from(value).ok())
            .ok_or_else(|| "Sprout node contains a non-byte value".to_owned())?;
    }
    Ok(bytes)
}

fn write_option_node(encoded: &mut Vec<u8>, node: Option<[u8; 32]>) {
    match node {
        Some(node) => {
            encoded.push(1);
            encoded.extend_from_slice(&node);
        }
        None => encoded.push(0),
    }
}

fn reverse_bytes(mut bytes: [u8; 32]) -> [u8; 32] {
    bytes.reverse();
    bytes
}

fn display_hex(bytes: [u8; 32]) -> String {
    hex::encode(bytes)
}

