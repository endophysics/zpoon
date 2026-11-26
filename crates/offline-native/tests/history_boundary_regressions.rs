use std::collections::BTreeMap;

use bincode::Options;
use offline_native::{
    factory::{CandidateFixtureContext, FixtureExpectation, FixtureFactory, FixtureScope},
    CanonicalOfflineInput,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use validation_core::offline::types::{
    OfflineCoordinate, OfflinePool, OfflinePrimitiveBinding, OfflinePrimitiveErrorCode, OfflinePrimitiveInput,
    OfflinePrimitiveKind, OfflinePrimitiveOutput, OfflinePrimitiveRequest, OfflinePrimitiveStage, OfflineSeedDto,
};
use zebra_chain::{block::Height, parameters::NetworkKind, primitives::zcash_history::Entry};

#[derive(Deserialize, Serialize)]
struct HistoryCacheWire {
    network_kind: NetworkKind,
    size: u32,
    peaks: BTreeMap<u32, Entry>,
    current_height: Height,
}

fn candidate_and_seed(name: &'static str, height: u32) -> (Vec<u8>, OfflineSeedDto) {
    let runtime = tokio::runtime::Runtime::new().expect("creating fixture runtime");
    let fixture = runtime
        .block_on(FixtureFactory::build_transparent_with_context(
            name,
            FixtureScope::BoundaryMatrix,
            CandidateFixtureContext::source_time(height, 0x41),
            FixtureExpectation::Accept,
            FixtureExpectation::Accept,
        ))
        .expect("building genuine Equihash fixture");
    let seed = runtime
        .block_on(fixture.export_seed())
        .expect("exporting genuine source seed");
    (fixture.raw_block, seed)
}

fn rebind_seed(seed: &mut OfflineSeedDto) {
    let snapshot = serde_json::to_vec(&seed.state).expect("serializing canonical state");
    let snapshot_digest: [u8; 32] = Sha256::digest(&snapshot).into();
    let mut hasher = Sha256::new();
    hasher.update(b"zpoon-offline-nu7-seed-id-v2");
    hasher.update(
        u32::try_from(seed.profile.profile_id.len())
            .expect("profile identifier length fits u32")
            .to_le_bytes(),
    );
    hasher.update(seed.profile.profile_id.as_bytes());
    hasher.update(seed.profile.profile_digest);
    hasher.update(snapshot_digest);
    seed.raw_snapshot = snapshot;
    seed.provenance.raw_snapshot_sha256 = snapshot_digest;
    seed.seed_id = hasher.finalize().into();
}

const HISTORY_ENTRY_WIRE_SIZE: usize = 326;
const HISTORY_ENTRY_V3_FIXED_METADATA_SIZE: usize = 144;
const HISTORY_ENTRY_START_HEIGHT_OFFSET: usize = 1 + HISTORY_ENTRY_V3_FIXED_METADATA_SIZE;
const HISTORY_APPEND_CAPACITY_PARENT_HEIGHT: u32 = 2_147_483_747;

fn decode_history_cache(seed: &OfflineSeedDto) -> HistoryCacheWire {
    bincode::DefaultOptions::new()
        .deserialize(&seed.state.history.cache)
        .expect("decoding genuine history cache")
}

fn store_history_cache(seed: &mut OfflineSeedDto, cache: &HistoryCacheWire) {
    seed.state.history.cache = bincode::DefaultOptions::new()
        .serialize(cache)
        .expect("encoding rebound history cache");
    seed.state.history.size = cache.size;
    seed.state.history.current_height = Some(u32::from(cache.current_height));
}

fn history_entry_bytes(entry: &Entry) -> Vec<u8> {
    let bytes = bincode::DefaultOptions::new()
        .serialize(entry)
        .expect("serializing pinned history entry");
    assert_eq!(
        bytes.len(),
        HISTORY_ENTRY_WIRE_SIZE,
        "pinned V3 history entries have a fixed wire width"
    );
    bytes
}

fn history_entry_from_bytes(bytes: &[u8]) -> Entry {
    bincode::DefaultOptions::new()
        .deserialize(bytes)
        .expect("reconstructing fixed-width history entry")
}

fn compact_size(value: u64) -> Vec<u8> {
    match value {
        0..=252 => vec![value as u8],
        253..=65_535 => {
            let mut bytes = vec![253];
            bytes.extend_from_slice(&(value as u16).to_le_bytes());
            bytes
        }
        65_536..=4_294_967_295 => {
            let mut bytes = vec![254];
            bytes.extend_from_slice(&(value as u32).to_le_bytes());
            bytes
        }
        _ => {
            let mut bytes = vec![255];
            bytes.extend_from_slice(&value.to_le_bytes());
            bytes
        }
    }
}

fn capacity_peak_entry(entry: &Entry) -> Entry {
    let entry_bytes = history_entry_bytes(entry);
    assert_eq!(
        &entry_bytes[HISTORY_ENTRY_START_HEIGHT_OFFSET..HISTORY_ENTRY_START_HEIGHT_OFFSET + 2],
        &[100, 100],
        "parent-100 reset peak has a one-block height range"
    );

    let peak_position = u32::MAX - 1;
    let peak_leaf_count = 1u64 << 31;
    let left = u32::try_from(u64::from(peak_position) - peak_leaf_count)
        .expect("capacity peak left child fits the MMR index domain");
    let right = peak_position - 1;
    let mut bytes = Vec::with_capacity(HISTORY_ENTRY_WIRE_SIZE);
    bytes.push(0);
    bytes.extend_from_slice(&left.to_le_bytes());
    bytes.extend_from_slice(&right.to_le_bytes());
    bytes.extend_from_slice(&entry_bytes[1..HISTORY_ENTRY_START_HEIGHT_OFFSET]);
    bytes.extend_from_slice(&compact_size(100));
    bytes.extend_from_slice(&compact_size(u64::from(
        HISTORY_APPEND_CAPACITY_PARENT_HEIGHT,
    )));
    bytes.extend_from_slice(&entry_bytes[HISTORY_ENTRY_START_HEIGHT_OFFSET + 2..]);
    bytes.truncate(HISTORY_ENTRY_WIRE_SIZE);
    history_entry_from_bytes(&bytes)
}

fn history_request(input: &OfflinePrimitiveInput) -> OfflinePrimitiveRequest {
    OfflinePrimitiveRequest {
        binding: OfflinePrimitiveBinding {
            profile: input.seed.profile.clone(),
            seed_id: input.seed.seed_id,
            parent: input.seed.state.parent.clone(),
            coordinate: OfflineCoordinate {
                block_hash: input.block.block_hash,
                height: input
                    .seed
                    .state
                    .parent
                    .height
                    .checked_add(1)
                    .expect("fixture candidate height"),
                transaction_index: None,
                input_index: None,
                pool: Some(OfflinePool::History),
            },
            raw_block_sha256: input.block.projection.raw_sha256,
            raw_transaction_sha256: None,
        },
        kind: OfflinePrimitiveKind::HistoryAppend,
    }
}

#[test]
fn empty_rebound_history_cache_is_a_typed_input_boundary_error() {
    let (raw_block, mut seed) = candidate_and_seed("history-empty-peaks", 101);
    assert_eq!(seed.state.parent.height, 100);
    seed.state.history.cache = vec![1, 1, 0, 100];
    seed.state.history.size = 1;
    seed.state.history.current_height = Some(100);
    rebind_seed(&mut seed);

    let error = match CanonicalOfflineInput::from_raw(raw_block, seed) {
        Ok(_) => panic!("empty MMR peaks must not form a canonical native input"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HeaderHash);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::History);
}

#[test]
fn nonempty_rebound_history_layout_is_a_typed_input_boundary_error() {
    let (raw_block, mut seed) = candidate_and_seed("history-inconsistent-layout", 101);
    let mut cache = decode_history_cache(&seed);
    let entry = cache.peaks.remove(&0).expect("parent-100 reset peak");
    cache.peaks.insert(1, entry);
    store_history_cache(&mut seed, &cache);
    rebind_seed(&mut seed);
    let error = match CanonicalOfflineInput::from_raw(raw_block, seed) {
        Ok(_) => panic!("inconsistent MMR layout must not form a canonical native input"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HeaderHash);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::History);
}

#[test]
fn malformed_rebound_history_entry_is_a_typed_input_boundary_error() {
    let (raw_block, mut seed) = candidate_and_seed("history-malformed-entry", 101);
    // Variable-integer bincode: network, size, map length, peak key, then entry bytes.
    seed.state.history.cache[4] ^= 0xff;
    rebind_seed(&mut seed);
    let error = match CanonicalOfflineInput::from_raw(raw_block, seed) {
        Ok(_) => panic!("malformed history entry must not form a canonical native input"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HeaderHash);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::History);
}

#[test]
fn layout_valid_parent_inconsistent_history_cache_is_a_typed_input_boundary_error() {
    let (raw_block, mut seed) = candidate_and_seed("history-parent-inconsistent-layout", 101);
    let mut cache = decode_history_cache(&seed);
    let entry = cache
        .peaks
        .remove(&0)
        .expect("height-100 reset cache has its one peak at MMR position zero");
    cache.size = 3;
    cache.peaks.insert(2, entry);
    store_history_cache(&mut seed, &cache);
    rebind_seed(&mut seed);

    let error = match CanonicalOfflineInput::from_raw(raw_block, seed) {
        Ok(_) => panic!("parent-100 cache cannot claim a two-leaf MMR"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HeaderHash);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::History);
}

#[test]
fn maximum_size_rebound_history_cache_is_a_typed_input_boundary_error() {
    let (raw_block, mut seed) = candidate_and_seed("history-maximum-size-rebound", 101);
    let mut cache = decode_history_cache(&seed);
    let entry = cache
        .peaks
        .remove(&0)
        .expect("height-100 reset cache has its one peak at MMR position zero");
    cache.size = u32::MAX;
    cache.peaks.insert(u32::MAX - 1, entry);
    store_history_cache(&mut seed, &cache);
    rebind_seed(&mut seed);

    let error = match CanonicalOfflineInput::from_raw(raw_block, seed) {
        Ok(_) => panic!("parent-100 cache cannot claim the maximum MMR size"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HeaderHash);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::History);
}

#[test]
fn malformed_rebound_history_entry_metadata_is_a_typed_input_boundary_error() {
    let (raw_block, mut seed) = candidate_and_seed("history-malformed-entry-metadata", 101);
    let mut cache = decode_history_cache(&seed);
    let entry = cache
        .peaks
        .remove(&0)
        .expect("height-100 reset cache has its one peak at MMR position zero");
    let mut entry_bytes = history_entry_bytes(&entry);
    assert_eq!(
        &entry_bytes[HISTORY_ENTRY_START_HEIGHT_OFFSET..HISTORY_ENTRY_START_HEIGHT_OFFSET + 2],
        &[100, 100],
        "parent-100 reset peak has a one-block height range"
    );
    entry_bytes[HISTORY_ENTRY_START_HEIGHT_OFFSET] = 99;
    cache
        .peaks
        .insert(0, history_entry_from_bytes(&entry_bytes));
    store_history_cache(&mut seed, &cache);
    rebind_seed(&mut seed);

    let error = match CanonicalOfflineInput::from_raw(raw_block, seed) {
        Ok(_) => panic!("peak metadata must match its MMR range before SDK construction"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HeaderHash);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::History);
}

#[test]
fn append_capacity_history_cache_is_a_typed_input_boundary_error() {
    let (raw_block, mut seed) = candidate_and_seed("history-append-capacity", 101);
    let mut cache = decode_history_cache(&seed);
    let entry = cache
        .peaks
        .remove(&0)
        .expect("height-100 reset cache has its one peak at MMR position zero");
    cache.size = u32::MAX;
    cache.current_height = Height(HISTORY_APPEND_CAPACITY_PARENT_HEIGHT);
    cache
        .peaks
        .insert(u32::MAX - 1, capacity_peak_entry(&entry));
    seed.state.parent.height = HISTORY_APPEND_CAPACITY_PARENT_HEIGHT;
    store_history_cache(&mut seed, &cache);
    rebind_seed(&mut seed);

    let error = match CanonicalOfflineInput::from_raw(raw_block, seed) {
        Ok(_) => panic!("MMR cache with no representable next append must not form native input"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HeaderHash);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::History);
}

#[test]
fn rebound_history_root_is_a_typed_input_boundary_error() {
    let (raw_block, mut seed) = candidate_and_seed("history-rebound-root", 101);
    seed.state.history.root = Some([0x5a; 32]);
    rebind_seed(&mut seed);

    let error = match CanonicalOfflineInput::from_raw(raw_block, seed) {
        Ok(_) => panic!("a rebound history root must not form a canonical native input"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HeaderHash);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::History);
}

#[test]
fn invalid_compact_work_on_direct_history_execution_is_backend_typed() {
    let (mut raw_block, seed) = candidate_and_seed("history-invalid-compact", 101);
    raw_block[104..108].fill(0);
    let canonical = CanonicalOfflineInput::from_raw(raw_block, seed).expect("canonical raw mutation");
    let prepared = canonical
        .bind_transparent_contexts(Vec::new())
        .expect("coinbase fixture needs no transparent context");
    let error = match prepared.execute(&history_request(prepared.input())) {
        Ok(_) => panic!("zero compact target must not reach the SDK history push"),
        Err(error) => error,
    };
    assert_eq!(error.stage, OfflinePrimitiveStage::HistoryAppend);
    assert_eq!(error.code, OfflinePrimitiveErrorCode::Backend);
}

#[test]
fn ordinary_parent_100_nu7_history_is_admitted() {
    let (raw_block, seed) = candidate_and_seed("history-ordinary-parent-100", 101);
    assert_eq!(seed.state.parent.height, 100);
    let canonical = CanonicalOfflineInput::from_raw(raw_block, seed).expect("NU7 parent-100 seed");
    let prepared = canonical
        .bind_transparent_contexts(Vec::new())
        .expect("coinbase fixture needs no transparent context");
    let result = prepared
        .execute(&history_request(prepared.input()))
        .expect("ordinary NU7 history append");
    let OfflinePrimitiveOutput::History {
        size,
        current_height,
        ..
    } = result.output
    else {
        panic!("history request must return a history receipt");
    };
    assert_eq!(size, 3);
    assert_eq!(current_height, 101);
}

#[test]
fn activation_parent_99_nu63_history_is_admitted_and_resets_at_nu7() {
    let (raw_block, seed) = candidate_and_seed("history-activation-parent-99", 100);
    assert_eq!(seed.state.parent.height, 99);
    let canonical = CanonicalOfflineInput::from_raw(raw_block, seed).expect("NU6.3 activation seed");
    let prepared = canonical
        .bind_transparent_contexts(Vec::new())
        .expect("coinbase fixture needs no transparent context");
    let result = prepared
        .execute(&history_request(prepared.input()))
        .expect("NU7 activation history append");
    let OfflinePrimitiveOutput::History {
        size,
        current_height,
        ..
    } = result.output
    else {
        panic!("history request must return a history receipt");
    };
    assert_eq!(size, 1);
    assert_eq!(current_height, 100);
}
