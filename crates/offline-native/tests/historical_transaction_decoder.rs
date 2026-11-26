//! ZIP-256 parser regressions through Zebra's production transaction decoder.
//!
//! These are transaction-decoder characterizations only: they do not claim a
//! malformed transaction is a valid block candidate. The production entry point
//! is `vendor/zebra/zebra-chain/src/transaction.rs:873-1022`, especially
//! `deserialize_and_check`; the historical project's block-level exact
//! round-trip is separately exercised in `historical_nu5_circuit.rs`.
//!
//! Reproduce with:
//! `cargo test --manifest-path crates/offline-native/Cargo.toml --test
//! historical_transaction_decoder`.

use zebra_chain::{
    block::Block,
    serialization::{SerializationError, ZcashDeserialize, ZcashSerialize},
    transaction::{Transaction, TxVersion},
};

fn compact_size_width(marker: u8) -> usize {
    match marker {
        0..=252 => 1,
        253 => 3,
        254 => 5,
        255 => 9,
    }
}

fn pinned_raw_transaction(raw_block: &[u8], block: &Block, tx_index: usize) -> Vec<u8> {
    let header = block
        .header
        .zcash_serialize_to_vec()
        .expect("pinned header serializes");
    assert_eq!(&raw_block[..header.len()], header, "pinned header bytes");
    let count_width = compact_size_width(raw_block[header.len()]);
    let mut start = header.len() + count_width;

    for (index, transaction) in block.transactions.iter().enumerate() {
        let bytes = transaction
            .zcash_serialize_to_vec()
            .expect("pinned transaction serializes");
        let end = start
            .checked_add(bytes.len())
            .expect("pinned transaction offset fits");
        assert_eq!(
            raw_block.get(start..end),
            Some(bytes.as_slice()),
            "pinned block preserves transaction bytes"
        );
        if index == tx_index {
            return bytes;
        }
        start = end;
    }
    panic!("selected pinned transaction exists")
}

fn only_subsequence_offset(haystack: &[u8], needle: &[u8], name: &str) -> usize {
    assert!(!needle.is_empty(), "{name} must be nonempty");
    let offsets = haystack
        .windows(needle.len())
        .enumerate()
        .filter_map(|(offset, bytes)| (bytes == needle).then_some(offset))
        .collect::<Vec<_>>();
    assert_eq!(offsets.len(), 1, "{name} must occur exactly once");
    offsets[0]
}

fn pinned_orchard_transaction() -> Vec<u8> {
    zebra_test::vectors::MAINNET_BLOCKS
        .range(1_687_104..2_726_400)
        .find_map(|(_, raw_block)| {
            let block = Block::zcash_deserialize(*raw_block).expect("pinned mainnet block");
            block
                .transactions
                .iter()
                .position(|transaction| transaction.orchard_bundle().is_some())
                .map(|tx_index| pinned_raw_transaction(raw_block, &block, tx_index))
        })
        .expect("pinned mainnet NU5 transaction with an Orchard action")
}

fn first_orchard_action_offsets(raw_transaction: &[u8]) -> (usize, usize) {
    let transaction = Transaction::zcash_deserialize(raw_transaction)
        .expect("pinned Orchard transaction reaches the production decoder");
    assert_eq!(
        transaction
            .zcash_serialize_to_vec()
            .expect("pinned Orchard transaction serializes"),
        raw_transaction,
        "pinned transaction bytes round-trip exactly"
    );
    let action = &transaction
        .orchard_bundle()
        .expect("selected transaction has an Orchard bundle")
        .actions()
        .head;
    let rk: [u8; 32] = action.rk().into();
    let ephemeral_key = action.encrypted_note().epk_bytes;
    let rk_offset = only_subsequence_offset(raw_transaction, &rk, "first Orchard action rk");
    let ephemeral_key_offset = rk_offset + 64;
    assert_eq!(
        raw_transaction.get(ephemeral_key_offset..ephemeral_key_offset + 32),
        Some(ephemeral_key.as_slice()),
        "the action layout binds the located rk to its ephemeral key"
    );
    (rk_offset, ephemeral_key_offset)
}

#[test]
fn zip256_orchard_identity_rk_reaches_production_parse_guard() {
    let mut raw = pinned_orchard_transaction();
    let (offset, _) = first_orchard_action_offsets(&raw);
    raw[offset..offset + 32].fill(0);
    match Transaction::zcash_deserialize(raw.as_slice()) {
        Err(SerializationError::Io(error)) => assert_eq!(
            error.to_string(),
            "an Orchard action with identity `rk` is not valid",
        ),
        Err(error) => panic!("identity Orchard rk reached the wrong decoder error: {error}"),
        Ok(_) => panic!("identity Orchard rk was accepted by the production decoder"),
    }
}

#[test]
fn zip256_orchard_ephemeral_keys_reach_production_parse_guard() {
    let original = pinned_orchard_transaction();
    let (_, offset) = first_orchard_action_offsets(&original);
    for (byte, case) in [(0xff, "malformed point"), (0, "identity")] {
        let mut raw = original.clone();
        raw[offset..offset + 32].fill(byte);
        match Transaction::zcash_deserialize(raw.as_slice()) {
            Err(SerializationError::Io(error)) => assert_eq!(
                error.to_string(),
                "an Orchard action's `epk` is not a valid non-identity Pallas point",
                "{case}",
            ),
            Err(error) => panic!("{case} Orchard epk reached the wrong decoder error: {error}"),
            Ok(_) => panic!("{case} Orchard epk was accepted by the production decoder"),
        }
    }
}

fn pinned_v4_joinsplit_without_sapling() -> Vec<u8> {
    let raw_block = &zebra_test::vectors::BLOCK_MAINNET_419201_BYTES;
    let block = Block::zcash_deserialize(&raw_block[..]).expect("pinned V4 mainnet block");
    let tx_index = block
        .transactions
        .iter()
        .position(|transaction| {
            transaction.tx_version() == TxVersion::V4
                && transaction.sprout_joinsplit_descriptions().next().is_some()
                && transaction.sapling_bundle().is_none()
        })
        .expect("block 419,201 has a JoinSplit-bearing V4 transaction with no Sapling bundle");
    pinned_raw_transaction(&raw_block[..], &block, tx_index)
}

#[test]
fn zip256_v4_empty_sapling_nonzero_balance_reaches_production_parse_guard() {
    let mut raw_transaction = pinned_v4_joinsplit_without_sapling();
    let transaction = Transaction::zcash_deserialize(raw_transaction.as_slice())
        .expect("pinned V4 transaction reaches the production decoder");
    assert_eq!(transaction.tx_version(), TxVersion::V4);
    assert!(transaction.sapling_bundle().is_none(), "the selected V4 Sapling bundle is empty");

    // The consumed raw V4 layout is `valueBalanceSapling | 0x00 | 0x00 |
    // JoinSplits ... | joinSplitPubKey | joinSplitSig`; this is the real
    // multiple-JoinSplit context covered by `deserialize_and_check`, rather
    // than a hand-built transparent-only transaction.
    const V4_JOINSPLIT_SIZE: usize = (2 * 8) + (9 * 32) + 192 + (2 * 601);
    let joinsplit_count = transaction.sprout_joinsplit_descriptions().count();
    let sprout_size = 1 + joinsplit_count * V4_JOINSPLIT_SIZE + 32 + 64;
    let sapling_counts = raw_transaction.len() - sprout_size - 2;
    assert_eq!(
        &raw_transaction[sapling_counts..sapling_counts + 2],
        &[0, 0],
        "the V4 Sapling spend/output counts are encoded as empty"
    );
    let value_balance = sapling_counts - 8;
    assert_eq!(
        &raw_transaction[value_balance..sapling_counts],
        &[0; 8],
        "the pinned empty Sapling balance starts at zero"
    );
    raw_transaction[value_balance] = 1;

    match Transaction::zcash_deserialize(raw_transaction.as_slice()) {
        Err(SerializationError::BadTransactionBalance) => {}
        Err(error) => panic!("V4 empty Sapling balance reached the wrong decoder error: {error}"),
        Ok(transaction) => {
            let reserialized = transaction
                .zcash_serialize_to_vec()
                .expect("accepted V4 transaction serializes");
            let classification = if reserialized == raw_transaction {
                "unexpected byte-preserving acceptance"
            } else {
                "canonical-byte mismatch after decoder normalization"
            };
            panic!("V4 empty Sapling nonzero balance bypassed its intended parse guard: {classification}");
        }
    }
}
