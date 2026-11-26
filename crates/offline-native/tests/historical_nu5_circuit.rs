//! Historical Orchard proof-key and proof-size characterizations.
//!
//! The padding case is deliberately limited to a byte-for-byte copy of a mined
//! proof plus one trailing byte. It is component evidence for the pre-NU6.2
//! parser/verifier path, not a newly constructed proof or a block-admission test.
//!
//! Source anchors:
//! - `src/historical/nu5_primitives.rs:89-112` parses and exact-round-trips a
//!   projected block, while `:481-520` dispatches kind 11.
//! - `vendor/zebra/zebra-chain/src/transaction.rs:598-609` observes Orchard
//!   proof canonicality independently of lenient parsing.
//!
//! Reproduce with:
//! `cargo test --manifest-path crates/offline-native/Cargo.toml --test
//! historical_nu5_circuit padded_historical_orchard_proof_is_a_pre_nu6_2_component_characterization`.

use std::{
    convert::Infallible,
    io::{BufRead, BufReader, Write},
    path::PathBuf,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::Arc,
};

use rand::{rngs::StdRng, SeedableRng};
use serde_json::{json, Value};
use zcash_primitives::transaction::{
    builder::{BuildConfig, Builder},
    fees::fixed::FeeRule,
};
use zcash_protocol::{consensus::BlockHeight, memo::MemoBytes, value::Zatoshis};
use zcash_transparent::builder::TransparentSigningSet;
use zebra_chain::{
    block::Block,
    parameters::{Network, NetworkUpgrade},
    serialization::{ZcashDeserialize, ZcashSerialize},
    transaction::{HashType, Transaction},
};
use zebra_consensus::halo2::{
    Item, VERIFYING_KEY_NU6_2, VERIFYING_KEY_NU6_3_ONWARD, VERIFYING_KEY_PRE_NU6_2,
};

const NU6_2_MAINNET_HEIGHT: u32 = 3_364_600;

#[test]
fn original_mainnet_nu5_proof_rejects_the_later_circuit() {
    // No parent snapshot: use only transactions whose ZIP-244 digest needs
    // no transparent previous outputs. This is not a full-block test.
    let (height, transaction) = zebra_test::vectors::MAINNET_BLOCKS
        .range(1_687_104..2_726_400)
        .find_map(|(height, raw)| {
            let block = Block::zcash_deserialize(*raw).expect("pinned mainnet block");
            assert_eq!(block.coinbase_height().map(|h| h.0), Some(*height));
            block.transactions.into_iter().find(|transaction| {
                transaction.inputs().is_empty() && transaction.orchard_bundle().is_some()
            }).map(|transaction| (*height, transaction))
        })
        .expect("pinned mainnet NU5 vector with Orchard and no transparent inputs");
    let sighash = transaction
        .sighash(NetworkUpgrade::Nu5, HashType::ALL, Arc::new(Vec::new()), None)
        .expect("original transaction's authorization digest");
    let proof = Item::new(transaction.orchard_bundle().unwrap().clone(), sighash);
    assert!(proof.clone().verify_single(&VERIFYING_KEY_PRE_NU6_2), "height {height}");
    assert!(!proof.clone().verify_single(&VERIFYING_KEY_NU6_2), "height {height}");
    assert!(!proof.verify_single(&VERIFYING_KEY_NU6_3_ONWARD), "height {height}");
}

/// Constructs a genuine one-action NU6.2 proof with the pinned Orchard builder.
/// This is a proof-key characterization, not a consensus-valid block fixture.
fn genuine_fixed_nu6_2_transaction() -> Transaction {
    let network = Network::Mainnet;
    let height = BlockHeight::from_u32(NU6_2_MAINNET_HEIGHT);
    let spending_key = Option::<orchard::keys::SpendingKey>::from(
        orchard::keys::SpendingKey::from_bytes([0x62; 32]),
    )
    .expect("deterministic Orchard spending key");
    let recipient = orchard::keys::FullViewingKey::from(&spending_key)
        .address_at(0u32, orchard::keys::Scope::External);
    let mut builder = Builder::new(&network, height, BuildConfig::Coinbase { miner_data: None });
    builder
        .add_orchard_output::<Infallible>(
            None,
            recipient,
            Zatoshis::from_u64(1_000).expect("fixed test value"),
            MemoBytes::empty(),
        )
        .expect("adding Orchard output");
    let _ = zcash_primitives::transaction::builder::cached_orchard_proving_key(
        orchard::circuit::OrchardCircuitVersion::FixedPostNu6_2,
    );
    let built = builder
        .build(
            &TransparentSigningSet::new(),
            &[],
            &[],
            StdRng::from_seed([0x62; 32]),
            zebra_consensus::sapling_prover(),
            zebra_consensus::sapling_prover(),
            &FeeRule::non_standard(Zatoshis::ZERO),
        )
        .expect("constructing genuine fixed-circuit proof");
    let mut raw = Vec::new();
    built.transaction()
        .write(&mut raw)
        .expect("serializing genuine fixed-circuit transaction");
    Transaction::zcash_deserialize(raw.as_slice())
        .expect("reparsing genuine fixed-circuit transaction")
}

#[test]
fn genuine_fixed_nu6_2_proof_rejects_the_historical_circuit() {
    let transaction = genuine_fixed_nu6_2_transaction();
    let bundle = transaction
        .orchard_bundle()
        .expect("fixed transaction includes its genuine Orchard bundle");
    assert_eq!(bundle.actions().len(), 1, "one action determines the real proof length");
    assert!(
        transaction.orchard_proof_size_is_canonical(),
        "genuine fixed proof has its canonical serialized length",
    );
    let sighash = transaction
        .sighash(
            NetworkUpgrade::Nu6_2,
            HashType::ALL,
            Arc::new(Vec::new()),
            None,
        )
        .expect("fixed transaction's NU6.2 authorization digest");
    let proof = Item::new(bundle.clone(), sighash);
    assert!(proof.clone().verify_single(&VERIFYING_KEY_NU6_2));
    assert!(!proof.clone().verify_single(&VERIFYING_KEY_PRE_NU6_2));
    assert!(!proof.verify_single(&VERIFYING_KEY_NU6_3_ONWARD));
}

/// Wraps a genuine NU6.2 transaction in an exactly serializable primitive
/// candidate. Header validity is intentionally not claimed: the primitive
/// provider validates an individually bound Orchard job, not a block proposal.
fn primitive_block_with_fixed_nu6_2_transaction() -> Vec<u8> {
    let (_, historical_raw, _) = pinned_historical_orchard_block();
    let header = Block::zcash_deserialize(historical_raw.as_slice())
        .expect("pinned historical block parses")
        .header;
    Block {
        header,
        transactions: vec![Arc::new(genuine_fixed_nu6_2_transaction())],
    }
    .zcash_serialize_to_vec()
    .expect("serializing primitive candidate")
}

#[test]
fn fixed_nu6_2_provider_selects_fixed_key_and_length_guard() {
    let original = primitive_block_with_fixed_nu6_2_transaction();
    let original_block = Block::zcash_deserialize(original.as_slice())
        .expect("genuine fixed primitive block parses");
    let original_proof_length = original_block.transactions[0]
        .orchard_bundle()
        .expect("fixed primitive transaction has an Orchard bundle")
        .authorization()
        .proof()
        .as_ref()
        .len();
    assert!(
        original_block.transactions[0].orchard_proof_size_is_canonical(),
        "genuine fixed proof starts at its canonical length",
    );

    let padded = append_trailing_orchard_proof_padding(&original, 0);
    let mut primitives = PrimitiveProcess::start();
    let hello = primitives.request(json!({"schemaVersion": 2, "command": "hello"}));
    let parsed = primitives.request(json!({
        "schemaVersion": 2,
        "command": "project",
        "rawBlock": hex::encode(&padded),
    }));
    assert_eq!(parsed["outcome"], "rejected", "pinned NU6.2 wire parser: {parsed}");
    assert_eq!(parsed["stage"], "parse");
    assert!(parsed["reason"].as_str().is_some_and(|reason| reason.contains(
        &format!("Orchard proof has non-canonical length {}; expected {original_proof_length} bytes",
                 original_proof_length + 1)
    )), "{parsed}");

    // The pinned v5 wire grammar selects proof-size enforcement from its
    // encoded branch. In this direct component only, change the wire tag to
    // the lenient NU6.1 revision to inspect the unchanged padded fixed proof.
    // This is not an otherwise-valid NU6.2 transaction; the direct native
    // job must reject its actual length before computing any signatures.
    let mut lenient = padded;
    let start = transaction_offsets(&original, &original_block)[0].0;
    let branch = &mut lenient[start + 8 .. start + 12];
    assert_eq!(branch, &u32::from(NetworkUpgrade::Nu6_2.branch_id().unwrap()).to_le_bytes());
    branch.copy_from_slice(&u32::from(NetworkUpgrade::Nu6_1.branch_id().unwrap()).to_le_bytes());
    for (raw_block, expected_proof_length, expected_code) in [
        (&original, original_proof_length, "ok"),
        (&lenient, original_proof_length + 1, "orchard_proof_length"),
    ] {
        let project = primitives.request(json!({
            "schemaVersion": 2,
            "command": "project",
            "rawBlock": hex::encode(raw_block),
        }));
        assert_eq!(project["outcome"], "ok", "exact serialized proof projection: {project}");
        assert_eq!(
            project["block"]["transactions"][0]["orchard"]["proofLength"].as_u64(),
            Some(expected_proof_length as u64),
            "projection reports the exact serialized proof field length",
        );
        let job = orchard_job(&hello, &project, NU6_2_MAINNET_HEIGHT, 0);
        let receipt = primitives.request(json!({
            "schemaVersion": 2,
            "command": "execute",
            "jobs": [job.clone()],
        }));
        assert_eq!(receipt["outcome"], "ok", "expected bound proof or length receipt: {receipt}");
        let result = &receipt["receipts"][0];
        assert_eq!(result["job"], job, "receipt retains the fully bound job");
        assert_eq!(result["code"], expected_code);
        assert_eq!(result["ok"], expected_code == "ok");
    }
    primitives.close();
}

/// Returns a historical V5 block and one no-transparent-input Orchard transaction in it.
fn pinned_historical_orchard_block() -> (u32, Vec<u8>, usize) {
    zebra_test::vectors::MAINNET_BLOCKS
        .range(1_687_104..2_726_400)
        .find_map(|(height, raw)| {
            let block = Block::zcash_deserialize(*raw).expect("pinned mainnet block");
            assert_eq!(block.coinbase_height().map(|h| h.0), Some(*height));
            block
                .transactions
                .iter()
                .position(|transaction| {
                    transaction.inputs().is_empty() && transaction.orchard_bundle().is_some()
                })
                .map(|tx_index| (*height, (*raw).to_vec(), tx_index))
        })
        .expect("pinned mainnet NU5 vector with Orchard and no transparent inputs")
}

fn compact_size_at(bytes: &[u8], offset: usize) -> (u64, usize) {
    let marker = *bytes.get(offset).expect("CompactSize marker");
    match marker {
        value @ 0..=252 => (u64::from(value), 1),
        253 => (
            u64::from(u16::from_le_bytes(
                bytes
                    .get(offset + 1..offset + 3)
                    .expect("CompactSize u16")
                    .try_into()
                    .expect("two bytes"),
            )),
            3,
        ),
        254 => (
            u64::from(u32::from_le_bytes(
                bytes
                    .get(offset + 1..offset + 5)
                    .expect("CompactSize u32")
                    .try_into()
                    .expect("four bytes"),
            )),
            5,
        ),
        255 => (
            u64::from_le_bytes(
                bytes
                    .get(offset + 1..offset + 9)
                    .expect("CompactSize u64")
                    .try_into()
                    .expect("eight bytes"),
            ),
            9,
        ),
    }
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

fn transaction_offsets(raw_block: &[u8], block: &Block) -> Vec<(usize, usize)> {
    let header = block
        .header
        .zcash_serialize_to_vec()
        .expect("pinned header serializes");
    assert_eq!(&raw_block[..header.len()], header, "pinned header bytes");
    let (count, count_len) = compact_size_at(raw_block, header.len());
    assert_eq!(
        usize::try_from(count).expect("transaction count fits"),
        block.transactions.len(),
        "pinned transaction count"
    );

    let mut start = header.len() + count_len;
    let mut offsets = Vec::with_capacity(block.transactions.len());
    for transaction in &block.transactions {
        let bytes = transaction
            .zcash_serialize_to_vec()
            .expect("pinned transaction serializes");
        let end = start
            .checked_add(bytes.len())
            .expect("pinned transaction offset fits");
        assert_eq!(
            raw_block.get(start..end),
            Some(bytes.as_slice()),
            "pinned block keeps exact transaction bytes"
        );
        offsets.push((start, end));
        start = end;
    }
    assert_eq!(start, raw_block.len(), "pinned block has no trailing bytes");
    offsets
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

/// Copies a genuine historical proof unchanged, then appends one byte inside its
/// declared proof vector. No proof, signature, or transaction is constructed.
fn append_trailing_orchard_proof_padding(raw_block: &[u8], tx_index: usize) -> Vec<u8> {
    let block = Block::zcash_deserialize(raw_block).expect("pinned historical block parses");
    let transaction = &block.transactions[tx_index];
    let bundle = transaction
        .orchard_bundle()
        .expect("selected transaction has an Orchard bundle");
    let proof = bundle.authorization().proof().as_ref();
    let transaction_bytes = transaction
        .zcash_serialize_to_vec()
        .expect("selected transaction serializes");
    let offsets = transaction_offsets(raw_block, &block);
    let (transaction_start, _) = offsets[tx_index];
    let proof_start = only_subsequence_offset(&transaction_bytes, proof, "mined Orchard proof");

    let mut prefix = None;
    for width in [1usize, 3, 5, 9] {
        let Some(start) = proof_start.checked_sub(width) else {
            continue;
        };
        let (length, observed_width) = compact_size_at(&transaction_bytes, start);
        if observed_width == width && length == proof.len() as u64 {
            prefix = Some((start, width));
            break;
        }
    }
    let (prefix_start, prefix_width) = prefix.expect("proof has an immediately preceding CompactSize");
    let padded_length = proof
        .len()
        .checked_add(1)
        .expect("pinned proof length can be padded");
    let padded_prefix = compact_size(padded_length as u64);
    assert_eq!(
        padded_prefix.len(),
        prefix_width,
        "one-byte padding does not change this pinned CompactSize width"
    );

    let mut padded = raw_block.to_vec();
    let prefix_start = transaction_start + prefix_start;
    padded[prefix_start..prefix_start + prefix_width].copy_from_slice(&padded_prefix);
    padded.insert(transaction_start + proof_start + proof.len(), 0);
    padded
}

struct PrimitiveProcess {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl PrimitiveProcess {
    fn start() -> Self {
        let profile = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join("profiles/zcash-historical-mainnet-v2.json");
        let mut child = Command::new(env!("CARGO_BIN_EXE_historical-canopy-reference"))
            .args(["--primitives", "--profile"])
            .arg(profile)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .expect("starting registered historical-canopy-reference binary");
        Self {
            stdin: child.stdin.take().expect("primitive stdin"),
            stdout: BufReader::new(child.stdout.take().expect("primitive stdout")),
            child,
        }
    }

    fn request(&mut self, request: Value) -> Value {
        serde_json::to_writer(&mut self.stdin, &request).expect("encoding primitive request");
        self.stdin.write_all(b"\n").expect("writing primitive request delimiter");
        self.stdin.flush().expect("flushing primitive request");
        let mut response = String::new();
        assert_ne!(
            self.stdout
                .read_line(&mut response)
                .expect("reading primitive response"),
            0,
            "primitive provider exited before replying"
        );
        serde_json::from_str(&response).expect("primitive JSON response")
    }

    fn close(mut self) {
        let response = self.request(json!({"schemaVersion": 2, "command": "close"}));
        assert_eq!(response["outcome"], "closed", "primitive provider closes cleanly");
        drop(self.stdin);
        assert!(
            self.child.wait().expect("waiting for primitive provider").success(),
            "primitive provider exits successfully"
        );
    }
}

fn orchard_job(hello: &Value, project: &Value, height: u32, tx_index: usize) -> Value {
    let block = project
        .get("block")
        .and_then(Value::as_object)
        .expect("accepted project includes a block projection");
    json!({
        "blockHash": block["hash"],
        "height": height,
        "history": null,
        "joinSplitIndex": 0,
        "kind": 11,
        "parentHash": block["parentHash"],
        "previousOutputs": [],
        "profileSha256": hello["profileSha256"],
        "rawSha256": block["rawSha256"],
        "saplingFrontier": "",
        "sproutAnchorTrees": [],
        "sproutFrontier": "",
        "txIndex": tx_index,
        "orchardFrontier": "",
        "ironwoodFrontier": "",
    })
}

fn assert_kind_11_receipt(response: &Value, job: &Value) {
    assert_eq!(response["outcome"], "ok", "kind-11 execution returned a receipt");
    let receipts = response["receipts"].as_array().expect("receipt array");
    assert_eq!(receipts.len(), 1, "one bound Orchard job");
    let receipt = &receipts[0];
    assert_eq!(receipt["job"], *job, "receipt binds the supplied job");
    assert_eq!(receipt["ok"], true, "historical proof verifies under the pre-NU6.2 key");
    assert_eq!(receipt["code"], "ok", "kind-11 verification succeeded");
    assert_eq!(receipt["proofs"], 1, "kind-11 emits its proof receipt");
}

#[test]
fn padded_historical_orchard_proof_is_a_pre_nu6_2_component_characterization() {
    let (height, original, tx_index) = pinned_historical_orchard_block();
    let original_block = Block::zcash_deserialize(original.as_slice()).expect("pinned block parses");
    assert_eq!(
        original_block
            .zcash_serialize_to_vec()
            .expect("pinned block serializes"),
        original,
        "pinned production parser preserves the untouched bytes"
    );
    let original_transaction = &original_block.transactions[tx_index];
    assert!(
        original_transaction.orchard_proof_size_is_canonical(),
        "the mined proof starts canonically sized"
    );
    let original_proof_len = original_transaction
        .orchard_bundle()
        .expect("selected transaction has an Orchard bundle")
        .authorization()
        .proof()
        .as_ref()
        .len();

    let padded = append_trailing_orchard_proof_padding(&original, tx_index);
    let padded_block = Block::zcash_deserialize(padded.as_slice())
        .expect("pinned production parser accepts the padded historical proof");
    assert_eq!(
        padded_block
            .zcash_serialize_to_vec()
            .expect("padded block serializes"),
        padded,
        "the padded bytes have an exact parser round trip"
    );
    let padded_transaction = &padded_block.transactions[tx_index];
    assert_eq!(
        padded_transaction
            .orchard_bundle()
            .expect("padded transaction retains its Orchard bundle")
            .authorization()
            .proof()
            .as_ref()
            .len(),
        original_proof_len + 1,
        "the only proof change is one trailing padding byte"
    );
    assert!(
        !padded_transaction.orchard_proof_size_is_canonical(),
        "the padded proof is observably noncanonical"
    );

    let mut primitives = PrimitiveProcess::start();
    let hello = primitives.request(json!({"schemaVersion": 2, "command": "hello"}));
    assert_eq!(hello["outcome"], "ok", "current Mainnet profile initializes");
    assert_eq!(hello["capabilities"]["nu6_2"], true, "NU6.2 primitives are advertised");
    assert_eq!(
        hello["capabilities"]["orchardCircuits"],
        json!(["InsecurePreNu6_2", "FixedPostNu6_2", "PostNu6_3"]),
        "the primitive provider advertises the exact historical Orchard circuits",
    );

    for (raw_block, expected_proof_length) in [
        (&original, original_proof_len),
        (&padded, original_proof_len + 1),
    ] {
        let project = primitives.request(json!({
            "schemaVersion": 2,
            "command": "project",
            "rawBlock": hex::encode(raw_block),
        }));
        assert_eq!(
            project["outcome"], "ok",
            "the actual pinned project parser accepts this exact byte encoding"
        );
        assert_eq!(
            project["block"]["transactions"][tx_index]["orchard"]["proofLength"].as_u64(),
            Some(expected_proof_length as u64),
            "projection preserves the parsed serialized proof-field length",
        );
        let job = orchard_job(&hello, &project, height, tx_index);
        let receipt = primitives.request(json!({
            "schemaVersion": 2,
            "command": "execute",
            "jobs": [job.clone()],
        }));
        assert_kind_11_receipt(&receipt, &job);
    }
    primitives.close();
}
