//! Genuine transparent seeded fixture construction.
//!
//! The fixtures begin from explicit seeded parent UTXOs. They are not a claim
//! of genesis-to-tip history validation. Every transaction raw byte string is
//! retained in the projected `Block`, and the signed cases use Zebra's real
//! transparent signing helper.

use std::collections::HashSet;

use anyhow::{anyhow, bail, Context, Result};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest as _, Sha256};
use validation_core::seeded_wire::{Block, OutPoint, Output, ParentId, ReadEntry, Transaction, Utxo};
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::Height,
    parameters::NetworkUpgrade,
    serialization::ZcashSerialize,
    transaction::{LockTime, Transaction as ZebraTransaction, TransparentSigningKey},
    transparent::{Input, OutPoint as ZebraOutPoint, Output as ZebraOutput, Script},
};

use crate::backend::{network, project_transaction};

const REGTEST_NETWORK: u8 = 2;
const FIXTURE_HEIGHT: u32 = 101;
const PARENT_HEIGHT: u32 = FIXTURE_HEIGHT - 1;
const TWO_INPUT_FIXTURE_HEIGHT: u32 = FIXTURE_HEIGHT + 1;

const COINBASE_SEQUENCE: u32 = u32::MAX;
const OP_FALSE: u8 = 0x00;
const OP_TRUE: u8 = 0x51;
const OP_SHA256: u8 = 0xa8;
const OP_EQUAL: u8 = 0x87;
const OP_PUSH_32: u8 = 0x20;
const UPSTREAM_REVISION: &str = "534549fe6b4c851b4785515fd03380cbea9e1a23";

/// A portable, exact fixture bundle. The parent state is deliberately seeded,
/// not reconstructed from the genesis history.
#[derive(Clone, Debug, Serialize)]
pub struct FixtureBundle {
    pub cases: Vec<Fixture>,
    /// Operational boundary and multi-view episode inputs, not baseline cases.
    pub scenarios: Vec<Fixture>,
    pub provenance: Value,
}

/// One independently intended seeded state/script scenario.
#[derive(Clone, Debug, Serialize)]
pub struct Fixture {
    pub name: String,
    pub parent: ParentId,
    pub seed: Vec<ReadEntry>,
    pub block: Block,
    pub expected: String,
}

/// Builds genuine signed and script-level fixtures for the configured Regtest
/// network. The expectation records the intended seeded outcome; it is not a
/// substitute for executing the backend.
pub fn export_fixtures() -> Result<FixtureBundle> {
    let source_network = network();
    let parent = seeded_parent();

    let signed = signed_dependency_cases(&source_network, &parent)?;
    let two_input_signed = two_input_signed_case(&source_network)?;

    let op_true = script_case(
        "script-op-true-positive",
        &parent,
        vec![OP_TRUE],
        Vec::new(),
        "accept",
    )?;
    let op_false = script_case(
        "script-op-false-invalid",
        &parent,
        vec![OP_FALSE],
        Vec::new(),
        "reject_script",
    )?;
    let hashlock_positive = hashlock_case(
        "script-sha256-preimage-positive",
        &parent,
        b"zpoon-seeded-v2-real-preimage",
        b"zpoon-seeded-v2-real-preimage",
        "accept",
    )?;
    let hashlock_invalid = hashlock_case(
        "script-sha256-preimage-invalid",
        &parent,
        b"zpoon-seeded-v2-real-preimage",
        b"zpoon-seeded-v2-wrong-preimage",
        "reject_script",
    )?;
    let maturity_fixtures = [
        maturity_fixture(
            "maturity-candidate199-age100",
            199,
            99,
            "accept_baseline_and_private_pre_activation",
        )?,
        maturity_fixture(
            "maturity-candidate200-age100",
            200,
            100,
            "baseline_accept_private_reject_maturity",
        )?,
        maturity_fixture(
            "maturity-candidate201-age100",
            201,
            101,
            "baseline_accept_private_reject_maturity",
        )?,
        maturity_fixture(
            "maturity-candidate201-age101",
            201,
            100,
            "accept_baseline_and_private",
        )?,
    ];
    let MaturityFixture {
        fixture: coinbase_only_200,
        provenance: coinbase_only_provenance,
    } = coinbase_only_fixture("maturity-coinbase-only-200", 200, 100)?;
    let state_cases = state_validation_fixtures()?;

    let mut cases = Vec::with_capacity(21);
    cases.push(signed.valid);
    cases.push(two_input_signed.fixture);
    cases.push(signed.future_reference);
    cases.push(signed.invalid_ecdsa_witness);
    cases.push(signed.invalid_der_witness);
    cases.push(op_true);
    cases.push(op_false);
    cases.push(hashlock_positive);
    cases.push(hashlock_invalid);
    let mut maturity_matrix = Vec::with_capacity(maturity_fixtures.len());
    for maturity in maturity_fixtures {
        cases.push(maturity.fixture);
        maturity_matrix.push(maturity.provenance);
    }
    cases.push(coinbase_only_200);
    cases.extend(state_cases);
    let mut scenarios = generated_chain_fixtures(
        101,
        &[
            "generated-state-chain-a",
            "generated-state-chain-b",
            "generated-state-chain-fork",
        ],
    )?;
    scenarios.extend(generated_chain_fixtures(
        199,
        &[
            "generated-private-chain-before",
            "generated-private-chain-after",
        ],
    )?);
    scenarios.push(lifecycle_fixture("lifecycle-undo-limit-overflow", 838_450)?);
    scenarios.push(lifecycle_fixture("lifecycle-undo-limit-exact", 838_435)?);

    Ok(FixtureBundle {
        cases,
        scenarios,
        provenance: json!({
            "upstream_repository": "https://github.com/ZcashFoundation/zebra",
            "upstream_revision": UPSTREAM_REVISION,
            "network": "Zebra configured Regtest with NU5 at height 1",
            "seeded_parent": {
                "description": "Each fixture starts from the explicit seed rows in its own seeded parent snapshot.",
                "genesis_history_validated": false,
                "full_consensus_authenticated": false,
            },
            "constructors": {
                "signed_dependency": "zebra_chain::transaction::Transaction::signed_transparent",
                "transparent_script_transactions": "zebra_chain::transaction::Transaction::test_v5",
                "script_verifier": "zebra_script::CachedFfiTransaction",
                "hash": "sha2::Sha256",
                "lifecycle_coinbase": "zebra_chain::transaction::Transaction::test_v4",
            },
            "script_controls": {
                "op_true": "empty unlocking script against OP_TRUE",
                "op_false": "empty unlocking script against OP_FALSE",
                "hashlock": "OP_SHA256 <digest> OP_EQUAL with a canonical direct preimage push",
                "invalid_ecdsa": "a real signed P2PKH witness with one non-leading R-scalar payload byte modified while DER and sighash encoding stay intact",
                "invalid_der": "a real signed P2PKH witness with its DER sequence tag modified",
            },
            "signed_transaction_raw": {
                "a_raw_hex": hex::encode(&signed.valid_a_raw),
                "b_raw_hex": hex::encode(&signed.valid_b_raw),
                "invalid_ecdsa_raw_hex": hex::encode(&signed.invalid_ecdsa_raw),
                "invalid_der_raw_hex": hex::encode(&signed.invalid_der_raw),
                "seed_authority": "The signed source is an explicit seeded P2PKH UTXO, not reconstructed chain history.",
            },
            "same_block_dependency_ordering": {
                "accepted": "signed-same-block-a-to-b places the real producer A before its signed spender B.",
                "future_reference": "signed-same-block-future-reference uses the same raw A/B dependency in the invalid B-then-A order.",
            },
            "two_input_signed_ecdsa": two_input_signed.provenance,
            "maturity_matrix": maturity_matrix,
            "coinbase_only_composition": coinbase_only_provenance,
            "state_validation": {
                "construction": "All candidate transactions are genuine Zebra v5 serializations projected back from their raw bytes.",
                "source_authority": "The fixtures exercise explicit trusted seeded seed rows, not an authenticated source-chain state oracle.",
                "output_collision": "state-output-collision deliberately seeds a present UTXO at the actual candidate transaction output outpoint.",
                "cases": [
                    "state-missing-utxo-context",
                    "state-distinct-txids-duplicate-spend",
                    "state-duplicate-input",
                    "state-output-collision",
                    "state-negative-fee",
                    "state-zero-fee",
                    "state-coinbase-over-reward",
                ],
            },
            "scenario_inputs": {
                "generation": "Original SDK v4/v5 serializations and host projections; OP_TRUE spends run through the actual script backend.",
                "chain": "101->102 plus a distinct child fork at102; initialized only from the first fixture's explicit seed.",
                "private_chain": "199->200 under package1, with descendant undo across activation.",
                "lifecycle": "Height200 v4 coinbase, value1, 838450-byte overflowing and 838435-byte tightly admitted output scripts; no script-verification job is required for creation.",
                "baseline_counting": "Scenario-only inputs are excluded from the21 baseline fixtures and from generated campaign counts.",
            },
            "v5_witness_identity_control": {
                "valid_transaction_id": hex::encode(signed.valid_a_txid),
                "invalid_ecdsa_transaction_id": hex::encode(signed.invalid_ecdsa_txid),
                "invalid_der_transaction_id": hex::encode(signed.invalid_der_txid),
                "same_txid_after_ecdsa_mutation": signed.valid_a_txid == signed.invalid_ecdsa_txid,
                "same_txid_after_der_mutation": signed.valid_a_txid == signed.invalid_der_txid,
                "valid_raw_sha256": hex::encode(signed.valid_a_raw_sha256),
                "invalid_ecdsa_raw_sha256": hex::encode(signed.invalid_ecdsa_raw_sha256),
                "invalid_der_raw_sha256": hex::encode(signed.invalid_der_raw_sha256),
                "ecdsa_raw_bytes_differ": signed.valid_a_raw_sha256 != signed.invalid_ecdsa_raw_sha256,
                "der_raw_bytes_differ": signed.valid_a_raw_sha256 != signed.invalid_der_raw_sha256,
                "binding_requirement": "seeded input identity includes full raw authorization-bearing bytes, not the v5 txid alone.",
            },
        }),
    })
}

struct SignedCases {
    valid: Fixture,
    future_reference: Fixture,
    invalid_ecdsa_witness: Fixture,
    invalid_der_witness: Fixture,
    valid_a_txid: [u8; 32],
    invalid_ecdsa_txid: [u8; 32],
    invalid_der_txid: [u8; 32],
    valid_a_raw: Vec<u8>,
    valid_b_raw: Vec<u8>,
    invalid_ecdsa_raw: Vec<u8>,
    invalid_der_raw: Vec<u8>,
    valid_a_raw_sha256: [u8; 32],
    invalid_ecdsa_raw_sha256: [u8; 32],
    invalid_der_raw_sha256: [u8; 32],
}

struct MaturityFixture {
    fixture: Fixture,
    provenance: Value,
}

struct TwoInputSignedCase {
    fixture: Fixture,
    provenance: Value,
}

fn signed_dependency_cases(
    source_network: &zebra_chain::parameters::Network,
    parent: &ParentId,
) -> Result<SignedCases> {
    let key = TransparentSigningKey::random();
    let owner = key.address(source_network.kind());
    let seed_point = OutPoint {
        hash: label_digest(b"zpoon:seeded:fixture:signed-parent-output:v2"),
        index: 0,
    };
    let seed_output = output(20_000_000, owner.script().as_raw_bytes())?;
    let zebra_seed_output = zebra_output(&seed_output)?;
    let zebra_seed_point = zebra_outpoint(&seed_point);

    let a = ZebraTransaction::signed_transparent(
        source_network,
        Height(FIXTURE_HEIGHT),
        &key,
        &[(zebra_seed_point, zebra_seed_output)],
        &[(owner, nonnegative_amount(8_000_000)?)],
    )
    .map_err(anyhow::Error::from_boxed)
    .context("constructing signed same-block dependency transaction A")?;
    let a_outputs = a.outputs();
    let a_output = a_outputs.first().cloned().ok_or_else(|| {
        anyhow!("Zebra signed transaction A unexpectedly has no recipient output")
    })?;
    let b = ZebraTransaction::signed_transparent(
        source_network,
        Height(FIXTURE_HEIGHT),
        &key,
        &[(
            ZebraOutPoint {
                hash: a.hash(),
                index: 0,
            },
            a_output,
        )],
        &[(owner, nonnegative_amount(3_000_000)?)],
    )
    .map_err(anyhow::Error::from_boxed)
    .context("constructing signed same-block dependency transaction B")?;
    let invalid_ecdsa = invalid_ecdsa_witness(&a)?;
    let invalid_der = invalid_der_witness(&a)?;

    let valid_a_raw = transaction_raw(&a)?;
    let invalid_ecdsa_raw = transaction_raw(&invalid_ecdsa)?;
    let invalid_der_raw = transaction_raw(&invalid_der)?;
    let valid_b_raw = transaction_raw(&b)?;
    if a.hash() != invalid_ecdsa.hash() {
        bail!("ECDSA witness mutation changed the effects txid; fixture control is invalid");
    }
    if a.hash() != invalid_der.hash() {
        bail!("DER witness mutation changed the effects txid; fixture control is invalid");
    }
    if valid_a_raw == invalid_ecdsa_raw {
        bail!("ECDSA witness mutation did not change the original raw bytes");
    }
    if valid_a_raw == invalid_der_raw {
        bail!("DER witness mutation did not change the original raw bytes");
    }
    let valid_a_raw_sha256 = sha256(&valid_a_raw);
    let invalid_ecdsa_raw_sha256 = sha256(&invalid_ecdsa_raw);
    let invalid_der_raw_sha256 = sha256(&invalid_der_raw);

    let seed = vec![seed_entry(seed_point, seed_output, 1, true)];
    let valid_block = fixture_block(
        parent,
        &[coinbase_transaction(FIXTURE_HEIGHT)?, a.clone(), b.clone()],
    )?;
    let future_block = fixture_block(
        parent,
        &[coinbase_transaction(FIXTURE_HEIGHT)?, b.clone(), a.clone()],
    )?;
    let invalid_ecdsa_block = fixture_block(
        parent,
        &[coinbase_transaction(FIXTURE_HEIGHT)?, invalid_ecdsa.clone()],
    )?;
    let invalid_der_block = fixture_block(
        parent,
        &[coinbase_transaction(FIXTURE_HEIGHT)?, invalid_der.clone()],
    )?;
    let valid_seed = with_created_absences(seed.clone(), &valid_block)?;
    let future_seed = with_created_absences(seed.clone(), &future_block)?;
    let invalid_ecdsa_seed = with_created_absences(seed.clone(), &invalid_ecdsa_block)?;
    let invalid_der_seed = with_created_absences(seed, &invalid_der_block)?;

    Ok(SignedCases {
        valid: Fixture {
            name: "signed-same-block-a-to-b".to_owned(),
            parent: parent.clone(),
            seed: valid_seed,
            block: valid_block,
            expected: "accept".to_owned(),
        },
        future_reference: Fixture {
            name: "signed-same-block-future-reference".to_owned(),
            parent: parent.clone(),
            seed: future_seed,
            block: future_block,
            expected: "reject_missing_utxo_future_reference".to_owned(),
        },
        invalid_ecdsa_witness: Fixture {
            name: "v5-same-txid-invalid-ecdsa-witness".to_owned(),
            parent: parent.clone(),
            seed: invalid_ecdsa_seed,
            block: invalid_ecdsa_block,
            expected: "reject_script".to_owned(),
        },
        invalid_der_witness: Fixture {
            name: "v5-same-txid-invalid-der-witness".to_owned(),
            parent: parent.clone(),
            seed: invalid_der_seed,
            block: invalid_der_block,
            expected: "reject_script".to_owned(),
        },
        valid_a_txid: a.hash().0,
        invalid_ecdsa_txid: invalid_ecdsa.hash().0,
        invalid_der_txid: invalid_der.hash().0,
        valid_a_raw,
        valid_b_raw,
        invalid_ecdsa_raw,
        invalid_der_raw,
        valid_a_raw_sha256,
        invalid_ecdsa_raw_sha256,
        invalid_der_raw_sha256,
    })
}

fn two_input_signed_case(
    source_network: &zebra_chain::parameters::Network,
) -> Result<TwoInputSignedCase> {
    let name = "signed-two-input-ecdsa-order";
    let parent = named_parent(name, TWO_INPUT_FIXTURE_HEIGHT - 1);
    let key = TransparentSigningKey::random();
    let owner = key.address(source_network.kind());
    let source_one = coinbase_transaction_with_script(
        1,
        b"zpoon-seeded-v2-two-input-source-one",
        20_000_000,
        owner.script().as_raw_bytes(),
    )?;
    let source_two = coinbase_transaction_with_script(
        2,
        b"zpoon-seeded-v2-two-input-source-two",
        20_000_000,
        owner.script().as_raw_bytes(),
    )?;
    let source_one_output = source_one
        .outputs()
        .into_iter()
        .next()
        .ok_or_else(|| anyhow!("first two-input source coinbase has no output"))?;
    let source_two_output = source_two
        .outputs()
        .into_iter()
        .next()
        .ok_or_else(|| anyhow!("second two-input source coinbase has no output"))?;
    let source_one_point = OutPoint {
        hash: source_one.hash().0,
        index: 0,
    };
    let source_two_point = OutPoint {
        hash: source_two.hash().0,
        index: 0,
    };
    let spend = ZebraTransaction::signed_transparent(
        source_network,
        Height(TWO_INPUT_FIXTURE_HEIGHT),
        &key,
        &[
            (zebra_outpoint(&source_one_point), source_one_output.clone()),
            (zebra_outpoint(&source_two_point), source_two_output.clone()),
        ],
        &[(owner, nonnegative_amount(15_000_000)?)],
    )
    .map_err(anyhow::Error::from_boxed)
    .context("constructing genuine two-input signed transparent fixture transaction")?;
    let source_one_raw = transaction_raw(&source_one)?;
    let source_two_raw = transaction_raw(&source_two)?;
    let spend_raw = transaction_raw(&spend)?;
    let candidate_coinbase =
        coinbase_transaction_with_data(TWO_INPUT_FIXTURE_HEIGHT, b"zpoon-seeded-v2-two-input-candidate")?;
    let block = fixture_block(&parent, &[candidate_coinbase, spend])?;
    let projected_spend = block
        .transactions
        .get(1)
        .ok_or_else(|| anyhow!("two-input fixture block has no signed transaction"))?;
    if projected_spend.inputs.len() != 2
        || projected_spend.inputs[0].point != source_one_point
        || projected_spend.inputs[1].point != source_two_point
    {
        bail!("two-input signed fixture did not preserve the two source inputs in order");
    }
    let seed = with_created_absences(
        vec![
            seed_entry(
                source_one_point,
                projected_output(&source_one_output),
                1,
                true,
            ),
            seed_entry(
                source_two_point,
                projected_output(&source_two_output),
                2,
                true,
            ),
        ],
        &block,
    )?;

    Ok(TwoInputSignedCase {
        fixture: Fixture {
            name: name.to_owned(),
            parent,
            seed,
            block,
            expected: "accept".to_owned(),
        },
        provenance: json!({
            "candidate_height": TWO_INPUT_FIXTURE_HEIGHT,
            "source_coinbases": [
                {
                    "height": 1,
                    "txid": hex::encode(source_one.hash().0),
                    "raw_hex": hex::encode(source_one_raw),
                },
                {
                    "height": 2,
                    "txid": hex::encode(source_two.hash().0),
                    "raw_hex": hex::encode(source_two_raw),
                },
            ],
            "signed_spend_raw_hex": hex::encode(spend_raw),
            "input_order": "source-one output at input index 0, source-two output at input index 1",
            "script_jobs": [
                { "tx_index": 1, "input_index": 0 },
                { "tx_index": 1, "input_index": 1 },
            ],
            "seeded_history_limit": "Both real source coinbases are explicit trusted seed UTXOs; their prior block history is not reconstructed.",
        }),
    })
}

fn invalid_ecdsa_witness(transaction: &ZebraTransaction) -> Result<ZebraTransaction> {
    mutate_first_signature_witness(transaction, |witness| {
        let signature_length = usize::from(
            *witness
                .first()
                .ok_or_else(|| anyhow!("signed transaction witness is empty"))?,
        );
        if signature_length == 0 || signature_length > 75 {
            bail!("signed transaction does not use a direct-push ECDSA signature");
        }
        let signature_end = 1 + signature_length;
        let der_end = signature_end
            .checked_sub(1)
            .ok_or_else(|| anyhow!("signed witness has no sighash byte"))?;
        if signature_end > witness.len()
            || der_end < 7
            || witness[1] != 0x30
            || usize::from(witness[2]) + 3 != der_end
            || witness[3] != 0x02
        {
            bail!("signed witness does not contain the expected DER ECDSA structure");
        }
        let r_length = usize::from(witness[4]);
        let r_start = 5usize;
        let r_end = r_start
            .checked_add(r_length)
            .ok_or_else(|| anyhow!("DER R-scalar length overflow"))?;
        if r_length < 2
            || r_end + 2 > der_end
            || witness[r_end] != 0x02
            || r_end + 2 + usize::from(witness[r_end + 1]) != der_end
        {
            bail!("signed witness does not contain two canonical DER scalars");
        }

        // This is not a DER mutation: it changes a non-leading R scalar byte,
        // preserving the encoded lengths, integer sign, and sighash byte while
        // making the actual ECDSA verification fail.
        witness[r_end - 1] ^= 0x01;
        Ok(())
    })
}

fn invalid_der_witness(transaction: &ZebraTransaction) -> Result<ZebraTransaction> {
    mutate_first_signature_witness(transaction, |witness| {
        let signature_length = usize::from(
            *witness
                .first()
                .ok_or_else(|| anyhow!("signed transaction witness is empty"))?,
        );
        if signature_length == 0
            || signature_length > 75
            || signature_length + 1 > witness.len()
            || witness[1] != 0x30
        {
            bail!("signed transaction does not contain the expected direct-push DER signature");
        }

        // Deliberately retain the prior encoding-negative control separately
        // from the mathematical ECDSA-negative fixture above.
        witness[1] ^= 0x01;
        Ok(())
    })
}

fn mutate_first_signature_witness(
    transaction: &ZebraTransaction,
    mutate: impl FnOnce(&mut Vec<u8>) -> Result<()>,
) -> Result<ZebraTransaction> {
    let mut inputs = transaction.inputs();
    let Some(Input::PrevOut { unlock_script, .. }) = inputs.first_mut() else {
        bail!("signed transaction has no transparent prevout input to corrupt");
    };
    let mut witness = unlock_script.as_raw_bytes().to_vec();
    mutate(&mut witness)?;
    *unlock_script = Script::new(&witness);

    let expiry = transaction
        .expiry_height()
        .ok_or_else(|| anyhow!("signed v5 transaction unexpectedly has no expiry height"))?;
    Ok(ZebraTransaction::test_v5(
        NetworkUpgrade::Nu5,
        inputs,
        transaction.outputs(),
        LockTime::unlocked(),
        expiry,
    ))
}

fn script_case(
    name: &str,
    parent: &ParentId,
    locking_script: Vec<u8>,
    unlocking_script: Vec<u8>,
    expected: &str,
) -> Result<Fixture> {
    let seed_point = OutPoint {
        hash: label_digest(name.as_bytes()),
        index: 0,
    };
    let seed_output = output(50_000, &locking_script)?;
    let transaction = transparent_v5_spend(
        FIXTURE_HEIGHT,
        &seed_point,
        &unlocking_script,
        &[output(49_000, &[OP_TRUE])?],
    )?;
    let block = fixture_block(
        parent,
        &[coinbase_transaction(FIXTURE_HEIGHT)?, transaction],
    )?;
    let seed = with_created_absences(
        vec![seed_entry(seed_point, seed_output, PARENT_HEIGHT, false)],
        &block,
    )?;
    Ok(Fixture {
        name: name.to_owned(),
        parent: parent.clone(),
        seed,
        block,
        expected: expected.to_owned(),
    })
}

fn hashlock_case(
    name: &str,
    parent: &ParentId,
    expected_preimage: &[u8],
    witness_preimage: &[u8],
    expected: &str,
) -> Result<Fixture> {
    let digest = sha256(expected_preimage);
    let mut locking_script = Vec::with_capacity(2 + digest.len() + 1);
    locking_script.push(OP_SHA256);
    locking_script.push(OP_PUSH_32);
    locking_script.extend_from_slice(&digest);
    locking_script.push(OP_EQUAL);

    let unlocking_script = direct_push(witness_preimage)?;
    script_case(name, parent, locking_script, unlocking_script, expected)
}

fn state_validation_fixtures() -> Result<Vec<Fixture>> {
    let missing_name = "state-missing-utxo-context";
    let missing_parent = named_parent(missing_name, PARENT_HEIGHT);
    let missing_point = OutPoint {
        hash: label_digest(b"zpoon:seeded:fixture:missing-context:v2"),
        index: 0,
    };
    let missing = state_case(
        missing_name,
        missing_parent,
        Vec::new(),
        vec![transparent_v5_spend(
            FIXTURE_HEIGHT,
            &missing_point,
            &[],
            &[output(49_000, &[OP_TRUE])?],
        )?],
        "reject_missing_context",
    )?;

    let duplicate_name = "state-distinct-txids-duplicate-spend";
    let duplicate_parent = named_parent(duplicate_name, PARENT_HEIGHT);
    let (duplicate_point, duplicate_output) = state_source(duplicate_name)?;
    let first_duplicate_spend = transparent_v5_spend(
        FIXTURE_HEIGHT,
        &duplicate_point,
        &[],
        &[output(49_000, &[OP_TRUE])?],
    )?;
    let second_duplicate_spend = transparent_v5_spend(
        FIXTURE_HEIGHT,
        &duplicate_point,
        &[],
        &[output(48_000, &[OP_TRUE])?],
    )?;
    if first_duplicate_spend.hash() == second_duplicate_spend.hash() {
        bail!("duplicate-spend control requires distinct transaction IDs");
    }
    let duplicate = state_case(
        duplicate_name,
        duplicate_parent,
        vec![seed_entry(
            duplicate_point.clone(),
            duplicate_output,
            PARENT_HEIGHT,
            false,
        )],
        vec![first_duplicate_spend, second_duplicate_spend],
        "reject_duplicate_spend",
    )?;

    let duplicate_input_name = "state-duplicate-input";
    let duplicate_input_parent = named_parent(duplicate_input_name, PARENT_HEIGHT);
    let (duplicate_input_point, duplicate_input_output) = state_source(duplicate_input_name)?;
    let duplicate_input = state_case(
        duplicate_input_name,
        duplicate_input_parent,
        vec![seed_entry(
            duplicate_input_point.clone(),
            duplicate_input_output,
            PARENT_HEIGHT,
            false,
        )],
        vec![transparent_v5_spend_inputs(
            FIXTURE_HEIGHT,
            vec![
                (duplicate_input_point.clone(), Vec::new()),
                (duplicate_input_point, Vec::new()),
            ],
            &[output(99_000, &[OP_TRUE])?],
        )?],
        "reject_duplicate_spend",
    )?;

    let output_collision = output_collision_fixture()?;

    let negative_fee_name = "state-negative-fee";
    let negative_fee_parent = named_parent(negative_fee_name, PARENT_HEIGHT);
    let (negative_fee_point, negative_fee_output) = state_source(negative_fee_name)?;
    let negative_fee = state_case(
        negative_fee_name,
        negative_fee_parent,
        vec![seed_entry(
            negative_fee_point.clone(),
            negative_fee_output,
            PARENT_HEIGHT,
            false,
        )],
        vec![transparent_v5_spend(
            FIXTURE_HEIGHT,
            &negative_fee_point,
            &[],
            &[output(50_001, &[OP_TRUE])?],
        )?],
        "reject_negative_fee",
    )?;

    let zero_fee_name = "state-zero-fee";
    let zero_fee_parent = named_parent(zero_fee_name, PARENT_HEIGHT);
    let (zero_fee_point, zero_fee_output) = state_source(zero_fee_name)?;
    let zero_fee = state_case(
        zero_fee_name,
        zero_fee_parent,
        vec![seed_entry(
            zero_fee_point.clone(),
            zero_fee_output,
            PARENT_HEIGHT,
            false,
        )],
        vec![transparent_v5_spend(
            FIXTURE_HEIGHT,
            &zero_fee_point,
            &[],
            &[output(50_000, &[OP_TRUE])?],
        )?],
        "accept_zero_fee",
    )?;

    let reward_name = "state-coinbase-over-reward";
    let reward_parent = named_parent(reward_name, PARENT_HEIGHT);
    let reward_block = fixture_block(
        &reward_parent,
        &[coinbase_transaction_with_output(
            FIXTURE_HEIGHT,
            b"zpoon-seeded-v2-state-coinbase-over-reward",
            625_000_001,
        )?],
    )?;
    let reward_seed = with_created_absences(Vec::new(), &reward_block)?;
    let over_reward = Fixture {
        name: reward_name.to_owned(),
        parent: reward_parent,
        seed: reward_seed,
        block: reward_block,
        expected: "reject_coinbase_reward".to_owned(),
    };

    Ok(vec![
        missing,
        duplicate,
        duplicate_input,
        output_collision,
        negative_fee,
        zero_fee,
        over_reward,
    ])
}

fn state_case(
    name: &str,
    parent: ParentId,
    initial_seed: Vec<ReadEntry>,
    ordinary_transactions: Vec<ZebraTransaction>,
    expected: &str,
) -> Result<Fixture> {
    let block = state_block(name, &parent, ordinary_transactions)?;
    let seed = with_created_absences(initial_seed, &block)?;
    Ok(Fixture {
        name: name.to_owned(),
        parent,
        seed,
        block,
        expected: expected.to_owned(),
    })
}

fn state_block(
    name: &str,
    parent: &ParentId,
    ordinary_transactions: Vec<ZebraTransaction>,
) -> Result<Block> {
    let mut transactions = Vec::with_capacity(ordinary_transactions.len() + 1);
    let coinbase_data = format!("zpoon-seeded-v2-state-coinbase:{name}");
    transactions.push(coinbase_transaction_with_data(
        FIXTURE_HEIGHT,
        coinbase_data.as_bytes(),
    )?);
    transactions.extend(ordinary_transactions);
    fixture_block(parent, &transactions)
}

fn state_source(name: &str) -> Result<(OutPoint, Output)> {
    let mut source_label = b"zpoon:seeded:fixture:state-source:v2\0".to_vec();
    source_label.extend_from_slice(name.as_bytes());
    Ok((
        OutPoint {
            hash: sha256(&source_label),
            index: 0,
        },
        output(50_000, &[OP_TRUE])?,
    ))
}

fn output_collision_fixture() -> Result<Fixture> {
    let name = "state-output-collision";
    let parent = named_parent(name, PARENT_HEIGHT);
    let (source_point, source_output) = state_source(name)?;
    let ordinary = transparent_v5_spend(
        FIXTURE_HEIGHT,
        &source_point,
        &[],
        &[output(49_000, &[OP_TRUE])?],
    )?;
    let block = state_block(name, &parent, vec![ordinary])?;
    let collision_point = OutPoint {
        hash: block
            .transactions
            .get(1)
            .ok_or_else(|| anyhow!("state output-collision block has no ordinary transaction"))?
            .id,
        index: 0,
    };
    let mut seed = with_created_absences(
        vec![seed_entry(
            source_point,
            source_output,
            PARENT_HEIGHT,
            false,
        )],
        &block,
    )?;
    replace_created_absence(
        &mut seed,
        &collision_point,
        Utxo {
            output: output(1, &[OP_TRUE])?,
            height: PARENT_HEIGHT,
            coinbase: false,
        },
    )?;
    Ok(Fixture {
        name: name.to_owned(),
        parent,
        seed,
        block,
        expected: "reject_output_collision".to_owned(),
    })
}

fn replace_created_absence(seed: &mut [ReadEntry], point: &OutPoint, value: Utxo) -> Result<()> {
    let entry = seed
        .iter_mut()
        .find(|entry| entry.point == *point)
        .ok_or_else(|| anyhow!("fixture has no created-output footprint entry to replace"))?;
    if entry.value.is_some() {
        bail!("fixture output-collision footprint was not initially absent");
    }
    entry.value = Some(value);
    Ok(())
}

fn maturity_fixture(
    name: &str,
    candidate_height: u32,
    birth_height: u32,
    expected: &str,
) -> Result<MaturityFixture> {
    if birth_height == 0 || birth_height >= candidate_height {
        bail!("maturity fixture {name} has an invalid coinbase birth/candidate height pair");
    }
    let parent = named_parent(name, candidate_height - 1);
    let source_data = format!("zpoon-seeded-v2-maturity-source:{name}");
    let source_coinbase = coinbase_transaction_with_data(birth_height, source_data.as_bytes())?;
    let source_raw = transaction_raw(&source_coinbase)?;
    let source_output = source_coinbase
        .outputs()
        .into_iter()
        .next()
        .ok_or_else(|| anyhow!("maturity source coinbase has no transparent output"))?;
    let seed_point = OutPoint {
        hash: source_coinbase.hash().0,
        index: 0,
    };
    let seed_output = projected_output(&source_output);
    let spend = transparent_v5_spend(
        candidate_height,
        &seed_point,
        &[],
        &[output(49_000, &[OP_TRUE])?],
    )?;
    let candidate_data = format!("zpoon-seeded-v2-maturity-candidate:{name}");
    let candidate_coinbase =
        coinbase_transaction_with_data(candidate_height, candidate_data.as_bytes())?;
    let block = fixture_block(&parent, &[candidate_coinbase, spend])?;
    let seed = with_created_absences(
        vec![seed_entry(seed_point, seed_output, birth_height, true)],
        &block,
    )?;
    let age = candidate_height - birth_height;

    Ok(MaturityFixture {
        fixture: Fixture {
            name: name.to_owned(),
            parent,
            seed,
            block,
            expected: expected.to_owned(),
        },
        provenance: json!({
            "fixture": name,
            "candidate_height": candidate_height,
            "source_coinbase_birth_height": birth_height,
            "source_coinbase_age": age,
            "source_coinbase_txid": hex::encode(source_coinbase.hash().0),
            "source_coinbase_raw_hex": hex::encode(source_raw),
            "source_output_index": 0,
            "source_output_coinbase": true,
            "spend_script": "OP_TRUE",
            "expectation": expected,
        }),
    })
}

fn coinbase_only_fixture(
    name: &str,
    candidate_height: u32,
    birth_height: u32,
) -> Result<MaturityFixture> {
    if birth_height == 0 || birth_height >= candidate_height {
        bail!("coinbase-only fixture has an invalid retained-source birth/candidate height pair");
    }
    let parent = named_parent(name, candidate_height - 1);
    let source_data = format!("zpoon-seeded-v2-coinbase-only-source:{name}");
    let source_coinbase = coinbase_transaction_with_data(birth_height, source_data.as_bytes())?;
    let source_raw = transaction_raw(&source_coinbase)?;
    let source_output = source_coinbase
        .outputs()
        .into_iter()
        .next()
        .ok_or_else(|| anyhow!("coinbase-only source transaction has no output"))?;
    let source_point = OutPoint {
        hash: source_coinbase.hash().0,
        index: 0,
    };
    let candidate_data = format!("zpoon-seeded-v2-coinbase-only:{name}");
    let block = fixture_block(
        &parent,
        &[coinbase_transaction_with_data(
            candidate_height,
            candidate_data.as_bytes(),
        )?],
    )?;
    let seed = with_created_absences(
        vec![seed_entry(
            source_point,
            projected_output(&source_output),
            birth_height,
            true,
        )],
        &block,
    )?;
    Ok(MaturityFixture {
        fixture: Fixture {
            name: name.to_owned(),
            parent,
            seed,
            block,
            expected: "accept".to_owned(),
        },
        provenance: json!({
            "fixture": name,
            "candidate_height": candidate_height,
            "retained_source_birth_height": birth_height,
            "retained_source_age_at_candidate": candidate_height - birth_height,
            "retained_source_coinbase_txid": hex::encode(source_coinbase.hash().0),
            "retained_source_coinbase_raw_hex": hex::encode(source_raw),
            "retained_source_is_not_spent_by_the_candidate_block": true,
            "candidate_output": "real v5 coinbase OP_TRUE output for runner-composed height-201 traces",
            "full_history_validated": false,
        }),
    })
}

fn generated_chain_fixtures(first_height: u32, names: &[&str]) -> Result<Vec<Fixture>> {
    let parent = named_parent(names[0], first_height - 1);
    let (source, source_output) = state_source(names[0])?;
    let first_output = output(40_000, &[OP_TRUE])?;
    let first_spend = transparent_v5_spend(
        first_height,
        &source,
        &[],
        std::slice::from_ref(&first_output),
    )?;
    let first_block = fixture_block(
        &parent,
        &[
            coinbase_transaction_with_data(first_height, names[0].as_bytes())?,
            first_spend,
        ],
    )?;
    let first_point = OutPoint {
        hash: first_block.transactions[1].id,
        index: 0,
    };
    let next_parent = ParentId {
        network: REGTEST_NETWORK,
        block_hash: first_block.id,
        height: first_height,
        commitment: label_digest(names[0].as_bytes()),
        generation: 0,
    };
    let first_seed = with_created_absences(
        vec![seed_entry(source, source_output, 1, false)],
        &first_block,
    )?;
    let mut fixtures = vec![Fixture {
        name: names[0].to_owned(),
        parent,
        seed: first_seed,
        block: first_block,
        expected: "scenario_only".to_owned(),
    }];
    for (branch, name) in names[1..].iter().enumerate() {
        let height = first_height + 1;
        let child_output = output(30_000 - i64::try_from(branch)?, &[OP_TRUE])?;
        let child_spend = transparent_v5_spend(height, &first_point, &[], &[child_output])?;
        let block = fixture_block(
            &next_parent,
            &[
                coinbase_transaction_with_data(height, name.as_bytes())?,
                child_spend,
            ],
        )?;
        let seed = with_created_absences(
            vec![seed_entry(
                first_point.clone(),
                first_output.clone(),
                first_height,
                false,
            )],
            &block,
        )?;
        fixtures.push(Fixture {
            name: (*name).to_owned(),
            parent: next_parent.clone(),
            seed,
            block,
            expected: "scenario_only".to_owned(),
        });
    }
    Ok(fixtures)
}

fn lifecycle_fixture(name: &str, script_len: usize) -> Result<Fixture> {
    let parent = named_parent(name, 199);
    let coinbase = ZebraTransaction::test_v4(
        vec![Input::Coinbase {
            height: Height(200),
            data: Vec::new(),
            sequence: COINBASE_SEQUENCE,
        }],
        vec![zebra_output(&output(1, &vec![0x6a; script_len])?)?],
        LockTime::unlocked(),
        Height(200),
    );
    let block = fixture_block(&parent, &[coinbase])?;
    let seed = with_created_absences(Vec::new(), &block)?;
    Ok(Fixture {
        name: name.to_owned(),
        parent,
        seed,
        block,
        expected: "scenario_only".to_owned(),
    })
}

fn transparent_v5_spend(
    candidate_height: u32,
    point: &OutPoint,
    unlocking_script: &[u8],
    outputs: &[Output],
) -> Result<ZebraTransaction> {
    transparent_v5_spend_inputs(
        candidate_height,
        vec![(point.clone(), unlocking_script.to_vec())],
        outputs,
    )
}

fn transparent_v5_spend_inputs(
    candidate_height: u32,
    spends: Vec<(OutPoint, Vec<u8>)>,
    outputs: &[Output],
) -> Result<ZebraTransaction> {
    let expiry = candidate_height
        .checked_add(20)
        .ok_or_else(|| anyhow!("fixture expiry height overflows u32"))?;
    let inputs = spends
        .into_iter()
        .map(|(point, unlocking_script)| Input::PrevOut {
            outpoint: zebra_outpoint(&point),
            unlock_script: Script::new(&unlocking_script),
            sequence: COINBASE_SEQUENCE,
        })
        .collect();
    let zebra_outputs = outputs
        .iter()
        .map(zebra_output)
        .collect::<Result<Vec<_>>>()?;
    Ok(ZebraTransaction::test_v5(
        NetworkUpgrade::Nu5,
        inputs,
        zebra_outputs,
        LockTime::unlocked(),
        Height(expiry),
    ))
}

fn coinbase_transaction(height: u32) -> Result<ZebraTransaction> {
    coinbase_transaction_with_data(height, b"zpoon-seeded-v2-fixture")
}

fn coinbase_transaction_with_data(height: u32, data: &[u8]) -> Result<ZebraTransaction> {
    coinbase_transaction_with_output(height, data, 50_000)
}

fn coinbase_transaction_with_output(
    height: u32,
    data: &[u8],
    value: i64,
) -> Result<ZebraTransaction> {
    coinbase_transaction_with_script(height, data, value, &[OP_TRUE])
}

fn coinbase_transaction_with_script(
    height: u32,
    data: &[u8],
    value: i64,
    script: &[u8],
) -> Result<ZebraTransaction> {
    let inputs = vec![Input::Coinbase {
        height: Height(height),
        data: data.to_vec(),
        sequence: COINBASE_SEQUENCE,
    }];
    let outputs = vec![zebra_output(&output(value, script)?)?];
    Ok(ZebraTransaction::test_v5(
        NetworkUpgrade::Nu5,
        inputs,
        outputs,
        LockTime::unlocked(),
        Height(height),
    ))
}

fn fixture_block(parent: &ParentId, transactions: &[ZebraTransaction]) -> Result<Block> {
    let transactions = transactions
        .iter()
        .map(|transaction| {
            let raw = transaction_raw(transaction)?;
            project_transaction(&raw)
        })
        .collect::<Result<Vec<Transaction>>>()?;
    let mut identity_material = Vec::new();
    identity_material.extend_from_slice(b"zpoon:seeded:fixture:block:v2\0");
    identity_material.extend_from_slice(&parent.block_hash);
    for transaction in &transactions {
        identity_material.extend_from_slice(&transaction.raw);
    }
    Ok(Block {
        id: sha256(&identity_material),
        parent_hash: parent.block_hash,
        time: 0,
        transactions,
    })
}

fn seeded_parent() -> ParentId {
    ParentId {
        network: REGTEST_NETWORK,
        block_hash: label_digest(b"zpoon:seeded:fixture:seeded-parent-hash:v2"),
        height: PARENT_HEIGHT,
        commitment: label_digest(b"zpoon:seeded:fixture:seeded-parent-commitment:v2"),
        generation: 0,
    }
}

fn named_parent(name: &str, height: u32) -> ParentId {
    let mut block_hash_material = b"zpoon:seeded:fixture:parent-hash:v2\0".to_vec();
    block_hash_material.extend_from_slice(name.as_bytes());
    let mut commitment_material = b"zpoon:seeded:fixture:parent-commitment:v2\0".to_vec();
    commitment_material.extend_from_slice(name.as_bytes());
    ParentId {
        network: REGTEST_NETWORK,
        block_hash: sha256(&block_hash_material),
        height,
        commitment: sha256(&commitment_material),
        generation: 0,
    }
}

fn seed_entry(point: OutPoint, output: Output, height: u32, coinbase: bool) -> ReadEntry {
    ReadEntry {
        point,
        value: Some(Utxo {
            output,
            height,
            coinbase,
        }),
    }
}

fn with_created_absences(mut seed: Vec<ReadEntry>, block: &Block) -> Result<Vec<ReadEntry>> {
    let mut points = HashSet::with_capacity(seed.len());
    for entry in &seed {
        if !points.insert(entry.point.clone()) {
            bail!("fixture seed has duplicate outpoint entries");
        }
    }
    for transaction in &block.transactions {
        for (index, _) in transaction.outputs.iter().enumerate() {
            let index = u32::try_from(index).context("fixture transaction has too many outputs")?;
            let point = OutPoint {
                hash: transaction.id,
                index,
            };
            if !points.insert(point.clone()) {
                bail!("fixture footprint collides at a created outpoint");
            }
            seed.push(ReadEntry { point, value: None });
        }
    }
    Ok(seed)
}

fn output(value: i64, script: &[u8]) -> Result<Output> {
    nonnegative_amount(value)?;
    Ok(Output {
        value,
        script: script.to_vec(),
    })
}

fn projected_output(output: &ZebraOutput) -> Output {
    Output {
        value: output.value().zatoshis(),
        script: output.lock_script.as_raw_bytes().to_vec(),
    }
}

fn zebra_output(output: &Output) -> Result<ZebraOutput> {
    Ok(ZebraOutput::new(
        nonnegative_amount(output.value)?,
        Script::new(&output.script),
    ))
}

fn nonnegative_amount(value: i64) -> Result<Amount<NonNegative>> {
    Amount::<NonNegative>::try_from(value)
        .with_context(|| format!("fixture amount {value} is not a Zebra non-negative amount"))
}

fn zebra_outpoint(point: &OutPoint) -> ZebraOutPoint {
    ZebraOutPoint {
        hash: point.hash.into(),
        index: point.index,
    }
}

fn transaction_raw(transaction: &ZebraTransaction) -> Result<Vec<u8>> {
    transaction
        .zcash_serialize_to_vec()
        .context("serializing genuine Zebra fixture transaction")
}

fn direct_push(bytes: &[u8]) -> Result<Vec<u8>> {
    let length =
        u8::try_from(bytes.len()).context("fixture script push exceeds direct-push range")?;
    if length > 75 {
        bail!("fixture script preimage requires a non-canonical push opcode");
    }
    let mut script = Vec::with_capacity(bytes.len() + 1);
    script.push(length);
    script.extend_from_slice(bytes);
    Ok(script)
}

fn label_digest(label: &[u8]) -> [u8; 32] {
    sha256(label)
}

fn sha256(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}
