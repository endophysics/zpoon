//! Direct witness for Zebra's transaction-local shielded spend-conflict check.
//!
//! The V4 transactions constructed here carry structural source components and
//! deliberately do not claim proof, signature, contextual, or full transaction validity.

use std::sync::LazyLock;

use serde::Deserialize;
use serde_json::{json, Value};
use zcash_primitives::transaction::{Authorized, TransactionData, TxVersion};
use zcash_protocol::{
    consensus::{BlockHeight, BranchId},
    value::ZatBalance,
};
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::Block,
    primitives::{x25519, Groth16Proof},
    serialization::ZcashDeserialize,
    sprout,
    transaction::{JoinSplitData, Transaction},
};
use zebra_consensus::error::TransactionError;

type SaplingAuth = sapling_crypto::bundle::Authorized;
type SaplingBundle = sapling_crypto::Bundle<SaplingAuth, ZatBalance>;
type SaplingSpend = sapling_crypto::bundle::SpendDescription<SaplingAuth>;
static SAPLING_SOURCE: LazyLock<Result<(SaplingSpend, SaplingAuth), String>> =
    LazyLock::new(load_sapling_source);

#[derive(Clone, Copy)]
struct NullifierBytes([u8; 32]);

impl<'de> Deserialize<'de> for NullifierBytes {
    fn deserialize<D: serde::Deserializer<'de>>(reader: D) -> Result<Self, D::Error> {
        let text = <&str>::deserialize(reader)?;
        let mut bytes = [0; 32];
        hex::decode_to_slice(text, &mut bytes).map_err(serde::de::Error::custom)?;
        Ok(Self(bytes))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case<'a> {
    id: &'a str,
    sprout: Vec<[NullifierBytes; 2]>,
    sapling: Vec<NullifierBytes>,
}

pub(super) fn observe(cases_json: &str) -> Result<Value, String> {
    let cases: Vec<Case<'_>> = serde_json::from_str(cases_json)
        .map_err(|error| format!("parsing spend-conflict cases: {error}"))?;
    let observations = cases
        .iter()
        .map(observe_case)
        .collect::<Result<Vec<_>, _>>()?;

    Ok(json!({
        "schemaVersion": 1,
        "scope": "synthetic-v4-spend-conflicts",
        "observations": observations,
    }))
}

fn observe_case(case: &Case<'_>) -> Result<Value, String> {
    let transaction = synthetic_v4_transaction(case)?;
    let decoded = decoded_transaction(&transaction)?;

    let (outcome, category) = match zebra_consensus::transaction::check::spend_conflicts(&transaction) {
        Ok(()) => ("accept", None),
        Err(TransactionError::DuplicateSproutNullifier(_)) => {
            ("reject", Some("DuplicateSproutNullifier"))
        }
        Err(TransactionError::DuplicateSaplingNullifier(_)) => {
            ("reject", Some("DuplicateSaplingNullifier"))
        }
        Err(error) => return Err(format!("checking spend conflicts for case {}: {error}", case.id)),
    };

    Ok(json!({
        "id": case.id,
        "decoded": decoded,
        "observed": {
            "stage": "zebra_consensus::transaction::check::spend_conflicts",
            "outcome": outcome,
            "category": category,
        },
    }))
}

fn synthetic_v4_transaction(case: &Case<'_>) -> Result<Transaction, String> {
    let data = TransactionData::<Authorized>::from_parts(
        TxVersion::V4,
        BranchId::Canopy,
        0,
        BlockHeight::from_u32(0),
        None,
        sprout_bundle(&case.sprout)?,
        sapling_bundle(&case.sapling)?,
        None,
    );
    let transaction = data
        .freeze()
        .map_err(|error| format!("freezing synthetic V4 transaction: {error}"))?;
    let mut raw = Vec::new();
    transaction
        .write(&mut raw)
        .map_err(|error| format!("serializing synthetic V4 transaction: {error}"))?;
    Transaction::zcash_deserialize(raw.as_slice())
        .map_err(|error| format!("parsing synthetic V4 transaction through Zebra: {error}"))
}

fn sprout_bundle(
    nullifiers: &[[NullifierBytes; 2]],
) -> Result<Option<zcash_primitives::transaction::components::sprout::Bundle>, String> {
    let Some((first, rest)) = nullifiers.split_first() else {
        return Ok(None);
    };
    let first = synthetic_joinsplit(*first);
    let rest = rest.iter().copied().map(synthetic_joinsplit).collect();
    let source = Transaction::test_v4_with_joinsplit_data(Some(&JoinSplitData {
        first,
        rest,
        pub_key: [0; 32].into(),
        sig: [0; 64].into(),
    }));
    source
        .sprout_bundle()
        .cloned()
        .ok_or_else(|| "synthetic V4 Sprout transaction lost its JoinSplit data".to_string())
        .map(Some)
}

fn synthetic_joinsplit(nullifiers: [NullifierBytes; 2]) -> sprout::JoinSplit<Groth16Proof> {
    let mac = sprout::note::Mac::from([0; 32]);
    sprout::JoinSplit {
        vpub_old: Amount::<NonNegative>::zero(),
        vpub_new: Amount::<NonNegative>::zero(),
        anchor: sprout::tree::Root::default(),
        nullifiers: nullifiers.map(|bytes| sprout::note::Nullifier::from(bytes.0)),
        commitments: [sprout::commitment::NoteCommitment::from([0; 32]); 2],
        ephemeral_key: x25519::PublicKey::from([0; 32]),
        random_seed: sprout::RandomSeed::from([0; 32]),
        vmacs: [mac.clone(), mac],
        zkproof: Groth16Proof::from([0; 192]),
        enc_ciphertexts: [sprout::note::EncryptedNote([0; 601]); 2],
    }
}

fn sapling_bundle(nullifiers: &[NullifierBytes]) -> Result<Option<SaplingBundle>, String> {
    if nullifiers.is_empty() {
        return Ok(None);
    }
    let (template, authorization) = SAPLING_SOURCE.as_ref().map_err(Clone::clone)?;
    let spends = nullifiers
        .iter()
        .map(|nullifier| synthetic_sapling_spend(template, nullifier.0))
        .collect();
    sapling_crypto::Bundle::from_parts(
        spends,
        Vec::new(),
        ZatBalance::zero(),
        *authorization,
    )
    .ok_or_else(|| "constructing synthetic Sapling bundle produced no descriptions".to_string())
    .map(Some)
}

fn synthetic_sapling_spend(template: &SaplingSpend, nullifier: [u8; 32]) -> SaplingSpend {
    SaplingSpend::from_parts(
        template.cv().clone(),
        template.anchor().clone(),
        sapling_crypto::Nullifier(nullifier),
        template.rk().clone(),
        *template.zkproof(),
        *template.spend_auth_sig(),
    )
}

fn load_sapling_source() -> Result<(SaplingSpend, SaplingAuth), String> {
    // This pinned structural fixture has four Sapling spends. Only the typed
    // shape is used; replacing the nullifier does not preserve its authorization.
    let block = Block::zcash_deserialize(&zebra_test::vectors::BLOCK_TESTNET_1842421_BYTES[..])
        .map_err(|error| format!("parsing pinned Sapling source block: {error}"))?;
    block
        .transactions
        .iter()
        .filter_map(|transaction| transaction.sapling_bundle())
        .find_map(|bundle| {
            bundle.shielded_spends().first()
                .map(|spend| (spend.clone(), *bundle.authorization()))
        })
        .ok_or_else(|| "pinned Zebra block vector has no Sapling spend".to_string())
}

fn decoded_transaction(transaction: &Transaction) -> Result<Value, String> {
    if transaction.version() != 4 {
        return Err(format!("synthetic transaction has version {} instead of 4", transaction.version()));
    }
    if transaction.spent_outpoints().next().is_some() {
        return Err("synthetic transaction unexpectedly has transparent outpoints".to_string());
    }
    if transaction.orchard_nullifiers().next().is_some() {
        return Err("synthetic V4 transaction unexpectedly has Orchard nullifiers".to_string());
    }
    if transaction.ironwood_nullifiers().next().is_some() {
        return Err("synthetic V4 transaction unexpectedly has Ironwood nullifiers".to_string());
    }

    let sprout = transaction
        .sprout_nullifiers()
        .map(|nullifier| hex::encode(<[u8; 32]>::from(nullifier)))
        .collect::<Vec<_>>();
    let sapling = transaction
        .sapling_nullifiers()
        .map(|nullifier| hex::encode(<[u8; 32]>::from(nullifier)))
        .collect::<Vec<_>>();

    Ok(json!({
        "version": transaction.version(),
        "transparentOutpoints": [],
        "sprout": sprout,
        "sapling": sapling,
        "orchard": [],
        "ironwood": [],
    }))
}
