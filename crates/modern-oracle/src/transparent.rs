//! Scoped transparent script observations using Zebra's cached production verifier.
//! The public API exposes the cached sighasher, not signature-check callbacks or the
//! interpreter's execution trace. A returned message is the requested input's V7
//! candidate message, not an instrumented record of a reached signature check.
use std::{io::Cursor, sync::Arc};

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use zebra_chain::{
    parameters::NetworkUpgrade,
    serialization::ZcashDeserialize,
    transaction::{self, HashType, Transaction},
    transparent::{self, PqFormat, PqLock, PqOutput, PqScheme},
};
use zebra_script::{CachedFfiTransaction, Error as ScriptError};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    source: String,
    legacy: Vec<LegacyCoin>,
    pq: Vec<PqCoin>,
    role: Role,
    index: usize,
    hash_type: Option<u8>,
}
#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Role {
    Legacy,
    Pq,
    Shielded,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct LegacyCoin {
    hash: String,
    index: u32,
    value: u64,
    script: String,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct PqCoin {
    hash: String,
    index: u32,
    value: u64,
    format: u8,
    scheme: u8,
    commitment: String,
}

fn bytes32(s: &str) -> Result<[u8; 32]> {
    hex::decode(s)?
        .try_into()
        .map_err(|_| anyhow::anyhow!("expected 32-byte hex"))
}

pub(super) fn observe(input: Value) -> Result<Value> {
    let r: Request = serde_json::from_value(input)?;
    let raw = hex::decode(&r.source).context("source hex")?;
    let mut cursor = Cursor::new(raw.as_slice());
    let tx = match Transaction::zcash_deserialize(&mut cursor) {
        Ok(tx) if cursor.position() == raw.len() as u64 => tx,
        _ => return Ok(json!({"status":"refused", "stage":"codec"})),
    };
    if !tx.is_overwintered()
        || tx.version() != 7
        || tx.network_upgrade() != Some(NetworkUpgrade::Nu8)
    {
        return Ok(json!({"status":"unsupported", "stage":"format_or_branch"}));
    }
    if matches!(r.role, Role::Shielded) {
        return Ok(json!({"status":"unsupported", "stage":"role"}));
    }
    match r.role {
        Role::Legacy if r.hash_type != Some(1) => {
            return Ok(json!({"status":"unsupported", "stage":"hash_type"}))
        }
        Role::Pq if r.hash_type.is_some() => {
            return Ok(json!({"status":"unsupported", "stage":"hash_type"}))
        }
        _ => {}
    }
    let bundle = match tx.transparent_bundle() {
        Some(bundle) if !tx.is_coinbase() => bundle,
        _ => return Ok(json!({"status":"precondition", "stage":"transparent_inputs"})),
    };
    if bundle.vin().len() != r.legacy.len() || bundle.pq_inputs().len() != r.pq.len() {
        return Ok(json!({"status":"precondition", "stage":"coin_cardinality"}));
    }
    let mut legacy = Vec::with_capacity(r.legacy.len());
    for (coin, input) in r.legacy.iter().zip(bundle.vin()) {
        let hash = bytes32(&coin.hash)?;
        let script = hex::decode(&coin.script)?;
        if input.prevout().hash() != &hash || input.prevout().n() != coin.index {
            return Ok(json!({"status":"precondition", "stage":"coin_association"}));
        }
        legacy.push(transparent::Output::new(
            coin.value.try_into().context("legacy amount")?,
            transparent::Script::new(&script),
        ));
    }
    let mut pq = Vec::with_capacity(r.pq.len());
    for (coin, input) in r.pq.iter().zip(bundle.pq_inputs()) {
        let hash = bytes32(&coin.hash)?;
        let commitment = bytes32(&coin.commitment)?;
        if input.prevout().hash() != &hash || input.prevout().n() != coin.index {
            return Ok(json!({"status":"precondition", "stage":"coin_association"}));
        }
        let lock = PqLock {
            format: PqFormat::from_u8(coin.format),
            scheme: PqScheme::from_u8(coin.scheme),
            commitment,
        };
        pq.push((
            transparent::OutPoint {
                hash: transaction::Hash(hash),
                index: coin.index,
            },
            PqOutput::new(coin.value.try_into().context("pq amount")?, lock),
        ));
    }
    let role = match r.role {
        Role::Legacy => "legacy",
        Role::Pq => "pq",
        Role::Shielded => unreachable!(),
    };
    if (role == "legacy" && r.index >= legacy.len()) || (role == "pq" && r.index >= pq.len()) {
        return Ok(json!({"status":"precondition", "stage":"site_index"}));
    }
    let script = if role == "legacy" {
        hex::decode(&r.legacy[r.index].script)?
    } else {
        Vec::new()
    };
    let cached = CachedFfiTransaction::new(
        Arc::new(tx),
        Arc::new(legacy),
        Arc::new(pq),
        NetworkUpgrade::Nu8,
    )
    .context("cached transaction preparation")?;
    let (digest, result) = if role == "legacy" {
        (
            cached
                .sighasher()
                .sighash(HashType::ALL, Some((r.index, script)))
                .0,
            cached.is_valid(r.index),
        )
    } else {
        (
            cached
                .sighasher()
                .v7_pq_input_sighash(r.index)
                .context("missing V7 PQ sighash")?
                .0,
            cached.is_valid_pq(r.index),
        )
    };
    let verified = match result {
        Ok(()) => true,
        Err(
            ScriptError::ScriptInvalid
            | ScriptError::Interpreter { .. }
            | ScriptError::Pq(_)
            | ScriptError::PqCommitmentMismatch
            | ScriptError::PqLockUndefined
            | ScriptError::SighashTypeNotAll,
        ) => false,
        Err(e) => bail!("unexpected verifier failure: {e}"),
    };
    Ok(
        json!({"status":"ok", "source":r.source, "legacy":r.legacy, "pq":r.pq,
        "role":role, "index":r.index, "hash_type":r.hash_type,
        "candidate_message":hex::encode(digest), "verified":verified}),
    )
}
