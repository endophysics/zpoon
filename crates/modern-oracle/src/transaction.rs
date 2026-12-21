//! Bounded Zebra transaction codec and identity observations. This is not admission.
//! Context checks below reconstruct the version/epoch and embedded branch rules from
//! zebra-consensus; they do not invoke its private verifier or resolve a height.

use std::io::Cursor;

use anyhow::{ensure, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use zebra_chain::{
    serialization::{ZcashDeserialize, ZcashSerialize},
    transaction::Transaction,
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    source: String,
    start: usize,
    limit: usize,
    exact: bool,
    epoch: Epoch,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Epoch {
    Canopy,
    Nu5,
    Nu6,
    Nu61,
    Nu62,
    Nu63,
    Nu7,
    Nu8,
}

impl Epoch {
    fn context(&self) -> (&'static str, u32, u8) {
        match self {
            Self::Canopy => ("canopy", 0xe9ff75a6, 0),
            Self::Nu5 => ("nu5", 0xc2d6d0b4, 1),
            Self::Nu6 => ("nu6", 0xc8e71055, 2),
            Self::Nu61 => ("nu61", 0x4dec4df0, 3),
            Self::Nu62 => ("nu62", 0x5437f330, 4),
            Self::Nu63 => ("nu63", 0x37a5165b, 5),
            Self::Nu7 => ("nu7", 0x77190ad9, 6),
            Self::Nu8 => ("nu8", 0x42e13092, 7),
        }
    }
}

pub(super) fn observe(input: Value) -> Result<Value> {
    let input: Input = serde_json::from_value(input)?;
    ensure!(
        input.source.len() % 2 == 0
            && input
                .source
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        "source must be lowercase hex"
    );
    let source = hex::decode(&input.source)?;
    ensure!(
        input.start <= input.limit && input.limit <= source.len(),
        "invalid source bounds"
    );
    let mut cursor = Cursor::new(&source[input.start..input.limit]);
    let tx = match Transaction::zcash_deserialize(&mut cursor) {
        Ok(tx) => tx,
        Err(_) => return Ok(json!({"status":"refused", "stage":"codec"})),
    };
    let stop = input.start + cursor.position() as usize;
    if input.exact && stop != input.limit {
        return Ok(json!({"status":"refused", "stage":"trailing", "stop":stop}));
    }
    let version = tx.version();
    if !(5..=7).contains(&version) {
        return Ok(json!({"status":"unsupported", "stage":"version"}));
    }
    let encoded = tx.zcash_serialize_to_vec()?;
    let inputs = tx
        .inputs()
        .iter()
        .map(|x| x.zcash_serialize_to_vec().map(hex::encode))
        .collect::<std::io::Result<Vec<_>>>()?;
    let outputs = tx
        .outputs()
        .iter()
        .map(|x| x.zcash_serialize_to_vec().map(hex::encode))
        .collect::<std::io::Result<Vec<_>>>()?;
    let branch = u32::from_le_bytes(source[input.start + 8..input.start + 12].try_into()?);
    let (epoch, expected_branch, ordinal) = input.epoch.context();
    let observation = json!({
        "source":input.source, "start":input.start, "limit":input.limit, "stop":stop,
        "serialized":hex::encode(encoded), "version":version,
        "group":tx.version_group_id(), "branch":branch,
        "lock_time":tx.raw_lock_time(),
        "expiry_height":tx.expiry_height().map(|height| height.0).unwrap_or(0),
        "inputs":inputs, "outputs":outputs,
        "sapling_spends":tx.sapling_spends_count(), "sapling_outputs":tx.sapling_outputs().count(),
        "sapling_nullifiers":tx.sapling_spends().map(|x| hex::encode(x.nullifier().0)).collect::<Vec<_>>(),
        "sapling_commitments":tx.sapling_outputs().map(|x| hex::encode(x.cmu().to_bytes())).collect::<Vec<_>>(),
        "orchard_actions":tx.orchard_actions().count(), "ironwood_actions":tx.ironwood_actions().count(),
        "orchard_inventory":tx.orchard_actions().map(|x| json!({"nullifier":hex::encode(x.nullifier().to_bytes()),"commitment":hex::encode(x.cmx().to_bytes())})).collect::<Vec<_>>(),
        "ironwood_inventory":tx.ironwood_actions().map(|x| json!({"nullifier":hex::encode(x.nullifier().to_bytes()),"commitment":hex::encode(x.cmx().to_bytes())})).collect::<Vec<_>>(),
        "pq_inputs":tx.pq_inputs().len(), "pq_outputs":tx.pq_output_count(),
        "pq_input_inventory":tx.pq_inputs().iter().map(|x| json!({"hash":hex::encode(x.outpoint.hash.0),"index":x.outpoint.index,"sequence":x.sequence,"script":hex::encode(x.unlock_script.as_raw_bytes())})).collect::<Vec<_>>(),
        "pq_output_inventory":tx.pq_outputs().iter().map(|x| json!({"value":i64::from(x.value),"format":x.lock.format.to_u8(),"scheme":x.lock.scheme.to_u8(),"commitment":hex::encode(x.lock.commitment)})).collect::<Vec<_>>(),
        "txid":hex::encode(tx.hash().0), "auth":hex::encode(tx.auth_digest().expect("V5+ auth digest").0),
        "epoch":epoch, "expected_branch":expected_branch, "admission":"not_checked"
    });
    let minimum = match version {
        5 => 1,
        6 => 5,
        7 => 7,
        _ => unreachable!(),
    };
    let stage = if ordinal < minimum {
        Some("context_version")
    } else if branch != expected_branch {
        Some("context_branch")
    } else {
        None
    };
    Ok(match stage {
        Some(stage) => json!({"status":"refused", "stage":stage, "observation":observation}),
        None => json!({"status":"ok", "observation":observation}),
    })
}
