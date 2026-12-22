//! Source-interval-bound observations of Zebra's production C++ Script route.
//! Each JSONL request contains the complete source, exact transaction interval,
//! occurrence coordinates, selected parent upgrade, and ordered resolved outputs.
//! This binary does not construct or claim to observe signature requests.
use std::{io::{self, BufRead, Cursor, Write}, sync::Arc};
use serde::Deserialize;
use serde_json::{json, Value};
use zebra_chain::{amount::{Amount, NonNegative}, parameters::NetworkUpgrade,
    serialization::{ZcashDeserialize, ZcashSerialize}, transaction::{Transaction, TxVersion}, transparent::{self, Script, Output}};
use zebra_script::CachedFfiTransaction;

#[derive(Deserialize)]
#[serde(rename_all="camelCase", deny_unknown_fields)]
struct PreviousOutput { value: i64, script_pub_key: String }
#[derive(Deserialize)]
#[serde(rename_all="camelCase", deny_unknown_fields)]
struct Request {
    id: String, source_hex: String, start: usize, limit: usize, occurrence: u64,
    input_index: usize, upgrade: String, previous_outputs: Vec<PreviousOutput>,
}
fn unhex(s: &str) -> Result<Vec<u8>, String> {
    let b = hex::decode(s).map_err(|e| e.to_string())?;
    if hex::encode(&b) != s { return Err("non-canonical hex".into()); }
    Ok(b)
}
fn observe(r: &Request) -> Result<Value, String> {
    let source = unhex(&r.source_hex)?;
    if r.start > r.limit || r.limit > source.len() || r.limit - r.start > 2_000_000 {
        return Err("invalid source interval".into());
    }
    let raw = &source[r.start..r.limit];
    let mut cursor = Cursor::new(raw);
    let tx = Transaction::zcash_deserialize(&mut cursor).map_err(|e| e.to_string())?;
    if cursor.position() != raw.len() as u64 || tx.zcash_serialize_to_vec().map_err(|e| e.to_string())? != raw {
        return Err("transaction interval is not exact canonical serialization".into());
    }
    if !matches!(tx.tx_version(), TxVersion::V4 | TxVersion::V5 | TxVersion::V6) {
        return Err("transaction outside Zebra comparison domain".into());
    }
    let (nu, branch) = match r.upgrade.as_str() {
        "nu5" => (NetworkUpgrade::Nu5, 0xc2d6d0b4u32),
        "nu6" => (NetworkUpgrade::Nu6, 0xc8e71055),
        "nu6_1" => (NetworkUpgrade::Nu6_1, 0x4dec4df0),
        "nu6_2" => (NetworkUpgrade::Nu6_2, 0x5437f330),
        "nu6_3" => (NetworkUpgrade::Nu6_3, 0x37a5165b),
        "nu7" => (NetworkUpgrade::Nu7, 0x77190ad9),
        _ => return Err("unsupported parent upgrade".into()),
    };
    // V4 carries no branch field: its first input begins after the group and count.
    // Zebra's deployed V4 overlap here is NU5 through NU6.3, not NU7.
    if tx.tx_version() == TxVersion::V4 {
        if nu == NetworkUpgrade::Nu7 { return Err("V4 retired at NU7".into()); }
    } else if raw.get(8..12) != Some(branch.to_le_bytes().as_slice()) {
        return Err("encoded branch differs from selected parent upgrade".into());
    }
    let inputs = tx.inputs();
    if tx.is_coinbase() || r.previous_outputs.len() != inputs.len() || r.input_index >= inputs.len() {
        return Err("selected input or ordered previous outputs invalid".into());
    }
    let (unlock, sequence) = match &inputs[r.input_index] {
        transparent::Input::PrevOut { unlock_script, sequence, .. } => (hex::encode(unlock_script.as_raw_bytes()), *sequence),
        _ => return Err("coinbase input".into()),
    };
    let lock_time = tx.raw_lock_time();
    let output_count = tx.outputs().len();
    let mut previous = Vec::with_capacity(r.previous_outputs.len());
    for p in &r.previous_outputs {
        let value = Amount::<NonNegative>::try_from(p.value).map_err(|e| e.to_string())?;
        let script = unhex(&p.script_pub_key)?;
        previous.push(Output::new(value, Script::new(&script)));
    }
    let cached = CachedFfiTransaction::new(Arc::new(tx), Arc::new(previous), nu).map_err(|e| e.to_string())?;
    let verdict = cached.is_valid(r.input_index);
    Ok(json!({"id":r.id,"status":"ok","source":{"start":r.start,"stop":r.limit,"wireHex":hex::encode(raw),"occurrence":r.occurrence},
        "inputIndex":r.input_index,"upgrade":r.upgrade,"branch":branch,"unlock":unlock,
        "lockTime":lock_time,"sequence":sequence,"outputCount":output_count,
        "lock":r.previous_outputs[r.input_index].script_pub_key,
        "previousOutputs":r.previous_outputs.iter().map(|p|json!({"value":p.value,"scriptPubKey":p.script_pub_key})).collect::<Vec<_>>(),
        "valid":verdict.is_ok(),"error":verdict.err().map(|e|format!("{e:?}"))}))
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let stdin=io::stdin(); let stdout=io::stdout(); let mut out=stdout.lock();
    for line in stdin.lock().lines() {
        let line=line?;
        let response = match serde_json::from_str::<Request>(&line) {
            Ok(r) => match observe(&r) { Ok(v)=>v, Err(e)=>json!({"id":r.id,"status":"refused","error":e}) },
            Err(e)=>json!({"status":"refused","error":e.to_string()}),
        };
        serde_json::to_writer(&mut out,&response)?; writeln!(out)?; out.flush()?;
    }
    Ok(())
}
