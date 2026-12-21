//! Only supplied, already decoded legacy-check events with mock primitive outcomes.
use serde::Deserialize;
use serde_json::{json, Value};

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Mode {
    Ordinary,
    Undefined,
    Missing,
    Single,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    epoch: String,
    version: u8,
    mode: Mode,
    demand: bool,
    primitive: bool,
}

include!(concat!(env!("OUT_DIR"), "/callback.rs"));

pub(super) fn observe(input: Value) -> anyhow::Result<Value> {
    let event: Input = serde_json::from_value(input)?;
    let epoch = match event.epoch.as_str() {
        "nu5" | "nu6" | "nu61" | "nu62" => 5,
        "nu63" | "nu7" => 6,
        "nu8" if super::NU8 => 7,
        _ => 0,
    };
    if !(5..=epoch).contains(&event.version) {
        return Ok(json!({"status":"precondition", "stage":"format-era"}));
    }
    let (tag, single, missing) = match event.mode {
        Mode::Ordinary => (1, false, false),
        Mode::Undefined => (4, false, false),
        Mode::Missing => (3, true, true),
        Mode::Single => (3, true, false),
    };
    let (mut called, mut verified) = (false, false);
    let outcome = match contract(&event, tag, single, missing, &mut called, &mut verified) {
        Err(()) => "terminal-all-only",
        Ok(true) => "success",
        Ok(false) if !called => "unreached",
        Ok(false) if !verified => "local-no-digest",
        Ok(false) => "local-invalid",
    };
    Ok(json!({"status":"ok", "callback":called, "primitive":verified, "outcome":outcome}))
}
