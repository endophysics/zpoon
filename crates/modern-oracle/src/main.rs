//! Standalone component observations, not node admission. No implicit backend selection.
use std::io::{self, BufRead, Read, Write};

use anyhow::{bail, ensure, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

mod callback;
mod cut;
mod difficulty;
mod economics;
mod history;
mod shielded;
mod state;
mod transaction;
mod transparent;

const NU8: bool = true;
const LIMIT: u64 = 32 * 1024 * 1024;
const DECISION: &[u8] = include_bytes!("../../../decisions/modern-conformance.json");

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    id: String,
    op: String,
    input: Value,
}

fn discover() -> Result<Value> {
    let source: Value = serde_json::from_slice(DECISION)?;
    Ok(json!({
        "protocol": "zpoon.modern.v1",
        "backend": "zebra",
        "revision": source["zebra"]["revision"],
        "decisionSha256": hex::encode(Sha256::digest(DECISION)),
        "lockSha256": hex::encode(Sha256::digest(include_bytes!("../Cargo.lock"))),
        "operations": ["callback", "cut", "difficulty", "economics", "history", "shielded", "state", "transaction", "transparent"],
    }))
}

fn main() -> Result<()> {
    ensure!(std::env::args_os().count() == 1, "unexpected argument");
    let mut reader = io::stdin().lock();
    let mut out = io::BufWriter::new(io::stdout().lock());
    let mut buf = Vec::new();
    let mut started = false;
    loop {
        buf.clear();
        if reader
            .by_ref()
            .take(LIMIT + 1)
            .read_until(b'\n', &mut buf)?
            == 0
        {
            ensure!(started, "missing capability request");
            return Ok(());
        }
        ensure!(
            buf.len() as u64 <= LIMIT && buf.ends_with(b"\n"),
            "bad frame"
        );
        let Request { id, op, input } = serde_json::from_slice(&buf)?;
        ensure!(
            !id.is_empty() && id.len() <= 4096 && input.is_object(),
            "bad request"
        );
        let result = if !started {
            ensure!(op == "discover" && input == json!({}), "discover first");
            started = true;
            discover()?
        } else {
            match op.as_str() {
                "callback" => callback::observe(input)?,
                "cut" => cut::observe(input)?,
                "difficulty" => difficulty::observe(input)?,
                "economics" => economics::observe(input)?,
                "history" => history::observe(input)?,
                "shielded" => shielded::observe(input)?,
                "state" => state::observe(input)?,
                "transaction" => transaction::observe(input)?,
                "transparent" => transparent::observe(input)?,
                _ => bail!("unadvertised operation"),
            }
        };
        serde_json::to_writer(&mut out, &json!({"id":id,"op":op,"result":result}))?;
        out.write_all(b"\n")?;
        out.flush()?;
    }
}
