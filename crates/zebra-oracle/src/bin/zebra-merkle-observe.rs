//! Observe Zebra's pinned transaction Merkle reduction without applying any
//! duplicate-ID validation policy.
//!
//! Its stdin and stdout are each one JSON object. The request schema is
//! `{"schemaVersion": 1, "ids": [lowercase_32_byte_raw_hex, ...]}`. The
//! `ids` array must be nonempty and remains in supplied order. The process
//! accepts no command-line arguments.

use std::{
    io::{self, Read, Write},
    iter::FromIterator,
    process::ExitCode,
};

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use zebra_chain::{
    block::merkle::Root,
    transaction::Hash as TransactionHash,
};

const SCHEMA_VERSION: u32 = 1;
const MAX_INPUT_JSON_BYTES: usize = 16 * 1024 * 1024;
const ZEBRA_SOURCE_PIN: &str = "534549fe6b4c851b4785515fd03380cbea9e1a23";
const ROOT_SOURCE_LOCATOR: &str =
    "zebra-chain/src/block/merkle.rs:impl FromIterator<transaction::Hash> for Root";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    #[serde(rename = "schemaVersion")]
    schema_version: u32,
    ids: Vec<String>,
}

#[derive(Serialize)]
struct Response {
    #[serde(rename = "schemaVersion")]
    schema_version: u32,
    #[serde(rename = "sourcePin")]
    source_pin: &'static str,
    #[serde(rename = "sourceLocator")]
    source_locator: &'static str,
    #[serde(rename = "leafCount")]
    leaf_count: usize,
    root: RootEncoding,
}

#[derive(Serialize)]
struct RootEncoding {
    #[serde(rename = "wireHex")]
    wire_hex: String,
    #[serde(rename = "displayHex")]
    display_hex: String,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("ZEBRA_MERKLE_OBSERVE: {error:#}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<()> {
    if std::env::args_os().nth(1).is_some() {
        bail!("usage: zebra-merkle-observe < request.json > response.json");
    }

    let input = read_bounded_stdin()?;
    let request: Request = serde_json::from_slice(&input).context("request must be a JSON object")?;
    if request.schema_version != SCHEMA_VERSION {
        bail!(
            "unsupported schemaVersion {}; expected {SCHEMA_VERSION}",
            request.schema_version
        );
    }
    if request.ids.is_empty() {
        bail!("ids must be nonempty; Root::from_iter is not called for an empty input");
    }

    let leaf_count = request.ids.len();
    let hashes = request
        .ids
        .iter()
        .enumerate()
        .map(|(index, id)| parse_raw_id(id).with_context(|| format!("invalid ids[{index}]")))
        .collect::<Result<Vec<_>>>()?;

    // Keep every supplied ID in order. This invokes Zebra's pinned root reducer
    // only; it deliberately does not observe, reject, or deduplicate repeated IDs.
    let root = Root::from_iter(hashes);
    let mut display_bytes = root.0;
    display_bytes.reverse();
    let response = Response {
        schema_version: SCHEMA_VERSION,
        source_pin: ZEBRA_SOURCE_PIN,
        source_locator: ROOT_SOURCE_LOCATOR,
        leaf_count,
        root: RootEncoding {
            wire_hex: hex::encode(root.0),
            display_hex: hex::encode(display_bytes),
        },
    };

    let stdout = io::stdout();
    let mut stdout = stdout.lock();
    serde_json::to_writer(&mut stdout, &response).context("encoding response")?;
    stdout.write_all(b"\n").context("writing response terminator")?;
    stdout.flush().context("flushing response")?;
    Ok(())
}

fn read_bounded_stdin() -> Result<Vec<u8>> {
    let read_limit = MAX_INPUT_JSON_BYTES
        .checked_add(1)
        .context("input JSON limit overflow")?;
    let mut input = Vec::new();
    io::stdin()
        .lock()
        .take(u64::try_from(read_limit).context("input JSON limit does not fit u64")?)
        .read_to_end(&mut input)
        .context("reading request JSON from stdin")?;
    if input.len() > MAX_INPUT_JSON_BYTES {
        bail!("request JSON exceeds {MAX_INPUT_JSON_BYTES}-byte limit");
    }
    Ok(input)
}

fn parse_raw_id(id: &str) -> Result<TransactionHash> {
    if id.len() != 64 || !id.bytes().all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)) {
        bail!("ID must be a 32-byte lowercase hexadecimal string");
    }
    let mut raw = [0; 32];
    hex::decode_to_slice(id, &mut raw).context("decoding validated ID hexadecimal")?;
    Ok(raw.into())
}
