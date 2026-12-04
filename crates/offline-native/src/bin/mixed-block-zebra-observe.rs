//! Observe source-bound V1–V5 block commitments through pinned Zebra production APIs.
//!
//! Stdin and stdout are JSON Lines. Each input must be exactly:
//! ```text
//! {"id": string, "job": u64, "sourceHex": lowercase-hex,
//!  "start": u64, "limit": u64, "parentHistoryRoot": null | lowercase-hex-32}
//! ```
//! `start` and `limit` are absolute byte offsets in `sourceHex`; the selected
//! interval is `[start, limit)`. The observer parses exactly that interval with
//! Zebra's block reader and requires Zebra's serialization to reproduce it
//! byte-for-byte before producing an observation.
//!
//! Successful observations are exactly:
//! ```text
//! {"request": <unchanged request>, "provider": "zebra-production", "status": "ok",
//!  "block": <Historical Protocol block DTO>, "transactionRoot": <display hash>,
//!  "authorizationRoot": <display hash>, "combined": <display hash | null>}
//! ```
//! `block` is the complete DTO accepted by
//! `Zcash.Runtime.Historical.Protocol.decodeBlockProjection`. `transactionRoot`
//! comes from Zebra's `block::merkle::Root` collector and `authorizationRoot`
//! from `Block::auth_data_root`; this observer does not create a replacement
//! Merkle implementation or report a mutation observation. `combined` is null
//! when no parent history root was supplied; otherwise it is Zebra's
//! `ChainHistoryBlockTxAuthCommitmentHash::from_commitments` result.
//!
//! Refusal kinds and codes:
//! - `observer-precondition`: `source-hex`, `source-range`,
//!   `parent-history-root`, or `job-range`;
//! - `resource`: `id-length`, `source-length`, or `selected-length`;
//! - `typed-reader`: `truncated`, `coinbase-sapling-spends`, `money-range`,
//!   `rejected`, `cursor-position`, `empty-transactions`, or `unsupported-v6`;
//! - `source-fidelity`: `trailing-bytes`, `serialization`,
//!   `serialization-normalized`, or `historical-projection`.
//!
//! This is only a typed parsing and primitive-observation boundary. It does not
//! establish deployment selection, header equality, Equihash, ancestry,
//! history-tree fidelity, transaction admission, or full block admission.

use std::{
    convert::TryFrom,
    io::{self, BufRead, BufReader, Read, Write},
    process::ExitCode,
};

use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
use zebra_chain::{
    block::{
        merkle::Root as TransactionMerkleRoot, Block, ChainHistoryBlockTxAuthCommitmentHash,
        ChainHistoryMmrRootHash,
    },
    serialization::{SerializationError, ZcashDeserialize, ZcashSerialize},
    transaction::TxVersion,
};

const MAX_REQUEST_LINE_BYTES: usize = 16 * 1024 * 1024;
const MAX_SOURCE_BYTES: usize = 8 * 1024 * 1024;
const MAX_BLOCK_BYTES: usize = zebra_chain::block::MAX_BLOCK_BYTES as usize;
const MAX_ID_UTF8_BYTES: usize = 4096;
const MAX_JOB: u64 = u32::MAX as u64;

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Request {
    id: String,
    job: u64,
    source_hex: String,
    start: u64,
    limit: u64,
    parent_history_root: Option<String>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct RequestWire {
    id: String,
    job: u64,
    source_hex: String,
    start: u64,
    limit: u64,
    parent_history_root: Value,
}

impl<'de> Deserialize<'de> for Request {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let wire = RequestWire::deserialize(deserializer)?;
        let parent_history_root = match wire.parent_history_root {
            Value::Null => None,
            Value::String(value) => Some(value),
            _ => {
                return Err(<D::Error as serde::de::Error>::custom(
                    "parentHistoryRoot must be null or a string",
                ));
            }
        };
        Ok(Self {
            id: wire.id,
            job: wire.job,
            source_hex: wire.source_hex,
            start: wire.start,
            limit: wire.limit,
            parent_history_root,
        })
    }
}

#[derive(Serialize)]
#[serde(untagged)]
enum Response {
    Ok(OkResponse),
    Refused(RefusedResponse),
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct OkResponse {
    request: Request,
    provider: &'static str,
    status: &'static str,
    block: Value,
    transaction_root: String,
    authorization_root: String,
    combined: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct RefusedResponse {
    request: Request,
    provider: &'static str,
    status: &'static str,
    kind: &'static str,
    code: &'static str,
}

struct ParsedBlock {
    block: Block,
    source: Vec<u8>,
    start: usize,
    limit: usize,
}

impl ParsedBlock {
    fn selected(&self) -> &[u8] {
        &self.source[self.start..self.limit]
    }
}

struct Refusal {
    kind: &'static str,
    code: &'static str,
}

impl Refusal {
    const fn new(kind: &'static str, code: &'static str) -> Self {
        Self { kind, code }
    }
}

enum HexError {
    Invalid,
    Limit,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("MIXED_BLOCK_ZEBRA_OBSERVE: {error}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<(), String> {
    if std::env::args_os().nth(1).is_some() {
        return Err("usage: mixed-block-zebra-observe < requests.jsonl > responses.jsonl".into());
    }

    let stdin = io::stdin();
    let mut input = BufReader::new(stdin.lock());
    let stdout = io::stdout();
    let mut output = io::BufWriter::new(stdout.lock());
    let mut line = Vec::new();

    while read_request_line(&mut input, &mut line)? {
        if line.iter().all(|byte| byte.is_ascii_whitespace()) {
            continue;
        }
        let request: Request = serde_json::from_slice(&line)
            .map_err(|error| format!("each request line must be one strict JSON request: {error}"))?;
        let response = observe(request);
        serde_json::to_writer(&mut output, &response)
            .map_err(|error| format!("encoding JSON response: {error}"))?;
        output
            .write_all(b"\n")
            .map_err(|error| format!("writing response terminator: {error}"))?;
        output
            .flush()
            .map_err(|error| format!("flushing response: {error}"))?;
    }

    Ok(())
}

fn read_request_line(reader: &mut impl BufRead, line: &mut Vec<u8>) -> Result<bool, String> {
    line.clear();
    let limit = u64::try_from(
        MAX_REQUEST_LINE_BYTES
            .checked_add(1)
            .ok_or("request-line limit overflow")?,
    )
    .map_err(|_| "request-line limit does not fit u64")?;
    let read = reader
        .by_ref()
        .take(limit)
        .read_until(b'\n', line)
        .map_err(|error| format!("reading JSON request line: {error}"))?;
    if read == 0 {
        return Ok(false);
    }
    if line.len() > MAX_REQUEST_LINE_BYTES {
        return Err(format!(
            "JSON request line exceeds {MAX_REQUEST_LINE_BYTES}-byte limit"
        ));
    }
    Ok(true)
}

fn observe(request: Request) -> Response {
    match observe_inner(&request) {
        Ok((block, transaction_root, authorization_root, combined)) => Response::Ok(OkResponse {
            request,
            provider: "zebra-production",
            status: "ok",
            block,
            transaction_root,
            authorization_root,
            combined,
        }),
        Err(refusal) => Response::Refused(RefusedResponse {
            request,
            provider: "zebra-production",
            status: "refused",
            kind: refusal.kind,
            code: refusal.code,
        }),
    }
}

fn observe_inner(
    request: &Request,
) -> Result<(Value, String, String, Option<String>), Refusal> {
    if request.id.len() > MAX_ID_UTF8_BYTES {
        return Err(Refusal::new("resource", "id-length"));
    }
    if request.job > MAX_JOB {
        return Err(Refusal::new("observer-precondition", "job-range"));
    }

    let parent_history_root = parse_parent_history_root(request.parent_history_root.as_deref())?;
    let parsed = parse_exact_block(request)?;
    if parsed.block.transactions.is_empty() {
        return Err(Refusal::new("typed-reader", "empty-transactions"));
    }
    if parsed
        .block
        .transactions
        .iter()
        .any(|transaction| transaction.tx_version() == TxVersion::V6)
    {
        return Err(Refusal::new("typed-reader", "unsupported-v6"));
    }

    let transaction_root: TransactionMerkleRoot = parsed
        .block
        .transactions
        .iter()
        .map(|transaction| transaction.hash())
        .collect();
    let authorization_root = parsed.block.auth_data_root();
    let combined = parent_history_root.map(|parent_history_root| {
        let commitment: [u8; 32] =
            ChainHistoryBlockTxAuthCommitmentHash::from_commitments(&parent_history_root, &authorization_root)
                .into();
        display_hash(commitment)
    });
    let block = offline_native::project_historical_block(parsed.selected(), &parsed.block)
        .map_err(|_| Refusal::new("source-fidelity", "historical-projection"))?;

    Ok((
        block,
        display_hash(transaction_root.0),
        display_hash(authorization_root.into()),
        combined,
    ))
}

fn parse_parent_history_root(
    value: Option<&str>,
) -> Result<Option<ChainHistoryMmrRootHash>, Refusal> {
    let Some(value) = value else {
        return Ok(None);
    };
    let bytes = decode_lower_hex(value, 32)
        .map_err(|_| Refusal::new("observer-precondition", "parent-history-root"))?;
    if bytes.len() != 32 {
        return Err(Refusal::new("observer-precondition", "parent-history-root"));
    }
    let mut raw = [0; 32];
    raw.copy_from_slice(&bytes);
    raw.reverse();
    Ok(Some(raw.into()))
}

fn parse_exact_block(request: &Request) -> Result<ParsedBlock, Refusal> {
    let source = decode_lower_hex(&request.source_hex, MAX_SOURCE_BYTES).map_err(|error| match error {
        HexError::Invalid => Refusal::new("observer-precondition", "source-hex"),
        HexError::Limit => Refusal::new("resource", "source-length"),
    })?;
    let (start, limit) = bounded_interval(request, source.len())?;
    let selected = &source[start..limit];
    let mut reader = io::Cursor::new(selected);
    let block = Block::zcash_deserialize(&mut reader).map_err(classify_reader_error)?;
    let consumed = usize::try_from(reader.position())
        .map_err(|_| Refusal::new("typed-reader", "cursor-position"))?;
    if consumed != selected.len() {
        return Err(Refusal::new("source-fidelity", "trailing-bytes"));
    }

    let mut serialized = Vec::with_capacity(selected.len());
    block
        .zcash_serialize(&mut serialized)
        .map_err(|_| Refusal::new("source-fidelity", "serialization"))?;
    if serialized != selected {
        return Err(Refusal::new("source-fidelity", "serialization-normalized"));
    }

    Ok(ParsedBlock {
        block,
        source,
        start,
        limit,
    })
}

fn bounded_interval(request: &Request, source_length: usize) -> Result<(usize, usize), Refusal> {
    let start = usize::try_from(request.start)
        .map_err(|_| Refusal::new("observer-precondition", "source-range"))?;
    let limit = usize::try_from(request.limit)
        .map_err(|_| Refusal::new("observer-precondition", "source-range"))?;
    if start > limit || limit > source_length {
        return Err(Refusal::new("observer-precondition", "source-range"));
    }
    if limit - start > MAX_BLOCK_BYTES {
        return Err(Refusal::new("resource", "selected-length"));
    }
    Ok((start, limit))
}

fn decode_lower_hex(value: &str, maximum: usize) -> Result<Vec<u8>, HexError> {
    if !value.is_ascii()
        || value.len() % 2 != 0
        || value.bytes().any(|byte| byte.is_ascii_uppercase())
        || !value
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    {
        return Err(HexError::Invalid);
    }
    if value.len() / 2 > maximum {
        return Err(HexError::Limit);
    }
    hex::decode(value).map_err(|_| HexError::Invalid)
}

fn classify_reader_error(error: SerializationError) -> Refusal {
    match error {
        SerializationError::Io(io_error) if io_error.kind() == io::ErrorKind::UnexpectedEof => {
            Refusal::new("typed-reader", "truncated")
        }
        SerializationError::Parse("coinbase transaction must not have Sapling spends") => {
            Refusal::new("typed-reader", "coinbase-sapling-spends")
        }
        SerializationError::BadTransactionBalance | SerializationError::Amount { .. } => {
            Refusal::new("typed-reader", "money-range")
        }
        _ => Refusal::new("typed-reader", "rejected"),
    }
}

fn display_hash(mut bytes: [u8; 32]) -> String {
    bytes.reverse();
    hex::encode(bytes)
}
