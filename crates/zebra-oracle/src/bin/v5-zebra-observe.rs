//! Observe a bounded V5 transaction interval through Zebra's production transaction codec.
//!
//! Stdin is one UTF-8 JSON array. Each request has exactly
//! `{"id": string, "bytes": lowercase-hex, "start": u64, "limit": u64,
//! "mode": "prefix"|"exact"}`. `start` and `limit` are absolute byte offsets
//! into `bytes`; the selected interval is `[start, limit)`. The observer never
//! accepts expected transaction bytes, identities, or authorization digests.
//!
//! A successful entry is exactly
//! `{"id", "status":"ok", "start", "limit", "stop", "serialized", "fields"}`.
//! `stop` is the absolute endpoint consumed by
//! `Transaction::zcash_deserialize`; `serialized` is the lowercase wire hex
//! produced by `Transaction::zcash_serialize`. `fields` is exactly:
//!
//! ```text
//! {
//!   versionWord: u32, groupId: u32, branchId: u32, lockTime: u32,
//!   expiryHeight: u32,
//!   transparentInputs: [wire-hex],
//!   transparentOutputs: [{ value: i64, scriptPubKey: wire-hex }],
//!   sapling: null | {
//!     valueBalance: i64,
//!     spends: [{ nullifier: wire-hex, anchor: wire-hex }],
//!     outputs: [cmu-wire-hex]
//!   },
//!   orchard: null | {
//!     flags: u8, valueBalance: i64, anchor: wire-hex, proofLength: usize,
//!     actions: [{ nullifier: wire-hex, cmx: wire-hex }]
//!   }
//! }
//! ```
//!
//! A refusal is exactly
//! `{"id", "status":"refused", "start", "limit", "kind", "code"}`;
//! it additionally has `stop` only when the native reader completed and the
//! observer subsequently refused the result. In particular, failed reader
//! calls never manufacture an extent.
//!
//! The bounded operational domain is deliberate. The selected Zebra reader
//! limits one transaction to `block::MAX_BLOCK_BYTES` (2,000,000) and this
//! observer rejects a wider selected interval before constructing its cursor.
//! The locked `zcash_primitives` 0.31 reader also rejects unknown branch IDs,
//! non-canonical CompactSizes, out-of-range money values, invalid Sapling and
//! Orchard field encodings, and invalid Orchard flags. Orchard proof length is
//! checked by the selected bundle version (historical pre-NU6.2 accepts the
//! broader length domain); a successful response reports the retained actual
//! proof length. Zebra additionally checks coinbase script/height encoding and
//! rejects coinbase Sapling spends. This is a typed-reader operational domain,
//! not a claim about the broader source grammar or cryptographic validity.

use std::{
    io::{self, Cursor, Read, Write},
    ops::Deref,
    process::ExitCode,
};

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use zebra_chain::{
    serialization::{SerializationError, ZcashDeserialize, ZcashSerialize},
    transaction::{Transaction, TxVersion},
};

const MAX_REQUEST_JSON_BYTES: usize = 16 * 1024 * 1024;
const MAX_ORIGINAL_BYTES: usize = MAX_REQUEST_JSON_BYTES / 2;
const MAX_INTERVAL_BYTES: usize = zebra_chain::block::MAX_BLOCK_BYTES as usize;
const MAX_ID_UTF8_BYTES: usize = 4096;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    id: String,
    bytes: String,
    start: u64,
    limit: u64,
    mode: Mode,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Mode {
    Prefix,
    Exact,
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
    id: String,
    status: &'static str,
    start: u64,
    limit: u64,
    stop: u64,
    serialized: String,
    fields: Fields,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct RefusedResponse {
    id: String,
    status: &'static str,
    start: u64,
    limit: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    stop: Option<u64>,
    kind: &'static str,
    code: &'static str,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Fields {
    version_word: u32,
    group_id: u32,
    branch_id: u32,
    lock_time: u32,
    expiry_height: u32,
    transparent_inputs: Vec<String>,
    transparent_outputs: Vec<TransparentOutput>,
    sapling: Option<SaplingFields>,
    orchard: Option<OrchardFields>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct TransparentOutput {
    value: i64,
    script_pub_key: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct SaplingFields {
    value_balance: i64,
    spends: Vec<SaplingSpend>,
    outputs: Vec<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct SaplingSpend {
    nullifier: String,
    anchor: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct OrchardFields {
    flags: u8,
    value_balance: i64,
    anchor: String,
    proof_length: usize,
    actions: Vec<OrchardAction>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct OrchardAction {
    nullifier: String,
    cmx: String,
}

struct Observation {
    stop: u64,
    serialized: Vec<u8>,
    fields: Fields,
}

struct Refusal {
    kind: &'static str,
    code: &'static str,
    stop: Option<u64>,
}

impl Refusal {
    const fn new(kind: &'static str, code: &'static str) -> Self {
        Self {
            kind,
            code,
            stop: None,
        }
    }

    const fn with_stop(mut self, stop: u64) -> Self {
        self.stop = Some(stop);
        self
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("V5_ZEBRA_OBSERVE: {error:#}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<()> {
    if std::env::args_os().nth(1).is_some() {
        bail!("usage: v5-zebra-observe < request.json > response.json");
    }

    let input = read_bounded_stdin()?;
    let requests: Vec<Request> =
        serde_json::from_slice(&input).context("request must be a UTF-8 JSON array")?;
    let responses = requests.into_iter().map(observe).collect::<Vec<_>>();

    let stdout = io::stdout();
    let mut stdout = stdout.lock();
    serde_json::to_writer(&mut stdout, &responses).context("encoding response array")?;
    stdout.write_all(b"\n").context("writing response terminator")?;
    stdout.flush().context("flushing response")?;
    Ok(())
}

fn read_bounded_stdin() -> Result<Vec<u8>> {
    let read_limit = MAX_REQUEST_JSON_BYTES
        .checked_add(1)
        .context("request JSON limit overflow")?;
    let mut input = Vec::new();
    io::stdin()
        .lock()
        .take(u64::try_from(read_limit).context("request JSON limit does not fit u64")?)
        .read_to_end(&mut input)
        .context("reading request JSON from stdin")?;
    if input.len() > MAX_REQUEST_JSON_BYTES {
        bail!("request JSON exceeds {MAX_REQUEST_JSON_BYTES}-byte limit");
    }
    Ok(input)
}

fn observe(request: Request) -> Response {
    match observe_inner(&request) {
        Ok(observation) => Response::Ok(OkResponse {
            id: request.id,
            status: "ok",
            start: request.start,
            limit: request.limit,
            stop: observation.stop,
            serialized: hex::encode(observation.serialized),
            fields: observation.fields,
        }),
        Err(refusal) => Response::Refused(RefusedResponse {
            id: request.id,
            status: "refused",
            start: request.start,
            limit: request.limit,
            stop: refusal.stop,
            kind: refusal.kind,
            code: refusal.code,
        }),
    }
}

fn observe_inner(request: &Request) -> std::result::Result<Observation, Refusal> {
    if request.id.len() > MAX_ID_UTF8_BYTES {
        return Err(Refusal::new("request", "id-limit"));
    }

    let source = decode_lower_hex(&request.bytes).map_err(|code| Refusal::new("request", code))?;
    let (start, limit) = validate_interval(request, source.len())?;
    let selected = &source[start..limit];
    let mut reader = Cursor::new(selected);
    let transaction = Transaction::zcash_deserialize(&mut reader).map_err(|error| {
        // No position is returned here: failed reads can have consumed only a
        // partial field, which is not a transaction endpoint.
        classify_native_error(&error)
    })?;

    let consumed = usize::try_from(reader.position())
        .map_err(|_| Refusal::new("operation", "cursor-position"))?;
    let stop = request
        .start
        .checked_add(u64::try_from(consumed).map_err(|_| Refusal::new("operation", "cursor-position"))?)
        .ok_or_else(|| Refusal::new("operation", "cursor-position"))?;

    if transaction.tx_version() != TxVersion::V5 {
        return Err(Refusal::new("format", "not-v5").with_stop(stop));
    }

    if matches!(&request.mode, Mode::Exact) && consumed != selected.len() {
        return Err(Refusal::new("trailing", "bytes-remaining").with_stop(stop));
    }

    let serialized = transaction
        .zcash_serialize_to_vec()
        .map_err(|_| Refusal::new("operation", "serialization").with_stop(stop))?;

    let fields = project_fields(&transaction).map_err(|refusal| Refusal {
        stop: Some(stop),
        ..refusal
    })?;

    Ok(Observation {
        stop,
        serialized,
        fields,
    })
}

fn validate_interval(
    request: &Request,
    source_len: usize,
) -> std::result::Result<(usize, usize), Refusal> {
    let start = usize::try_from(request.start).map_err(|_| Refusal::new("interval", "range"))?;
    let limit = usize::try_from(request.limit).map_err(|_| Refusal::new("interval", "range"))?;
    if start > limit {
        return Err(Refusal::new("interval", "reversed"));
    }
    if limit > source_len {
        return Err(Refusal::new("interval", "out-of-bounds"));
    }
    if limit - start > MAX_INTERVAL_BYTES {
        return Err(Refusal::new("interval", "operational-limit"));
    }
    Ok((start, limit))
}

fn project_fields(transaction: &Transaction) -> std::result::Result<Fields, Refusal> {
    let data = transaction.deref();

    let transparent_inputs = transaction
        .inputs()
        .into_iter()
        .map(|input| {
            input
                .zcash_serialize_to_vec()
                .map(hex::encode)
                .map_err(|_| Refusal::new("operation", "transparent-input-serialization"))
        })
        .collect::<std::result::Result<Vec<_>, _>>()?;

    let transparent_outputs = transaction
        .outputs()
        .into_iter()
        .map(|output| TransparentOutput {
            value: output.value().zatoshis(),
            script_pub_key: hex::encode(output.lock_script.as_raw_bytes()),
        })
        .collect();

    let sapling = data.sapling_bundle().map(|bundle| SaplingFields {
        value_balance: i64::from(*bundle.value_balance()),
        spends: bundle
            .shielded_spends()
            .iter()
            .map(|spend| SaplingSpend {
                nullifier: hex::encode(spend.nullifier().0),
                anchor: hex::encode(spend.anchor().to_bytes()),
            })
            .collect(),
        outputs: bundle
            .shielded_outputs()
            .iter()
            .map(|output| hex::encode(output.cmu().to_bytes()))
            .collect(),
    });

    let orchard = data.orchard_bundle().map(|bundle| OrchardFields {
        // `flag_byte` re-encodes the bundle's retained Flags value under the
        // same selected bundle version that the native reader used.
        flags: bundle.flag_byte(),
        value_balance: i64::from(*bundle.value_balance()),
        anchor: hex::encode(bundle.anchor().to_bytes()),
        proof_length: bundle.authorization().proof().as_ref().len(),
        actions: bundle
            .actions()
            .iter()
            .map(|action| OrchardAction {
                nullifier: hex::encode(action.nullifier().to_bytes()),
                cmx: hex::encode(action.cmx().to_bytes()),
            })
            .collect(),
    });

    Ok(Fields {
        version_word: data.version().header(),
        group_id: data.version().version_group_id(),
        branch_id: u32::from(data.consensus_branch_id()),
        lock_time: data.lock_time(),
        expiry_height: u32::from(data.expiry_height()),
        transparent_inputs,
        transparent_outputs,
        sapling,
        orchard,
    })
}

fn decode_lower_hex(value: &str) -> std::result::Result<Vec<u8>, &'static str> {
    if !value.is_ascii() {
        return Err("hex-ascii");
    }
    if value.len() % 2 != 0 {
        return Err("hex-even-length");
    }
    if value.bytes().any(|byte| byte.is_ascii_uppercase()) {
        return Err("hex-lowercase");
    }
    if !is_lower_hex(value) {
        return Err("hex");
    }
    if value.len() / 2 > MAX_ORIGINAL_BYTES {
        return Err("bytes-limit");
    }
    hex::decode(value).map_err(|_| "hex")
}

fn is_lower_hex(value: &str) -> bool {
    value
        .bytes()
        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

fn classify_native_error(error: &SerializationError) -> Refusal {
    match error {
        SerializationError::Io(io_error) => {
            if io_error.kind() == io::ErrorKind::UnexpectedEof {
                Refusal::new("native", "truncated")
            } else {
                classify_native_diagnostic(&io_error.to_string())
            }
        }
        SerializationError::Parse("coinbase transaction must not have Sapling spends") => {
            Refusal::new("native", "coinbase-sapling-spends")
        }
        SerializationError::Parse(message) if is_coinbase_diagnostic(message) => {
            Refusal::new("native", "coinbase-encoding")
        }
        SerializationError::BadTransactionBalance | SerializationError::Amount { .. } => {
            Refusal::new("native", "money-range")
        }
        // The remaining variants do not carry a stable transaction-reader
        // diagnosis. Do not turn an arbitrary parser failure into a claim
        // about a particular source rule.
        _ => Refusal::new("native", "rejected"),
    }
}

fn classify_native_diagnostic(diagnostic: &str) -> Refusal {
    match diagnostic {
        "Unknown transaction format" => Refusal::new("native", "unknown-transaction-format"),
        "CompactSize too large" => Refusal::new("native", "compact-size-limit"),
        "non-canonical CompactSize" => Refusal::new("native", "compact-size-noncanonical"),
        "valueBalance out of range" | "value out of range" => {
            Refusal::new("native", "money-range")
        }
        "invalid Orchard flags"
        | "bundle flags are not representable under the bundle's value pool and protocol version" => {
            Refusal::new("native", "orchard-flags")
        }
        "invalid cv"
        | "cmu not in field"
        | "base value not a valid field element"
        | "verification key is invalid"
        | "invalid Pallas point for value commitment"
        | "invalid Pallas point for nullifier"
        | "invalid verification key"
        | "invalid Pallas base for field cmx"
        | "invalid Orchard anchor" => Refusal::new("native", "field-encoding"),
        "Orchard-protocol bundles may not be present in this transaction version under the transaction's consensus branch ID" => {
            Refusal::new("native", "orchard-unsupported-branch")
        }
        _ if diagnostic.starts_with("invalid consensus branch id 0x") => {
            Refusal::new("native", "unknown-branch-id")
        }
        _ if diagnostic.starts_with("Orchard proof has non-canonical length ") => {
            Refusal::new("native", "orchard-proof-length")
        }
        _ => Refusal::new("native", "rejected"),
    }
}

fn is_coinbase_diagnostic(message: &str) -> bool {
    matches!(
        message,
        "Coinbase script is too short"
            | "Coinbase script is too long"
            | "Empty coinbase script"
            | "Coinbase height push truncated"
            | "Invalid coinbase script prefix"
            | "Coinbase script too short"
            | "Non-canonical coinbase height encoding"
            | "Negative coinbase height"
            | "Coinbase height exceeds Height::MAX"
    )
}
