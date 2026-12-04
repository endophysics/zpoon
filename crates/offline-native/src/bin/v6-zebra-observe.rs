//! Observe bounded V6 transaction intervals through Zebra's production transaction codec.
//!
//! Stdin is one UTF-8 JSON array. Each request must be exactly
//! `{"id": string, "mode": "prefix"|"exact", "bytes": lowercase-hex,
//! "start": u64, "limit": u64}`. Offsets are absolute in `bytes`; only the
//! selected `[start, limit)` interval is passed to Zebra. The observer accepts
//! neither expected field data nor digests.
//!
//! Successful entries are exactly
//! `{"id","status":"ok","start","limit","stop","serialized","fields"}`.
//! `stop` is the consumed absolute endpoint. `serialized` is the complete
//! `Transaction::zcash_serialize_to_vec` result, and therefore the production
//! byte-retention evidence for opaque fields not exposed by `fields`.
//!
//! Reader failures never report `stop`; post-reader format, exact-trailing, and
//! serialization failures do. This is a typed-codec observation only: it does
//! not prove transaction admission, cryptographic validity, or parser fidelity
//! beyond the selected production implementation.

use std::{
    io::{self, Cursor, Read, Write},
    ops::Deref,
    process::ExitCode,
};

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
    mode: Mode,
    bytes: String,
    start: u64,
    limit: u64,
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

/// The byte-derived native projection intentionally has the established V5
/// spellings, with a second independently projected Orchard-protocol bundle.
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Fields {
    version_word: u32,
    group_id: u32,
    branch_id: u32,
    lock_time: u32,
    expiry_height: u32,
    inputs: Vec<String>,
    outputs: Vec<TransparentOutput>,
    sapling: Option<SaplingFields>,
    orchard: Option<ActionBundleFields>,
    ironwood: Option<ActionBundleFields>,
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
struct ActionBundleFields {
    flags: u8,
    value_balance: i64,
    anchor: String,
    proof_length: usize,
    actions: Vec<Action>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Action {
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
            eprintln!("V6_ZEBRA_OBSERVE: {error}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<(), String> {
    if std::env::args_os().nth(1).is_some() {
        return Err("usage: v6-zebra-observe < request.json > response.json".into());
    }

    let input = read_bounded_stdin()?;
    let requests: Vec<Request> =
        serde_json::from_slice(&input).map_err(|error| format!("request must be a UTF-8 JSON array: {error}"))?;
    let responses = requests.into_iter().map(observe).collect::<Vec<_>>();

    let stdout = io::stdout();
    let mut stdout = stdout.lock();
    serde_json::to_writer(&mut stdout, &responses).map_err(|error| format!("encoding response array: {error}"))?;
    stdout
        .write_all(b"\n")
        .map_err(|error| format!("writing response terminator: {error}"))?;
    stdout.flush().map_err(|error| format!("flushing response: {error}"))
}

fn read_bounded_stdin() -> Result<Vec<u8>, String> {
    let read_limit = MAX_REQUEST_JSON_BYTES
        .checked_add(1)
        .ok_or("request JSON limit overflow")?;
    let mut input = Vec::new();
    io::stdin()
        .lock()
        .take(u64::try_from(read_limit).map_err(|_| "request JSON limit does not fit u64")?)
        .read_to_end(&mut input)
        .map_err(|error| format!("reading request JSON from stdin: {error}"))?;
    if input.len() > MAX_REQUEST_JSON_BYTES {
        return Err(format!("request JSON exceeds {MAX_REQUEST_JSON_BYTES}-byte limit"));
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

fn observe_inner(request: &Request) -> Result<Observation, Refusal> {
    if request.id.len() > MAX_ID_UTF8_BYTES {
        return Err(Refusal::new("request", "id-limit"));
    }

    let source = decode_lower_hex(&request.bytes).map_err(|code| Refusal::new("request", code))?;
    let (start, limit) = validate_interval(request, source.len())?;
    let selected = &source[start..limit];
    let mut reader = Cursor::new(selected);
    let transaction = Transaction::zcash_deserialize(&mut reader).map_err(|error| {
        // A failed reader call may have stopped in the middle of a field, not at
        // a trustworthy transaction boundary.
        classify_native_error(&error)
    })?;

    let consumed = usize::try_from(reader.position()).map_err(|_| Refusal::new("operation", "cursor-position"))?;
    let stop = request
        .start
        .checked_add(u64::try_from(consumed).map_err(|_| Refusal::new("operation", "cursor-position"))?)
        .ok_or_else(|| Refusal::new("operation", "cursor-position"))?;

    if transaction.tx_version() != TxVersion::V6 {
        return Err(Refusal::new("format", "not-v6").with_stop(stop));
    }

    if matches!(request.mode, Mode::Exact) && consumed != selected.len() {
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

fn validate_interval(request: &Request, source_len: usize) -> Result<(usize, usize), Refusal> {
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

fn project_fields(transaction: &Transaction) -> Result<Fields, Refusal> {
    let data = transaction.deref();
    let inputs = transaction
        .inputs()
        .into_iter()
        .map(|input| {
            input
                .zcash_serialize_to_vec()
                .map(hex::encode)
                .map_err(|_| Refusal::new("operation", "transparent-input-serialization"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let outputs = transaction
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

    let project_bundle = |bundle: &orchard::Bundle<
        orchard::bundle::Authorized,
        zcash_protocol::value::ZatBalance,
    >| ActionBundleFields {
        flags: bundle.flag_byte(),
        value_balance: i64::from(*bundle.value_balance()),
        anchor: hex::encode(bundle.anchor().to_bytes()),
        proof_length: bundle.authorization().proof().as_ref().len(),
        actions: bundle
            .actions()
            .iter()
            .map(|action| Action {
                nullifier: hex::encode(action.nullifier().to_bytes()),
                cmx: hex::encode(action.cmx().to_bytes()),
            })
            .collect(),
    };

    Ok(Fields {
        version_word: data.version().header(),
        group_id: data.version().version_group_id(),
        branch_id: u32::from(data.consensus_branch_id()),
        lock_time: data.lock_time(),
        expiry_height: u32::from(data.expiry_height()),
        inputs,
        outputs,
        sapling,
        orchard: data.orchard_bundle().map(project_bundle),
        ironwood: data.ironwood_bundle().map(project_bundle),
    })
}

fn decode_lower_hex(value: &str) -> Result<Vec<u8>, &'static str> {
    if !value.is_ascii() {
        return Err("hex-ascii");
    }
    if value.len() % 2 != 0 {
        return Err("hex-even-length");
    }
    if value.bytes().any(|byte| byte.is_ascii_uppercase()) {
        return Err("hex-lowercase");
    }
    if !value
        .bytes()
        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    {
        return Err("hex");
    }
    if value.len() / 2 > MAX_ORIGINAL_BYTES {
        return Err("bytes-limit");
    }
    hex::decode(value).map_err(|_| "hex")
}

fn classify_native_error(error: &SerializationError) -> Refusal {
    match error {
        SerializationError::Io(io_error) if io_error.kind() == io::ErrorKind::UnexpectedEof => {
            Refusal::new("native", "truncated")
        }
        SerializationError::Io(io_error) => classify_native_diagnostic(&io_error.to_string()),
        SerializationError::Parse("coinbase transaction must not have Sapling spends") => {
            Refusal::new("native", "coinbase-sapling-spends")
        }
        SerializationError::Parse("v6 transaction must have a NU6.3 or later consensus branch ID") => {
            Refusal::new("native", "v6-unsupported-branch")
        }
        SerializationError::Parse(message) if is_coinbase_diagnostic(message) => {
            Refusal::new("native", "coinbase-encoding")
        }
        SerializationError::BadTransactionBalance | SerializationError::Amount { .. } => {
            Refusal::new("native", "money-range")
        }
        // Other locked reader diagnostics are deliberately not asserted to
        // identify a source rule. They remain a typed-reader rejection.
        _ => Refusal::new("native", "rejected"),
    }
}

fn classify_native_diagnostic(diagnostic: &str) -> Refusal {
    match diagnostic {
        "Unknown transaction format" => Refusal::new("native", "unknown-transaction-format"),
        "CompactSize too large" => Refusal::new("native", "compact-size-limit"),
        "non-canonical CompactSize" => Refusal::new("native", "compact-size-noncanonical"),
        "valueBalance out of range" | "value out of range" => Refusal::new("native", "money-range"),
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
        | "invalid Orchard anchor"
        | "identity randomized verification key"
        | "invalid ephemeral public key" => Refusal::new("native", "field-encoding"),
        "Orchard-protocol bundles may not be present in this transaction version under the transaction's consensus branch ID" => {
            Refusal::new("native", "orchard-unsupported-branch")
        }
        _ if is_branch_id_diagnostic(diagnostic) => Refusal::new("native", "unknown-branch-id"),
        _ if is_proof_length_diagnostic(diagnostic) => Refusal::new("native", "orchard-proof-length"),
        _ => Refusal::new("native", "rejected"),
    }
}

fn is_branch_id_diagnostic(diagnostic: &str) -> bool {
    diagnostic
        .strip_prefix("invalid consensus branch id 0x")
        .is_some_and(|value| value.len() == 8 && value.bytes().all(|byte| byte.is_ascii_hexdigit()))
}

fn is_proof_length_diagnostic(diagnostic: &str) -> bool {
    let Some(rest) = diagnostic.strip_prefix("Orchard proof has non-canonical length ") else {
        return false;
    };
    let Some((actual, expected)) = rest.split_once("; expected ") else {
        return false;
    };
    let Some(expected) = expected.strip_suffix(" bytes") else {
        return false;
    };
    actual.parse::<usize>().is_ok() && expected.parse::<usize>().is_ok()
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
