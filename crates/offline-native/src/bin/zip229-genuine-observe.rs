//! Verify genuine ZIP 229 V6 authorization bundles from immutable raw intervals.
//!
//! This is deliberately narrower than the ordinary ZIP 229 digest observer. It
//! accepts the shared JSONL request schema, requires the shielded `ALL` signing
//! context, computes the production `Transaction::sighash` once, and passes that
//! exact digest to the pinned Sapling, Orchard, and Ironwood verification APIs.
//! It does not construct signatures, proofs, or substitute transaction fields.

use std::{
    io::{self, BufRead, BufReader, Cursor, Read, Write},
    process::ExitCode,
    sync::Arc,
};

use rand::{rngs::StdRng, SeedableRng};
use serde::{Deserialize, Serialize};
use zebra_chain::{
    amount::{Amount, NonNegative},
    parameters::NetworkUpgrade,
    serialization::{SerializationError, ZcashDeserialize, ZcashSerialize},
    transaction::{HashType, Transaction, TxVersion},
    transparent::{Output, Script},
};
use zebra_consensus::halo2::{Item, VERIFYING_KEY_NU6_3_ONWARD};

const MAX_REQUEST_LINE_BYTES: usize = 16 * 1024 * 1024;
const MAX_SOURCE_BYTES: usize = MAX_REQUEST_LINE_BYTES / 2;
const MAX_TRANSACTION_BYTES: usize = zebra_chain::block::MAX_BLOCK_BYTES as usize;
const MAX_ID_UTF8_BYTES: usize = 4096;
const PROVIDER: &str = "offline-native-zip229-genuine";

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    id: String,
    job: u64,
    occurrence: u64,
    request: Option<u64>,
    source_hex: String,
    start: u64,
    limit: u64,
    operation: Operation,
    signing: Option<Signing>,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Operation {
    Txid,
    Authorization,
    Signature,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Signing {
    target: SigningTarget,
    input_index: Option<i64>,
    hash_type: Option<i64>,
    previous_outputs: Vec<PreviousOutput>,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum SigningTarget {
    Shielded,
    Transparent,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct PreviousOutput {
    value: i64,
    script_pub_key: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct OkResponse {
    request: Request,
    status: &'static str,
    provider: &'static str,
    classification: &'static str,
    source: Source,
    digest: String,
    uses: Vec<AuthorizationUse>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct RefusedResponse {
    request: Request,
    status: &'static str,
    provider: &'static str,
    kind: &'static str,
    code: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    source: Option<Source>,
    #[serde(skip_serializing_if = "Option::is_none")]
    digest: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    uses: Option<Vec<AuthorizationUse>>,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Response {
    Ok(OkResponse),
    Refused(RefusedResponse),
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Source {
    start: u64,
    stop: u64,
    wire_hex: String,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct AuthorizationUse {
    pool: &'static str,
    proofs: usize,
    spend_signatures: usize,
    binding_signatures: u8,
}

struct ParsedTransaction {
    transaction: Transaction,
    source: Source,
}

struct Verification {
    classification: &'static str,
    source: Source,
    digest: [u8; 32],
    uses: Vec<AuthorizationUse>,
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

enum ObservationError {
    Refusal(Refusal),
    Verification(Verification, Refusal),
}

enum HexError {
    Invalid,
    Limit,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("ZIP229_GENUINE_OBSERVE: {error}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<(), String> {
    if std::env::args_os().nth(1).is_some() {
        return Err("usage: zip229-genuine-observe < requests.jsonl > responses.jsonl".into());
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
            .map_err(|error| format!("each request line must be strict JSON: {error}"))?;
        serde_json::to_writer(&mut output, &observe(request))
            .map_err(|error| format!("encoding response JSON: {error}"))?;
        output.write_all(b"\n").map_err(|error| format!("writing response: {error}"))?;
        output.flush().map_err(|error| format!("flushing response: {error}"))?;
    }
    Ok(())
}

fn read_request_line(reader: &mut impl BufRead, line: &mut Vec<u8>) -> Result<bool, String> {
    line.clear();
    let read_limit = MAX_REQUEST_LINE_BYTES
        .checked_add(1)
        .ok_or("request line limit overflow")?;
    let mut bounded = reader.by_ref().take(u64::try_from(read_limit).map_err(|_| "request line limit range")?);
    let read = bounded.read_until(b'\n', line).map_err(|error| format!("reading request: {error}"))?;
    if read == 0 {
        return Ok(false);
    }
    if line.len() > MAX_REQUEST_LINE_BYTES {
        return Err(format!("request line exceeds {MAX_REQUEST_LINE_BYTES}-byte limit"));
    }
    Ok(true)
}

fn observe(request: Request) -> Response {
    match observe_inner(&request) {
        Ok(observation) => Response::Ok(OkResponse {
            request,
            status: "ok",
            provider: PROVIDER,
            classification: observation.classification,
            source: observation.source,
            digest: hex::encode(observation.digest),
            uses: observation.uses,
        }),
        Err(ObservationError::Refusal(refusal)) => Response::Refused(RefusedResponse {
            request,
            status: "refused",
            provider: PROVIDER,
            kind: refusal.kind,
            code: refusal.code,
            source: None,
            digest: None,
            uses: None,
        }),
        Err(ObservationError::Verification(observation, refusal)) => Response::Refused(RefusedResponse {
            request,
            status: "refused",
            provider: PROVIDER,
            kind: refusal.kind,
            code: refusal.code,
            source: Some(observation.source),
            digest: Some(hex::encode(observation.digest)),
            uses: Some(observation.uses),
        }),
    }
}

fn observe_inner(request: &Request) -> Result<Verification, ObservationError> {
    if request.id.len() > MAX_ID_UTF8_BYTES {
        return Err(ObservationError::Refusal(Refusal::new("resource", "id-length")));
    }
    if !matches!(request.operation, Operation::Signature) {
        return Err(ObservationError::Refusal(Refusal::new("observer-precondition", "operation")));
    }
    let parsed = parse_exact_v6(request).map_err(ObservationError::Refusal)?;
    if parsed.transaction.network_upgrade() != Some(NetworkUpgrade::Nu6_3) {
        return Err(ObservationError::Refusal(Refusal::new("source-fidelity", "not-nu6-3")));
    }
    let classification = classify(&parsed.transaction);
    let signing = request
        .signing
        .as_ref()
        .ok_or_else(|| Refusal::new("observer-precondition", "signing-context"))
        .map_err(ObservationError::Refusal)?;
    if !matches!(signing.target, SigningTarget::Shielded)
        || signing.input_index.is_some()
        || signing.hash_type.is_some()
    {
        return Err(ObservationError::Refusal(Refusal::new(
            "observer-precondition",
            "signing-context",
        )));
    }
    let previous_outputs = previous_outputs(&parsed.transaction, signing).map_err(ObservationError::Refusal)?;
    let digest = parsed
        .transaction
        .sighash(NetworkUpgrade::Nu6_3, HashType::ALL, Arc::new(previous_outputs), None)
        .map_err(|_| ObservationError::Refusal(Refusal::new("production-api", "sighash")))?;
    let uses = authorization_uses(&parsed.transaction);
    if uses.is_empty() {
        return Err(ObservationError::Refusal(Refusal::new(
            "observer-precondition",
            "missing-shielded-bundle",
        )));
    }
    let observation = Verification { classification, source: parsed.source, digest: digest.0, uses };
    if let Err(refusal) = verify_bundles(&parsed.transaction, digest.0) {
        return Err(ObservationError::Verification(observation, refusal));
    }
    Ok(observation)
}

fn parse_exact_v6(request: &Request) -> Result<ParsedTransaction, Refusal> {
    let source = decode_lower_hex(&request.source_hex, MAX_SOURCE_BYTES).map_err(|error| match error {
        HexError::Invalid => Refusal::new("observer-precondition", "source-hex"),
        HexError::Limit => Refusal::new("resource", "source-length"),
    })?;
    let (start, limit) = bounded_interval(request, source.len())?;
    let selected = &source[start..limit];
    let mut reader = Cursor::new(selected);
    let transaction = Transaction::zcash_deserialize(&mut reader).map_err(classify_reader_error)?;
    let consumed = usize::try_from(reader.position()).map_err(|_| Refusal::new("typed-reader", "cursor-position"))?;
    if consumed != selected.len() {
        return Err(Refusal::new("source-fidelity", "trailing-bytes"));
    }
    if transaction.tx_version() != TxVersion::V6 {
        return Err(Refusal::new("source-fidelity", "not-v6"));
    }
    let serialized = transaction
        .zcash_serialize_to_vec()
        .map_err(|_| Refusal::new("production-api", "serialization"))?;
    if serialized != selected {
        return Err(Refusal::new("source-fidelity", "serialization-normalized"));
    }
    Ok(ParsedTransaction {
        transaction,
        source: Source { start: request.start, stop: request.limit, wire_hex: hex::encode(selected) },
    })
}

fn bounded_interval(request: &Request, source_length: usize) -> Result<(usize, usize), Refusal> {
    let start = usize::try_from(request.start).map_err(|_| Refusal::new("observer-precondition", "source-range"))?;
    let limit = usize::try_from(request.limit).map_err(|_| Refusal::new("observer-precondition", "source-range"))?;
    if start > limit || limit > source_length {
        return Err(Refusal::new("observer-precondition", "source-range"));
    }
    if limit - start > MAX_TRANSACTION_BYTES {
        return Err(Refusal::new("resource", "source-length"));
    }
    Ok((start, limit))
}

fn previous_outputs(transaction: &Transaction, signing: &Signing) -> Result<Vec<Output>, Refusal> {
    if transaction.is_coinbase() {
        if !signing.previous_outputs.is_empty() {
            return Err(Refusal::new("observer-precondition", "coinbase-context"));
        }
        return Ok(Vec::new());
    }
    if signing.previous_outputs.len() != transaction.inputs().len() {
        return Err(Refusal::new("observer-precondition", "context-length"));
    }
    let mut result = Vec::with_capacity(signing.previous_outputs.len());
    for output in &signing.previous_outputs {
        let value = Amount::<NonNegative>::try_from(output.value)
            .map_err(|_| Refusal::new("observer-precondition", "previous-output-value"))?;
        let script = decode_lower_hex(&output.script_pub_key, MAX_TRANSACTION_BYTES).map_err(|error| match error {
            HexError::Invalid => Refusal::new("observer-precondition", "previous-output-script"),
            HexError::Limit => Refusal::new("resource", "script-pub-key-length"),
        })?;
        result.push(Output::new(value, Script::new(&script)));
    }
    Ok(result)
}

fn authorization_uses(transaction: &Transaction) -> Vec<AuthorizationUse> {
    let mut uses = Vec::with_capacity(3);
    if let Some(bundle) = transaction.sapling_bundle() {
        uses.push(AuthorizationUse {
            pool: "sapling",
            proofs: bundle.shielded_spends().len() + bundle.shielded_outputs().len(),
            spend_signatures: bundle.shielded_spends().len(),
            binding_signatures: 1,
        });
    }
    for (pool, bundle) in [
        ("orchard", transaction.orchard_bundle()),
        ("ironwood", transaction.ironwood_bundle()),
    ] {
        if let Some(bundle) = bundle {
            uses.push(AuthorizationUse {
                pool,
                proofs: 1,
                spend_signatures: bundle.actions().len(),
                binding_signatures: 1,
            });
        }
    }
    uses
}

fn verify_bundles(transaction: &Transaction, digest: [u8; 32]) -> Result<(), Refusal> {
    if let Some(bundle) = transaction.sapling_bundle() {
        let mut verifier = sapling_crypto::BatchValidator::new();
        if !verifier.check_bundle(bundle.clone(), digest) {
            return Err(Refusal::new("verification", "sapling-prepare"));
        }
        let (spend_key, output_key) = zebra_consensus::sapling_prover().verifying_keys();
        if !verifier.validate(&spend_key, &output_key, StdRng::from_seed([0xa9; 32])) {
            return Err(Refusal::new("verification", "sapling"));
        }
    }
    if let Some(bundle) = transaction.orchard_bundle() {
        if !Item::new(bundle.clone(), zebra_chain::transaction::SigHash(digest))
            .verify_single(&VERIFYING_KEY_NU6_3_ONWARD)
        {
            return Err(Refusal::new("verification", "orchard"));
        }
    }
    if let Some(bundle) = transaction.ironwood_bundle() {
        if !Item::new(bundle.clone(), zebra_chain::transaction::SigHash(digest))
            .verify_single(&VERIFYING_KEY_NU6_3_ONWARD)
        {
            return Err(Refusal::new("verification", "ironwood"));
        }
    }
    Ok(())
}

fn classify(transaction: &Transaction) -> &'static str {
    if transaction.is_coinbase() {
        "coinbase"
    } else if !transaction.has_transparent_inputs() {
        "no-inputs"
    } else {
        "ordinary"
    }
}

fn decode_lower_hex(value: &str, maximum: usize) -> Result<Vec<u8>, HexError> {
    if !value.is_ascii()
        || value.len() % 2 != 0
        || value.bytes().any(|byte| byte.is_ascii_uppercase())
        || !value.bytes().all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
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
