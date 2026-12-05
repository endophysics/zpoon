//! Observe ZIP 229 final digests through Zebra's production V6 transaction APIs.
//!
//! Stdin and stdout are JSON Lines. Every input line is one complete request:
//!
//! ```text
//! {
//!   "id": string, "job": nonnegative integer, "occurrence": nonnegative integer,
//!   "request": null | nonnegative integer,
//!   "sourceHex": canonical lowercase hex, "start": nonnegative integer,
//!   "limit": nonnegative integer,
//!   "operation": "txid" | "authorization" | "signature",
//!   "signing": null | {
//!     "target": "shielded" | "transparent",
//!     "inputIndex": null | integer, "hashType": null | integer,
//!     "previousOutputs": [{"value": signed integer, "scriptPubKey": canonical lowercase hex}]
//!   }
//! }
//! ```
//!
//! `sourceHex[start..limit]` must be exactly one V6 transaction: Zebra's typed
//! reader must consume the bounded interval, and its serialization must match
//! that interval byte-for-byte. Successful observations use Zebra's production
//! `hash`, `auth_digest`, and `sighash` APIs. This observer does not construct
//! ZIP 229 messages or intermediate hashes itself.

use std::{
    io::{self, BufRead, BufReader, Cursor, Read, Write},
    process::ExitCode,
    sync::Arc,
};

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use zebra_chain::{
    amount::{Amount, NonNegative},
    serialization::{SerializationError, ZcashDeserialize, ZcashSerialize},
    transaction::{HashType, Transaction, TxVersion},
    transparent::{Output, Script},
};

const MAX_REQUEST_LINE_BYTES: usize = 16 * 1024 * 1024;
const MAX_SOURCE_BYTES: usize = MAX_REQUEST_LINE_BYTES / 2;
const MAX_TRANSACTION_BYTES: usize = zebra_chain::block::MAX_BLOCK_BYTES as usize;
const MAX_ID_UTF8_BYTES: usize = 4096;
const PROVIDER: &str = "zebra-zip229-v6";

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
    // Signed forms deliberately reach the observer so it can return the
    // operation-specific precondition code rather than silently truncating.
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
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct RefusedResponse {
    request: Request,
    status: &'static str,
    provider: &'static str,
    kind: &'static str,
    code: &'static str,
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

struct Observation {
    classification: &'static str,
    source: Source,
    digest: [u8; 32],
}

struct ParsedTransaction {
    transaction: Transaction,
    source: Source,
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
            eprintln!("ZIP229_ZEBRA_OBSERVE: {error:#}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<()> {
    if std::env::args_os().nth(1).is_some() {
        bail!("usage: zip229-zebra-observe < requests.jsonl > responses.jsonl");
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
            .context("each request line must be one strict JSON request")?;
        let response = observe(request);
        serde_json::to_writer(&mut output, &response).context("encoding JSON response")?;
        output.write_all(b"\n").context("writing response terminator")?;
        output.flush().context("flushing response")?;
    }

    Ok(())
}

fn read_request_line(reader: &mut impl BufRead, line: &mut Vec<u8>) -> Result<bool> {
    line.clear();
    let mut bounded = reader.by_ref().take(
        u64::try_from(
            MAX_REQUEST_LINE_BYTES
                .checked_add(1)
                .context("request-line limit overflow")?,
        )
        .context("request-line limit does not fit u64")?,
    );
    let read = bounded
        .read_until(b'\n', line)
        .context("reading JSON request line")?;
    if read == 0 {
        return Ok(false);
    }
    if line.len() > MAX_REQUEST_LINE_BYTES {
        bail!("JSON request line exceeds {MAX_REQUEST_LINE_BYTES}-byte limit");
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
        }),
        Err(refusal) => Response::Refused(RefusedResponse {
            request,
            status: "refused",
            provider: PROVIDER,
            kind: refusal.kind,
            code: refusal.code,
        }),
    }
}

fn observe_inner(request: &Request) -> std::result::Result<Observation, Refusal> {
    if request.id.len() > MAX_ID_UTF8_BYTES {
        return Err(Refusal::new("resource", "id-length"));
    }

    let parsed = parse_exact_v6(request)?;
    let classification = classify(&parsed.transaction);
    let digest = match request.operation {
        Operation::Txid => {
            require_no_signing(request)?;
            parsed.transaction.hash().0
        }
        Operation::Authorization => {
            require_no_signing(request)?;
            parsed
                .transaction
                .auth_digest()
                .ok_or_else(|| Refusal::new("production-api", "auth-digest"))?
                .0
        }
        Operation::Signature => observe_signature(request, &parsed.transaction, classification)?,
    };

    Ok(Observation {
        classification,
        source: parsed.source,
        digest,
    })
}

fn parse_exact_v6(request: &Request) -> std::result::Result<ParsedTransaction, Refusal> {
    let source = decode_lower_hex(&request.source_hex, MAX_SOURCE_BYTES).map_err(|error| match error {
        HexError::Invalid => Refusal::new("observer-precondition", "source-hex"),
        HexError::Limit => Refusal::new("resource", "source-length"),
    })?;
    let (start, limit) = bounded_interval(request, source.len())?;
    let selected = &source[start..limit];
    let mut reader = Cursor::new(selected);
    let transaction = Transaction::zcash_deserialize(&mut reader).map_err(classify_reader_error)?;
    let consumed = usize::try_from(reader.position())
        .map_err(|_| Refusal::new("typed-reader", "cursor-position"))?;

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

    let stop = request
        .start
        .checked_add(u64::try_from(consumed).map_err(|_| Refusal::new("typed-reader", "cursor-position"))?)
        .ok_or_else(|| Refusal::new("typed-reader", "cursor-position"))?;

    Ok(ParsedTransaction {
        transaction,
        source: Source {
            start: request.start,
            stop,
            wire_hex: hex::encode(selected),
        },
    })
}

fn bounded_interval(
    request: &Request,
    source_length: usize,
) -> std::result::Result<(usize, usize), Refusal> {
    let start = usize::try_from(request.start)
        .map_err(|_| Refusal::new("observer-precondition", "source-range"))?;
    let limit = usize::try_from(request.limit)
        .map_err(|_| Refusal::new("observer-precondition", "source-range"))?;
    if start > limit || limit > source_length {
        return Err(Refusal::new("observer-precondition", "source-range"));
    }
    if limit - start > MAX_TRANSACTION_BYTES {
        return Err(Refusal::new("resource", "source-length"));
    }
    Ok((start, limit))
}

fn require_no_signing(request: &Request) -> std::result::Result<(), Refusal> {
    if request.signing.is_some() {
        return Err(Refusal::new("observer-precondition", "signing-context"));
    }
    Ok(())
}

fn observe_signature(
    request: &Request,
    transaction: &Transaction,
    classification: &'static str,
) -> std::result::Result<[u8; 32], Refusal> {
    let signing = request
        .signing
        .as_ref()
        .ok_or_else(|| Refusal::new("observer-precondition", "signing-context"))?;
    let network_upgrade = transaction
        .network_upgrade()
        .ok_or_else(|| Refusal::new("production-api", "branch-id"))?;

    match classification {
        "coinbase" => observe_coinbase_signature(transaction, network_upgrade, signing),
        "no-inputs" => observe_no_input_signature(transaction, network_upgrade, signing),
        "ordinary" => observe_ordinary_signature(transaction, network_upgrade, signing),
        _ => Err(Refusal::new("production-api", "classification")),
    }
}

fn observe_coinbase_signature(
    transaction: &Transaction,
    network_upgrade: zebra_chain::parameters::NetworkUpgrade,
    signing: &Signing,
) -> std::result::Result<[u8; 32], Refusal> {
    if !matches!(&signing.target, SigningTarget::Shielded)
        || signing.input_index.is_some()
        || signing.hash_type.is_some()
        || !signing.previous_outputs.is_empty()
    {
        return Err(Refusal::new("observer-precondition", "coinbase-target"));
    }

    signature_hash(transaction, network_upgrade, Vec::new(), HashType::ALL, None)
}

fn observe_no_input_signature(
    transaction: &Transaction,
    network_upgrade: zebra_chain::parameters::NetworkUpgrade,
    signing: &Signing,
) -> std::result::Result<[u8; 32], Refusal> {
    if !matches!(&signing.target, SigningTarget::Shielded)
        || signing.input_index.is_some()
        || signing.hash_type.is_some()
    {
        return Err(Refusal::new("observer-precondition", "signing-context"));
    }
    if !signing.previous_outputs.is_empty() {
        return Err(Refusal::new("observer-precondition", "context-length"));
    }

    signature_hash(transaction, network_upgrade, Vec::new(), HashType::ALL, None)
}

fn observe_ordinary_signature(
    transaction: &Transaction,
    network_upgrade: zebra_chain::parameters::NetworkUpgrade,
    signing: &Signing,
) -> std::result::Result<[u8; 32], Refusal> {
    let inputs = transaction.inputs();
    let input_count = inputs.len();
    if signing.previous_outputs.len() != input_count {
        return Err(Refusal::new("observer-precondition", "context-length"));
    }

    let previous_outputs = build_previous_outputs(&signing.previous_outputs)?;
    match &signing.target {
        SigningTarget::Shielded => {
            if signing.input_index.is_some() || signing.hash_type.is_some() {
                return Err(Refusal::new("observer-precondition", "signing-context"));
            }
            signature_hash(
                transaction,
                network_upgrade,
                previous_outputs,
                HashType::ALL,
                None,
            )
        }
        SigningTarget::Transparent => {
            let input_index = signing
                .input_index
                .ok_or_else(|| Refusal::new("observer-precondition", "input-index"))?;
            let input_index = usize::try_from(input_index)
                .map_err(|_| Refusal::new("observer-precondition", "input-index"))?;
            if input_index >= input_count {
                return Err(Refusal::new("observer-precondition", "input-index"));
            }
            let hash_type = signing
                .hash_type
                .and_then(canonical_hash_type)
                .ok_or_else(|| Refusal::new("observer-precondition", "hash-type"))?;
            if is_single(hash_type) && input_index >= transaction.outputs().len() {
                // Zebra's low-level helper has an empty-output fallback. ZIP 229
                // context validation is stricter, so do not enter that helper.
                return Err(Refusal::new("observer-precondition", "single-output"));
            }

            // V6 commits to the selected previous output's outer scriptPubKey,
            // not an executed scriptCode or a V4-style fabricated context.
            let outer_script_pub_key = previous_outputs[input_index]
                .lock_script
                .as_raw_bytes()
                .to_vec();
            signature_hash(
                transaction,
                network_upgrade,
                previous_outputs,
                hash_type,
                Some((input_index, outer_script_pub_key)),
            )
        }
    }
}

fn build_previous_outputs(
    previous_outputs: &[PreviousOutput],
) -> std::result::Result<Vec<Output>, Refusal> {
    let mut outputs = Vec::with_capacity(previous_outputs.len());
    for previous in previous_outputs {
        let value = Amount::<NonNegative>::try_from(previous.value)
            .map_err(|_| Refusal::new("observer-precondition", "previous-output-value"))?;
        let script_pub_key = decode_lower_hex(&previous.script_pub_key, MAX_TRANSACTION_BYTES)
            .map_err(|error| match error {
                HexError::Invalid => Refusal::new("observer-precondition", "signing-context"),
                HexError::Limit => Refusal::new("resource", "script-pub-key-length"),
            })?;
        outputs.push(Output::new(value, Script::new(&script_pub_key)));
    }
    Ok(outputs)
}

fn signature_hash(
    transaction: &Transaction,
    network_upgrade: zebra_chain::parameters::NetworkUpgrade,
    previous_outputs: Vec<Output>,
    hash_type: HashType,
    signing_input: Option<(usize, Vec<u8>)>,
) -> std::result::Result<[u8; 32], Refusal> {
    transaction
        .sighash(
            network_upgrade,
            hash_type,
            Arc::new(previous_outputs),
            signing_input,
        )
        .map(Into::into)
        .map_err(|_| Refusal::new("production-api", "sighash"))
}

fn canonical_hash_type(raw: i64) -> Option<HashType> {
    match raw {
        0x01 => Some(HashType::ALL),
        0x02 => Some(HashType::NONE),
        0x03 => Some(HashType::SINGLE),
        0x81 => Some(HashType::ALL_ANYONECANPAY),
        0x82 => Some(HashType::NONE_ANYONECANPAY),
        0x83 => Some(HashType::SINGLE_ANYONECANPAY),
        _ => None,
    }
}

fn is_single(hash_type: HashType) -> bool {
    hash_type == HashType::SINGLE || hash_type == HashType::SINGLE_ANYONECANPAY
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

fn decode_lower_hex(value: &str, maximum: usize) -> std::result::Result<Vec<u8>, HexError> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use zebra_chain::{
        block,
        serialization::ZcashSerialize,
        transaction::LockTime,
        transparent::{Input, OutPoint},
    };

    #[test]
    fn all_zip244_transparent_modes_reach_the_v6_production_api() {
        let script = Script::new(&[0x51]);
        let input = Input::PrevOut {
            outpoint: OutPoint {
                hash: zebra_chain::transaction::Hash([1; 32]),
                index: 0,
            },
            unlock_script: Script::new(&[]),
            sequence: u32::MAX,
        };
        let output = Output::new(
            Amount::<NonNegative>::try_from(1_i64).expect("one zatoshi is non-negative"),
            script.clone(),
        );
        let transaction = Transaction::test_v6(
            zebra_chain::parameters::NetworkUpgrade::Nu6_3,
            vec![input],
            vec![output],
            LockTime::min_lock_time_timestamp(),
            block::Height(0),
        );
        let source_hex = hex::encode(
            transaction
                .zcash_serialize_to_vec()
                .expect("test transaction serializes"),
        );
        let limit = u64::try_from(source_hex.len() / 2).expect("source length fits u64");

        for hash_type in [0x01, 0x02, 0x03, 0x81, 0x82, 0x83] {
            let response = observe(Request {
                id: format!("v6-transparent-{hash_type:02x}"),
                job: 0,
                occurrence: 0,
                request: None,
                source_hex: source_hex.clone(),
                start: 0,
                limit,
                operation: Operation::Signature,
                signing: Some(Signing {
                    target: SigningTarget::Transparent,
                    input_index: Some(0),
                    hash_type: Some(hash_type),
                    previous_outputs: vec![PreviousOutput {
                        value: 1,
                        script_pub_key: hex::encode(script.as_raw_bytes()),
                    }],
                }),
            });
            let Response::Ok(response) = response else {
                panic!("canonical hash type {hash_type:#04x} was refused");
            };
            assert_eq!(response.provider, PROVIDER);
            assert_eq!(response.classification, "ordinary");
            assert_eq!(response.source.wire_hex, source_hex);
            assert_eq!(response.digest.len(), 64);
        }
    }
}
