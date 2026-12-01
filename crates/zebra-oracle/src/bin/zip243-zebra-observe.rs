//! Observe ZIP 243 digests through Zebra's typed V4 transaction API.
//!
//! Stdin and stdout are each one JSON array. Requests are
//! `{"id", "tx": raw_lowercase_hex, "branchId": u32, "rawHashType": u32,
//! "target": {"kind":"none"}|{"kind":"transparent","index","scriptCode":
//! raw_lowercase_hex,"amount": i64}}`. No request carries an expected digest.
//! Every response echoes its request. A digest is returned only after Zebra's
//! typed reader serializes exactly the supplied source transaction bytes.
//! Zebra's no-input signing context is ALL-only; other raw types are refused.

use std::{
    io::{self, Cursor, Read, Write},
    process::ExitCode,
    sync::Arc,
};

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use zebra_chain::{
    amount::{Amount, NonNegative},
    parameters::NetworkUpgrade,
    serialization::{ZcashDeserialize, ZcashSerialize},
    transaction::{HashType, Transaction},
    transparent::{Output, Script},
};

const MAX_REQUEST_JSON_BYTES: usize = 16 * 1024 * 1024;
const MAX_TRANSACTION_BYTES: usize = zebra_chain::block::MAX_BLOCK_BYTES as usize;
const MAX_SCRIPT_CODE_BYTES: usize = MAX_TRANSACTION_BYTES;
const SAPLING_V4_VERSION_GROUP_ID: u32 = 0x892f2085;

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    id: String,
    tx: String,
    branch_id: u32,
    raw_hash_type: u32,
    target: Target,
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "lowercase", rename_all_fields = "camelCase", deny_unknown_fields)]
enum Target {
    None,
    Transparent {
        index: u64,
        script_code: String,
        amount: i64,
    },
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Response {
    #[serde(flatten)]
    request: Request,
    status: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    kind: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    code: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    serialized: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    digest: Option<String>,
    typed_reader_success: bool,
}

struct Refusal {
    kind: &'static str,
    code: &'static str,
    typed_reader_success: bool,
    serialized: Option<String>,
}

impl Refusal {
    const fn new(kind: &'static str, code: &'static str) -> Self {
        Self {
            kind,
            code,
            typed_reader_success: false,
            serialized: None,
        }
    }

    fn with_exact_source(mut self, serialized: Vec<u8>) -> Self {
        self.typed_reader_success = true;
        self.serialized = Some(hex::encode(serialized));
        self
    }

    fn normalization(serialized: Vec<u8>) -> Self {
        Self {
            kind: "source",
            code: "serialization-normalized",
            typed_reader_success: true,
            serialized: Some(hex::encode(serialized)),
        }
    }
}

struct Observation {
    serialized: Vec<u8>,
    digest: [u8; 32],
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("ZIP243_ZEBRA_OBSERVE: {error:#}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<()> {
    if std::env::args_os().nth(1).is_some() {
        bail!("usage: zip243-zebra-observe < request.json > response.json");
    }

    let input = read_bounded_stdin()?;
    let requests: Vec<Request> =
        serde_json::from_slice(&input).context("request must be a JSON request array")?;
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
        Ok(observation) => Response {
            request,
            status: "ok",
            kind: None,
            code: None,
            serialized: Some(hex::encode(observation.serialized)),
            digest: Some(hex::encode(observation.digest)),
            typed_reader_success: true,
        },
        Err(refusal) => Response {
            request,
            status: "refused",
            kind: Some(refusal.kind),
            code: Some(refusal.code),
            serialized: refusal.serialized,
            digest: None,
            typed_reader_success: refusal.typed_reader_success,
        },
    }
}

fn observe_inner(request: &Request) -> std::result::Result<Observation, Refusal> {
    let source = decode_lower_hex(&request.tx, MAX_TRANSACTION_BYTES)
        .map_err(|code| Refusal::new("source", code))?;
    let transaction = parse_transaction(&source)?;
    let serialized = transaction
        .zcash_serialize_to_vec()
        .map_err(|_| Refusal::new("source", "serialization"))?;
    if serialized != source {
        return Err(Refusal::normalization(serialized));
    }

    match observe_digest(request, &transaction) {
        Ok(digest) => Ok(Observation { serialized, digest }),
        Err(refusal) => Err(refusal.with_exact_source(serialized)),
    }
}

fn observe_digest(request: &Request, transaction: &Transaction) -> std::result::Result<[u8; 32], Refusal> {

    if !transaction.is_overwintered() || transaction.version() != 4 {
        return Err(Refusal::new("wire", "version"));
    }
    if transaction.version_group_id() != Some(SAPLING_V4_VERSION_GROUP_ID) {
        return Err(Refusal::new("wire", "group-id"));
    }

    let network_upgrade = NetworkUpgrade::try_from(request.branch_id)
        .map_err(|_| Refusal::new("context", "branch-id"))?;
    let raw_hash_type = u8::try_from(request.raw_hash_type)
        .map_err(|_| Refusal::new("context", "raw-hash-type-word"))?;
    // Both Zebra entry points map a missing transparent target to
    // SignableInput::Shielded, which uses ALL regardless of the supplied byte.
    if matches!(&request.target, Target::None) && raw_hash_type != 0x01 {
        return Err(Refusal::new("context", "no-input-hash-type"));
    }
    let (previous_outputs, signing_input) = signing_context(transaction, &request.target)?;

    let digest = match canonical_hash_type(raw_hash_type) {
        Some(hash_type) => transaction
            .sighash(
                network_upgrade,
                hash_type,
                Arc::new(previous_outputs),
                signing_input,
            )
            .map_err(|_| Refusal::new("wire", "native-sighash"))?,
        None => transaction
            .sighasher(network_upgrade, Arc::new(previous_outputs))
            .map_err(|_| Refusal::new("wire", "native-sighash"))?
            .sighash_v4_raw(raw_hash_type, signing_input),
    };

    Ok(digest.into())
}

fn parse_transaction(source: &[u8]) -> std::result::Result<Transaction, Refusal> {
    let mut reader = Cursor::new(source);
    let transaction = Transaction::zcash_deserialize(&mut reader)
        .map_err(|_| Refusal::new("source", "transaction-parse"))?;
    if reader.position() != source.len() as u64 {
        return Err(Refusal::new("source", "transaction-trailing"));
    }
    Ok(transaction)
}

fn signing_context(
    transaction: &Transaction,
    target: &Target,
) -> std::result::Result<(Vec<Output>, Option<(usize, Vec<u8>)>), Refusal> {
    match target {
        Target::None => Ok((Vec::new(), None)),
        Target::Transparent {
            index,
            script_code,
            amount,
        } => {
            let index = usize::try_from(*index)
                .map_err(|_| Refusal::new("context", "input-index"))?;
            if index >= transaction.inputs().len() {
                return Err(Refusal::new("context", "input-index"));
            }
            let script_code = decode_lower_hex(script_code, MAX_SCRIPT_CODE_BYTES)
                .map_err(|code| Refusal::new("context", code))?;
            let amount = Amount::<NonNegative>::try_from(*amount)
                .map_err(|_| Refusal::new("context", "amount-range"))?;
            // ZIP 243 reads only the selected amount; preceding slots retain
            // the index expected by the pinned Zebra API.
            let mut previous_outputs = vec![Output::new(Amount::zero(), Script::new(&[])); index + 1];
            previous_outputs[index].value = amount;
            Ok((previous_outputs, Some((index, script_code))))
        }
    }
}

fn canonical_hash_type(raw_hash_type: u8) -> Option<HashType> {
    match raw_hash_type {
        0x01 => Some(HashType::ALL),
        0x02 => Some(HashType::NONE),
        0x03 => Some(HashType::SINGLE),
        0x81 => Some(HashType::ALL_ANYONECANPAY),
        0x82 => Some(HashType::NONE_ANYONECANPAY),
        0x83 => Some(HashType::SINGLE_ANYONECANPAY),
        _ => None,
    }
}

fn decode_lower_hex(value: &str, maximum: usize) -> std::result::Result<Vec<u8>, &'static str> {
    if value.len() % 2 != 0 || !is_lower_hex(value) {
        return Err("hex");
    }
    if value.len() / 2 > maximum {
        return Err("limit");
    }
    hex::decode(value).map_err(|_| "hex")
}

fn is_lower_hex(value: &str) -> bool {
    value
        .bytes()
        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}
