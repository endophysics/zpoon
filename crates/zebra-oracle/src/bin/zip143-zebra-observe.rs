//! Observe canonical ZIP 143 digests through Zebra's typed transaction API.
//!
//! Stdin and stdout are each one JSON array. Every request is
//! `{"id": string, "tx": lowercase_hex, "branchId": u32,
//! "rawHashType": canonical_u32, "target": {"kind": "transparent",
//! "index": u64, "scriptCode": lowercase_hex, "amount": nonnegative_i64}}`.
//! No request contains an expected digest. Successful responses preserve the
//! request fields and add a lowercase raw digest plus `typedReaderSuccess: true`.
//! This observer covers the six canonical modes on Overwinter V3; it does not
//! expose Zebra's wider pre-V5 raw-hash-type API.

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
    serialization::ZcashDeserialize,
    transaction::{HashType, Transaction},
    transparent::{Output, Script},
};

const MAX_REQUEST_JSON_BYTES: usize = 16 * 1024 * 1024;
const MAX_TRANSACTION_BYTES: usize = zebra_chain::block::MAX_BLOCK_BYTES as usize;
const MAX_SCRIPT_CODE_BYTES: usize = MAX_TRANSACTION_BYTES;

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    id: String,
    tx: String,
    branch_id: u32,
    raw_hash_type: u32,
    target: TransparentTarget,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct TransparentTarget {
    kind: TargetKind,
    index: u64,
    script_code: String,
    amount: i64,
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum TargetKind {
    Transparent,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Response {
    #[serde(flatten)]
    request: Request,
    digest: String,
    typed_reader_success: bool,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("ZIP143_ZEBRA_OBSERVE: {error:#}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<()> {
    if std::env::args_os().nth(1).is_some() {
        bail!("usage: zip143-zebra-observe < request.json > response.json");
    }

    let input = read_bounded_stdin()?;
    let requests: Vec<Request> =
        serde_json::from_slice(&input).context("request must be a JSON request array")?;
    let responses = requests
        .into_iter()
        .enumerate()
        .map(|(position, request)| {
            observe(request).with_context(|| format!("invalid request at array index {position}"))
        })
        .collect::<Result<Vec<_>>>()?;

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

fn observe(request: Request) -> Result<Response> {
    let transaction = parse_exact_transaction(&request.tx)
        .with_context(|| format!("{}: transaction", request.id))?;
    let hash_type = canonical_hash_type(request.raw_hash_type)
        .with_context(|| format!("{}: rawHashType", request.id))?;
    let network_upgrade = NetworkUpgrade::try_from(request.branch_id)
        .with_context(|| format!("{}: branchId", request.id))?;
    let input_index = usize::try_from(request.target.index)
        .with_context(|| format!("{}: target.index does not fit usize", request.id))?;
    if transaction.version() != 3 || network_upgrade != NetworkUpgrade::Overwinter {
        bail!("{}: expected an Overwinter V3 transaction and branch ID", request.id);
    }
    let input_count = transaction.inputs().len();
    if input_index >= input_count {
        bail!(
            "{}: target.index {input_index} is outside the transaction's {input_count} transparent inputs",
            request.id
        );
    }

    let script_code = decode_lower_hex(
        &request.target.script_code,
        MAX_SCRIPT_CODE_BYTES,
        "target.scriptCode",
    )
    .with_context(|| format!("{}: target", request.id))?;
    let amount = Amount::<NonNegative>::try_from(request.target.amount)
        .with_context(|| format!("{}: target.amount must be a nonnegative valid Zcash amount", request.id))?;
    // ZIP 143 uses the selected amount and the separately supplied scriptCode,
    // not the previous scriptPubKey. Earlier outputs are positional only.
    let mut previous_outputs = vec![Output::new(Amount::zero(), Script::new(&[])); input_index + 1];
    previous_outputs[input_index].value = amount;

    // Transaction::sighash is the selected Zebra typed ZIP 143 implementation.
    let digest = transaction
        .sighash(
            network_upgrade,
            hash_type,
            Arc::new(previous_outputs),
            Some((input_index, script_code)),
        )
        .with_context(|| format!("{}: Transaction::sighash", request.id))?;

    Ok(Response {
        request,
        digest: hex::encode(<[u8; 32]>::from(digest)),
        typed_reader_success: true,
    })
}

fn parse_exact_transaction(tx_hex: &str) -> Result<Transaction> {
    let bytes = decode_lower_hex(tx_hex, MAX_TRANSACTION_BYTES, "tx")?;
    let mut reader = Cursor::new(bytes);
    let transaction = Transaction::zcash_deserialize(&mut reader)
        .context("Transaction::zcash_deserialize rejected transaction bytes")?;
    if reader.position() != reader.get_ref().len() as u64 {
        bail!(
            "Transaction::zcash_deserialize left {} trailing transaction bytes",
            reader.get_ref().len() as u64 - reader.position()
        );
    }
    Ok(transaction)
}

fn canonical_hash_type(raw_hash_type: u32) -> Result<HashType> {
    match raw_hash_type {
        0x01 => Ok(HashType::ALL),
        0x02 => Ok(HashType::NONE),
        0x03 => Ok(HashType::SINGLE),
        0x81 => Ok(HashType::ALL_ANYONECANPAY),
        0x82 => Ok(HashType::NONE_ANYONECANPAY),
        0x83 => Ok(HashType::SINGLE_ANYONECANPAY),
        _ => bail!(
            "must be one of the six canonical ZIP 143 modes: 1, 2, 3, 129, 130, or 131"
        ),
    }
}

fn decode_lower_hex(value: &str, max_bytes: usize, field: &str) -> Result<Vec<u8>> {
    if value.len() % 2 != 0 || !is_lower_hex(value) {
        bail!("{field} must be lowercase hexadecimal");
    }
    let byte_len = value.len() / 2;
    if byte_len > max_bytes {
        bail!("{field} exceeds {max_bytes}-byte limit");
    }
    hex::decode(value).with_context(|| format!("decoding validated {field} hexadecimal"))
}

fn is_lower_hex(value: &str) -> bool {
    value
        .bytes()
        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}
