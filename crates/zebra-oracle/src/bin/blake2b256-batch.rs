//! A deliberately narrow one-round personalized BLAKE2b-256 batch interpreter.
//!
//! Stdin and stdout are each one JSON array. Each request binds its caller's
//! `job` and source `occurrence`, semantic `stage`, selected `index`, exact
//! 16-byte personalization, input, and optional signing-request ordinal.
//! Responses echo that complete identity and add a lowercase raw 32-byte digest.

use std::{
    io::{self, Read, Write},
    process::ExitCode,
};

use anyhow::{bail, Context, Result};
use blake2b_simd::Params;
use serde::{Deserialize, Serialize};

const MAX_MESSAGE_BYTES: usize = 16 * 1024 * 1024;
const MAX_BATCH_JSON_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
enum Stage {
    Prevouts,
    Sequence,
    Outputs,
    JoinSplits,
    SaplingSpends,
    SaplingOutputs,
    Final,
    Primitive,
    V5Header,
    V5Prevouts,
    V5Sequence,
    V5Outputs,
    V5Transparent,
    V5SaplingSpendCompact,
    V5SaplingSpendNoncompact,
    V5SaplingSpends,
    V5SaplingOutputCompact,
    V5SaplingOutputMemos,
    V5SaplingOutputNoncompact,
    V5SaplingOutputs,
    V5Sapling,
    V5OrchardCompact,
    V5OrchardMemos,
    V5OrchardNoncompact,
    V5Orchard,
    V5TxId,
    V5AuthTransparent,
    V5AuthSapling,
    V5AuthOrchard,
    V5Auth,
    V5Amounts,
    V5ScriptPubKeys,
    V5SelectedInput,
    V5TransparentSignature,
    V5Signature,
    V6SaplingSpendNoncompact,
    V6Orchard,
    V6IronwoodCompact,
    V6IronwoodMemos,
    V6IronwoodNoncompact,
    V6Ironwood,
    V6TxId,
    V6AuthSapling,
    V6AuthOrchard,
    V6AuthIronwood,
    V6Auth,
    V6Signature,
    BlockAuthParent,
    BlockCommitment,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HashRequest {
    job: u64,
    occurrence: u64,
    stage: Stage,
    index: u64,
    request: Option<u64>,
    version: Option<u64>,
    personalization: String,
    input: String,
}

#[derive(Serialize)]
struct HashResponse {
    job: u64,
    occurrence: u64,
    stage: Stage,
    index: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    request: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    version: Option<u64>,
    personalization: String,
    input: String,
    digest: String,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("BLAKE2B256_BATCH: {error:#}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<()> {
    if std::env::args_os().nth(1).is_some() {
        bail!("usage: blake2b256-batch < request.json > response.json");
    }

    let input = read_bounded_stdin()?;
    let requests: Vec<HashRequest> =
        serde_json::from_slice(&input).context("request must be a JSON request array")?;
    let responses = requests
        .into_iter()
        .enumerate()
        .map(|(position, request)| {
            hash_request(request).with_context(|| format!("invalid request at array index {position}"))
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
    let read_limit = MAX_BATCH_JSON_BYTES
        .checked_add(1)
        .context("batch JSON limit overflow")?;
    let mut input = Vec::new();
    io::stdin()
        .lock()
        .take(u64::try_from(read_limit).context("batch JSON limit does not fit u64")?)
        .read_to_end(&mut input)
        .context("reading request JSON from stdin")?;
    if input.len() > MAX_BATCH_JSON_BYTES {
        bail!("request JSON exceeds {MAX_BATCH_JSON_BYTES}-byte batch limit");
    }
    Ok(input)
}

fn hash_request(request: HashRequest) -> Result<HashResponse> {
    if request.version.is_some_and(|version| version != 6) {
        bail!("unsupported explicit digest version");
    }
    let personalization = decode_personalization(&request.personalization)?;
    let input = decode_message(&request.input)?;
    let digest = Params::new()
        .hash_length(32)
        .personal(&personalization)
        .hash(&input);
    Ok(HashResponse {
        job: request.job,
        occurrence: request.occurrence,
        stage: request.stage,
        index: request.index,
        request: request.request,
        version: request.version,
        personalization: request.personalization,
        input: request.input,
        digest: hex::encode(digest.as_bytes()),
    })
}

fn decode_personalization(personalization: &str) -> Result<[u8; 16]> {
    if personalization.len() != 32 || !is_lower_hex(personalization) {
        bail!("personalization must be exactly 16 lowercase hexadecimal bytes");
    }
    let bytes = hex::decode(personalization).context("decoding validated personalization")?;
    bytes
        .try_into()
        .map_err(|_| anyhow::anyhow!("personalization must decode to 16 bytes"))
}

fn decode_message(input: &str) -> Result<Vec<u8>> {
    if input.len() % 2 != 0 || !is_lower_hex(input) {
        bail!("input must be lowercase hexadecimal");
    }
    if input.len() / 2 > MAX_MESSAGE_BYTES {
        bail!("input exceeds {MAX_MESSAGE_BYTES}-byte per-message limit");
    }
    hex::decode(input).context("decoding validated input hexadecimal")
}

fn is_lower_hex(value: &str) -> bool {
    value
        .bytes()
        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}
