//! A deliberately narrow one-round SHA-256 batch interpreter.
//!
//! Its stdin and stdout are each one JSON value. The request is an array of
//! `{"job": Nat, "stage": String, "index": Nat, "input": lowercase_hex}`
//! objects; each response is the same object with a lowercase raw `digest`.
//! `job` and `index` are JSON natural numbers in the `u64` range. `input`
//! decodes to at most 16 MiB. The process accepts no command-line arguments.

use std::{
    io::{self, Read, Write},
    process::ExitCode,
};

use anyhow::{bail, Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

const MAX_MESSAGE_BYTES: usize = 16 * 1024 * 1024;
const MAX_BATCH_JSON_BYTES: usize = 64 * 1024 * 1024;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct HashRequest {
    job: u64,
    stage: String,
    index: u64,
    input: String,
}

#[derive(Serialize)]
struct HashResponse {
    job: u64,
    stage: String,
    index: u64,
    input: String,
    digest: String,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("SHA256_BATCH: {error:#}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<()> {
    if std::env::args_os().nth(1).is_some() {
        bail!("usage: sha256-batch < request.json > response.json");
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
    let bytes = decode_message(&request.input)?;
    let digest = Sha256::digest(bytes);
    Ok(HashResponse {
        job: request.job,
        stage: request.stage,
        index: request.index,
        input: request.input,
        digest: hex::encode(digest),
    })
}

fn decode_message(input: &str) -> Result<Vec<u8>> {
    if input.len() % 2 != 0 || !input.bytes().all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)) {
        bail!("input must be lowercase hexadecimal");
    }
    if input.len() / 2 > MAX_MESSAGE_BYTES {
        bail!("input exceeds {MAX_MESSAGE_BYTES}-byte per-message limit");
    }
    hex::decode(input).context("decoding validated input hexadecimal")
}
