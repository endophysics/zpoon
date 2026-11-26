use std::{
    fs::{File, OpenOptions},
    io::{Read, Write},
    path::Path,
    process::ExitCode,
};

use anyhow::{anyhow, Context, Result};
use seeded_provider::{dispatch, fixtures, Request};

const MAX_JSON_BYTES: usize = 64 * 1024 * 1024;
const MAX_FIXTURE_BYTES: usize = 16 * 1024 * 1024;

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(ExitFailure::Protocol(error)) => {
            eprintln!("SEEDED_PROTOCOL: {error:#}");
            ExitCode::from(2)
        }
        Err(ExitFailure::Io(error)) => {
            eprintln!("SEEDED_IO: {error:#}");
            ExitCode::from(3)
        }
    }
}

fn run() -> std::result::Result<(), ExitFailure> {
    let arguments = std::env::args_os().skip(1).collect::<Vec<_>>();
    match arguments.as_slice() {
        [root, worker, database, request, response] => run_request(
            Path::new(root),
            Path::new(worker),
            Path::new(database),
            Path::new(request),
            Path::new(response),
        ),
        [command, root, output] if command == "fixtures" => {
            run_fixture_export(Path::new(root), Path::new(output))
        }
        _ => Err(ExitFailure::Io(anyhow!(
            "expected ROOT WORKER DB REQUEST.json FRESH_RESPONSE.json or fixtures ROOT FRESH_OUTPUT.json"
        ))),
    }
}

fn run_request(
    root: &Path,
    worker: &Path,
    database: &Path,
    request: &Path,
    response: &Path,
) -> std::result::Result<(), ExitFailure> {
    let request = read_bounded(request, MAX_JSON_BYTES).map_err(|error| {
        if error.downcast_ref::<InputTooLarge>().is_some() {
            ExitFailure::Protocol(error)
        } else {
            ExitFailure::Io(error)
        }
    })?;
    let request: Request = serde_json::from_slice(&request)
        .map_err(|error| ExitFailure::Protocol(anyhow!("decoding seeded JSON request: {error}")))?;
    let mut output = create_fresh(response).map_err(ExitFailure::Io)?;
    let answer = dispatch(root, worker, database, request);
    let response_bytes = serde_json::to_vec(&answer)
        .map_err(|error| ExitFailure::Protocol(anyhow!("encoding seeded JSON response: {error}")))?;
    if response_bytes.len() > MAX_JSON_BYTES {
        return Err(ExitFailure::Protocol(anyhow!(
            "seeded JSON response exceeds {MAX_JSON_BYTES}-byte cap"
        )));
    }
    finish_output(&mut output, response, &response_bytes).map_err(ExitFailure::Io)
}

fn run_fixture_export(_root: &Path, output: &Path) -> std::result::Result<(), ExitFailure> {
    let mut file = create_fresh(output).map_err(ExitFailure::Io)?;
    let bundle = fixtures::export_fixtures()
        .map_err(|error| ExitFailure::Io(anyhow!("generating seeded genuine fixtures: {error:#}")))?;
    let bytes = serde_json::to_vec(&bundle)
        .map_err(|error| ExitFailure::Protocol(anyhow!("encoding seeded fixture bundle: {error}")))?;
    if bytes.len() > MAX_FIXTURE_BYTES {
        return Err(ExitFailure::Protocol(anyhow!(
            "seeded fixture export exceeds {MAX_FIXTURE_BYTES}-byte cap"
        )));
    }
    finish_output(&mut file, output, &bytes).map_err(ExitFailure::Io)
}

fn read_bounded(path: &Path, max_bytes: usize) -> Result<Vec<u8>> {
    let read_limit = max_bytes.checked_add(1).context("JSON read cap overflow")?;
    let read_limit = u64::try_from(read_limit).context("JSON read cap does not fit u64")?;
    let file = File::open(path).with_context(|| format!("opening {}", path.display()))?;
    let mut bounded = file.take(read_limit);
    let mut bytes = Vec::new();
    bounded
        .read_to_end(&mut bytes)
        .with_context(|| format!("reading {}", path.display()))?;
    if bytes.len() > max_bytes {
        return Err(InputTooLarge {
            path: path.to_owned(),
            max_bytes,
        }
        .into());
    }
    Ok(bytes)
}

fn create_fresh(path: &Path) -> Result<File> {
    OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .with_context(|| format!("creating fresh output {}", path.display()))
}

fn finish_output(file: &mut File, path: &Path, bytes: &[u8]) -> Result<()> {
    file.write_all(bytes)
        .with_context(|| format!("writing {}", path.display()))?;
    file.sync_all()
        .with_context(|| format!("syncing {}", path.display()))
}

#[derive(Debug)]
struct InputTooLarge {
    path: std::path::PathBuf,
    max_bytes: usize,
}

impl std::fmt::Display for InputTooLarge {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "input {} exceeds {} bytes",
            self.path.display(),
            self.max_bytes
        )
    }
}

impl std::error::Error for InputTooLarge {}

enum ExitFailure {
    Protocol(anyhow::Error),
    Io(anyhow::Error),
}
