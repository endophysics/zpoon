use std::{
    fs::{File, OpenOptions},
    io::{Read, Write},
    path::Path,
    process::ExitCode,
};

use anyhow::{anyhow, Context};
use context_oracle::handler::{evaluate_frame, export_fixtures};
use validation_core::context_wire::{self, Record};

const MAX_FIXTURE_EXPORT_BYTES: usize = 16 * 1024 * 1024;

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(ExitFailure::Protocol(error)) => {
            eprintln!("BZP_PROTOCOL: {error:#}");
            ExitCode::from(2)
        }
        Err(ExitFailure::Io(error)) => {
            eprintln!("BZP_IO: {error:#}");
            ExitCode::from(3)
        }
    }
}

fn run() -> Result<(), ExitFailure> {
    let arguments = std::env::args_os().skip(1).collect::<Vec<_>>();
    match arguments.as_slice() {
        [input, output] => run_protocol(Path::new(input), Path::new(output)),
        [command, root, output] if command == "fixtures" => {
            run_fixture_export(Path::new(root), Path::new(output))
        }
        _ => Err(ExitFailure::Io(anyhow!(
            "expected INPUT OUTPUT or fixtures ROOT OUTPUT"
        ))),
    }
}

fn run_protocol(input: &Path, output: &Path) -> Result<(), ExitFailure> {
    let input_bytes = read_bounded(input, context_wire::MAX_BYTES).map_err(|error| {
        if error.downcast_ref::<InputTooLarge>().is_some() {
            ExitFailure::Protocol(error)
        } else {
            ExitFailure::Io(error)
        }
    })?;
    let request = context_wire::decode(&input_bytes, context_wire::REQUEST_MAGIC).map_err(|error| {
        ExitFailure::Protocol(anyhow!("decoding contextual request {}: {error}", input.display()))
    })?;
    let evaluated = evaluate_frame(&request).map_err(|error| {
        ExitFailure::Io(anyhow!(
            "evaluating contextual request {}: {error:#}",
            input.display()
        ))
    })?;
    let records = evaluated
        .iter()
        .map(|record| Record {
            id: record.id,
            tag: record.outcome as u32,
            payload: &record.payload,
        })
        .collect::<Vec<_>>();
    let response = context_wire::encode(context_wire::RESPONSE_MAGIC, &request.digest, &records)
        .map_err(|error| ExitFailure::Protocol(anyhow!("encoding contextual response: {error}")))?;
    write_fresh(output, &response).map_err(ExitFailure::Io)
}

fn run_fixture_export(root: &Path, output: &Path) -> Result<(), ExitFailure> {
    let bytes = export_fixtures(root).map_err(|error| {
        ExitFailure::Io(anyhow!(
            "generating contextual genuine fixtures from {}: {error:#}",
            root.display()
        ))
    })?;
    if bytes.len() > MAX_FIXTURE_EXPORT_BYTES {
        return Err(ExitFailure::Io(anyhow!(
            "contextual fixture export is {} bytes, above {} byte cap",
            bytes.len(),
            MAX_FIXTURE_EXPORT_BYTES
        )));
    }
    write_fresh(output, &bytes).map_err(ExitFailure::Io)
}

fn read_bounded(path: &Path, max_file_bytes: usize) -> anyhow::Result<Vec<u8>> {
    let read_limit = max_file_bytes
        .checked_add(1)
        .context("file size limit overflow")?;
    let read_limit = u64::try_from(read_limit).context("file size limit does not fit u64")?;
    let file = File::open(path).with_context(|| format!("opening input {}", path.display()))?;
    let mut bounded = file.take(read_limit);
    let mut bytes = Vec::new();
    bounded
        .read_to_end(&mut bytes)
        .with_context(|| format!("reading input {}", path.display()))?;
    if bytes.len() > max_file_bytes {
        return Err(InputTooLarge {
            path: path.to_owned(),
            max_file_bytes,
        }
        .into());
    }
    Ok(bytes)
}

fn write_fresh(path: &Path, bytes: &[u8]) -> anyhow::Result<()> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .with_context(|| format!("creating fresh output {}", path.display()))?;
    file.write_all(bytes)
        .with_context(|| format!("writing output {}", path.display()))?;
    file.sync_all()
        .with_context(|| format!("syncing output {}", path.display()))?;
    Ok(())
}

#[derive(Debug)]
struct InputTooLarge {
    path: std::path::PathBuf,
    max_file_bytes: usize,
}

impl std::fmt::Display for InputTooLarge {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "input {} exceeds {} byte cap",
            self.path.display(),
            self.max_file_bytes
        )
    }
}

impl std::error::Error for InputTooLarge {}

enum ExitFailure {
    Protocol(anyhow::Error),
    Io(anyhow::Error),
}
