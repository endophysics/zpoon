use std::{
    fs::{File, OpenOptions},
    io::{Read, Write},
    path::Path,
    process::ExitCode,
};

use anyhow::{anyhow, Context};
use validation_core::{
    decode_block, decode_request, encode_response, Limits, RequestRecord, ResponseRecord,
};
use zebra_oracle::{evaluate, export_upstream_cases};

const MAX_UPSTREAM_EXPORT_BYTES: usize = 8 * 1024 * 1024;

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(ExitFailure::Protocol(error)) => {
            eprintln!("BZC_PROTOCOL: {error:#}");
            ExitCode::from(2)
        }
        Err(ExitFailure::Io(error)) => {
            eprintln!("BZC_IO: {error:#}");
            ExitCode::from(3)
        }
    }
}

fn run() -> Result<(), ExitFailure> {
    let arguments = std::env::args_os().skip(1).collect::<Vec<_>>();
    match arguments.as_slice() {
        [input, output] => run_protocol(Path::new(input), Path::new(output)),
        [command, root, output] if command == "upstream" => {
            run_upstream_export(Path::new(root), Path::new(output))
        }
        _ => Err(ExitFailure::Io(anyhow!(
            "expected INPUT OUTPUT or upstream ROOT OUTPUT"
        ))),
    }
}

fn run_protocol(input: &Path, output: &Path) -> Result<(), ExitFailure> {
    let limits = Limits::default();
    let input_bytes = read_bounded(input, limits.max_file_bytes).map_err(|error| {
        if error.downcast_ref::<InputTooLarge>().is_some() {
            ExitFailure::Protocol(error)
        } else {
            ExitFailure::Io(error)
        }
    })?;
    let request = decode_request(&input_bytes, &limits).map_err(|error| {
        ExitFailure::Protocol(anyhow!("decoding request {}: {error}", input.display()))
    })?;

    let records = match request.operation {
        0 => request
            .records
            .iter()
            .map(|record| ResponseRecord {
                id: record.id,
                result_code: 0,
                output: record.payload.clone(),
            })
            .collect(),
        1 => evaluate_records(&request.records, &limits)?,
        operation => {
            return Err(ExitFailure::Protocol(anyhow!(
                "request decoder accepted unsupported operation {operation}"
            )))
        }
    };

    let response = encode_response(&request, &records, &limits)
        .map_err(|error| ExitFailure::Protocol(anyhow!("encoding response: {error}")))?;
    write_fresh(output, &response).map_err(ExitFailure::Io)
}

fn evaluate_records(
    records: &[RequestRecord],
    limits: &Limits,
) -> Result<Vec<ResponseRecord>, ExitFailure> {
    records
        .iter()
        .map(|record| {
            let block = decode_block(&record.payload, limits).map_err(|error| {
                ExitFailure::Protocol(anyhow!("decoding block record {}: {error}", record.id))
            })?;
            let result = evaluate(&block).map_err(|error| {
                ExitFailure::Io(anyhow!("evaluating block record {}: {error:#}", record.id))
            })?;
            Ok(ResponseRecord {
                id: record.id,
                result_code: result.as_u32(),
                output: Vec::new(),
            })
        })
        .collect()
}

fn run_upstream_export(root: &Path, output: &Path) -> Result<(), ExitFailure> {
    let export = export_upstream_cases(root)
        .with_context(|| format!("loading upstream fixture corpus from {}", root.display()))
        .map_err(ExitFailure::Io)?;
    let encoded = serde_json::to_vec(&export)
        .context("encoding upstream fixture export")
        .map_err(ExitFailure::Io)?;
    if encoded.len() > MAX_UPSTREAM_EXPORT_BYTES {
        return Err(ExitFailure::Io(anyhow!(
            "upstream export is {} bytes, above {} byte cap",
            encoded.len(),
            MAX_UPSTREAM_EXPORT_BYTES
        )));
    }
    write_fresh(output, &encoded).map_err(ExitFailure::Io)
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
