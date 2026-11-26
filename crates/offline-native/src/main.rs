use std::{
    env,
    ffi::OsString,
    fs::{File, OpenOptions},
    io::{Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

use offline_native::{OfflineSeedDto, OfflineValidator};

const MAX_BLOCK_BYTES: usize = 2_000_000;
const MAX_SEED_BYTES: usize = 256 * 1024 * 1024;
const MAX_OUTPUT_BYTES: usize = 256 * 1024 * 1024;

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("offline-native: {error}");
            ExitCode::from(2)
        }
    }
}
fn run() -> Result<(), String> {
    let mut argv = env::args_os().skip(1);
    let command = argv.next().ok_or_else(|| {
        "expected `validate --worker PATH --seed PATH --block PATH --received-at UNIX_SECONDS --output PATH`"
            .to_owned()
    })?;
    if command.to_str() != Some("validate") {
        return Err(
            "expected `validate --worker PATH --seed PATH --block PATH --received-at UNIX_SECONDS --output PATH`"
                .to_owned(),
        );
    }
    let arguments = Arguments::parse(argv)?;
    let raw_block = read_bounded(&arguments.block, MAX_BLOCK_BYTES)?;
    let seed_bytes = read_bounded(&arguments.seed, MAX_SEED_BYTES)?;
    let seed: OfflineSeedDto = serde_json::from_slice(&seed_bytes).map_err(|error| {
        format!(
            "decoding strict offline seed {}: {error}",
            arguments.seed.display()
        )
    })?;
    let outcome =
        OfflineValidator::new(arguments.worker).validate(raw_block, seed, arguments.received_at);
    let bytes = serde_json::to_vec(&outcome)
        .map_err(|error| format!("encoding offline validation outcome: {error}"))?;
    if bytes.len() > MAX_OUTPUT_BYTES {
        return Err(format!(
            "offline validation outcome exceeds {MAX_OUTPUT_BYTES}-byte output bound"
        ));
    }
    let mut output = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&arguments.output)
        .map_err(|error| format!("creating {}: {error}", arguments.output.display()))?;
    output
        .write_all(&bytes)
        .map_err(|error| format!("writing {}: {error}", arguments.output.display()))?;
    output
        .sync_all()
        .map_err(|error| format!("syncing {}: {error}", arguments.output.display()))
}

struct Arguments {
    worker: PathBuf,
    seed: PathBuf,
    block: PathBuf,
    received_at: u64,
    output: PathBuf,
}

impl Arguments {
    fn parse(arguments: impl Iterator<Item = OsString>) -> Result<Self, String> {
        let mut worker = None;
        let mut seed = None;
        let mut block = None;
        let mut received_at = None;
        let mut output = None;
        let mut arguments = arguments;
        while let Some(flag) = arguments.next() {
            let flag = flag
                .to_str()
                .ok_or_else(|| "CLI flag is not valid UTF-8".to_owned())?;
            let value = arguments
                .next()
                .ok_or_else(|| format!("{flag} requires a value"))?;
            match flag {
                "--worker" => set_once(&mut worker, PathBuf::from(value), flag)?,
                "--seed" => set_once(&mut seed, PathBuf::from(value), flag)?,
                "--block" => set_once(&mut block, PathBuf::from(value), flag)?,
                "--received-at" => {
                    let text = value
                        .to_str()
                        .ok_or_else(|| "--received-at is not valid UTF-8".to_owned())?;
                    let parsed = text
                        .parse()
                        .map_err(|error| format!("invalid --received-at {text:?}: {error}"))?;
                    set_once(&mut received_at, parsed, flag)?;
                }
                "--output" => set_once(&mut output, PathBuf::from(value), flag)?,
                _ => return Err(format!("unknown flag {flag:?}")),
            }
        }
        Ok(Self {
            worker: worker.ok_or_else(|| "missing --worker".to_owned())?,
            seed: seed.ok_or_else(|| "missing --seed".to_owned())?,
            block: block.ok_or_else(|| "missing --block".to_owned())?,
            received_at: received_at.ok_or_else(|| "missing --received-at".to_owned())?,
            output: output.ok_or_else(|| "missing --output".to_owned())?,
        })
    }
}

fn set_once<T>(slot: &mut Option<T>, value: T, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() {
        Err(format!("duplicate {flag}"))
    } else {
        Ok(())
    }
}

fn read_bounded(path: &Path, max_bytes: usize) -> Result<Vec<u8>, String> {
    let read_limit = max_bytes
        .checked_add(1)
        .ok_or_else(|| "CLI file bound overflowed".to_owned())?;
    let file = File::open(path).map_err(|error| format!("opening {}: {error}", path.display()))?;
    let mut bytes = Vec::new();
    file.take(u64::try_from(read_limit).map_err(|_| "CLI file bound does not fit u64".to_owned())?)
        .read_to_end(&mut bytes)
        .map_err(|error| format!("reading {}: {error}", path.display()))?;
    if bytes.len() > max_bytes {
        return Err(format!(
            "{} exceeds {max_bytes}-byte input bound",
            path.display()
        ));
    }
    Ok(bytes)
}
