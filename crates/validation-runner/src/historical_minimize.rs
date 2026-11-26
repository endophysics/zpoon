//! Byte-removal minimization against fresh genesis-derived candidate/source runs.

use crate::{
    historical_corpus,
    historical_io::{fresh_file, read_line, sha256_file, write_json},
    historical_replay::{self, inventory_files, number, string, Options},
};
use validation_core::historical::{resolve_corpus_path, LoadedProfile, MAX_BLOCK_BYTES};
use anyhow::{ensure, Context, Result};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    fs::{self, File},
    io::{BufReader, BufWriter, Write},
    path::{Path, PathBuf},
    time::Instant,
};

const RECORD_LIMIT: usize = 4 * 1024 * 1024;

enum Target {
    Fuzz { metadata: PathBuf, raw: PathBuf },
    Control { name: String, raw: PathBuf },
    Block { height: u64, raw: PathBuf },
}

impl Target {
    fn load(case: &Path, document: &Value) -> Result<Self> {
        let progress = document.get("progress").context("failure progress missing")?;
        if let Some(name) = progress.get("control").and_then(Value::as_str) {
            if name.starts_with("fuzz-") {
                ensure!(name.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'-'), "invalid fuzz name");
                let metadata = PathBuf::from("inputs/fuzz").join(format!("{name}.json"));
                let value = read_json(&case.join(&metadata))?;
                let candidate = value.get("candidate").context("retained fuzz candidate missing")?;
                let raw = PathBuf::from("inputs").join(string(candidate, "path")?);
                resolve_corpus_path(case, raw.to_str().context("non-UTF8 candidate path")?)?;
                return Ok(Self::Fuzz { metadata, raw });
            }
            let row = find_row(&case.join("inputs/corpus/controls.index.jsonl"), |row| {
                row.get("name").and_then(Value::as_str) == Some(name)
            })?;
            return Ok(Self::Control {
                name: name.to_owned(), raw: PathBuf::from("inputs/corpus").join(string(&row, "path")?),
            });
        }
        let height = number(progress, "attemptedHeight")?;
        ensure!(height > 0, "configured genesis is immutable during minimization");
        let row = find_row(&case.join("inputs/corpus/prefix.index.jsonl"), |row| {
            row.get("height").and_then(Value::as_u64) == Some(height)
        })?;
        Ok(Self::Block { height, raw: PathBuf::from("inputs/corpus").join(string(&row, "path")?) })
    }

    fn raw(&self) -> &Path {
        match self { Self::Fuzz { raw, .. } | Self::Control { raw, .. } | Self::Block { raw, .. } => raw }
    }

    fn mutable_paths(&self) -> BTreeSet<PathBuf> {
        let mut paths = BTreeSet::from([self.raw().to_path_buf()]);
        match self {
            Self::Fuzz { metadata, .. } => { paths.insert(metadata.clone()); }
            Self::Control { .. } => {
                paths.insert("inputs/corpus/controls.index.jsonl".into());
                paths.insert("inputs/corpus/manifest.json".into());
            }
            Self::Block { .. } => {
                paths.insert("inputs/corpus/prefix.index.jsonl".into());
                paths.insert("inputs/corpus/manifest.json".into());
            }
        }
        paths
    }

    fn replace(&self, original: &Path, variant: &Path, raw: &[u8], hash: &str) -> Result<()> {
        let destination = variant.join(self.raw());
        fs::create_dir_all(destination.parent().context("candidate has no parent directory")?)?;
        fresh_file(&destination)?.write_all(raw)?;
        match self {
            Self::Fuzz { metadata, .. } => {
                let mut value = read_json(&original.join(metadata))?;
                value["candidate"]["rawSha256"] = json!(hash);
                write_json(&variant.join(metadata), &value)?;
            }
            Self::Control { name, .. } => {
                let relative = "inputs/corpus/controls.index.jsonl";
                replace_index(&original.join(relative), &variant.join(relative), hash, |row| {
                    row.get("name").and_then(Value::as_str) == Some(name.as_str())
                })?;
                self.replace_manifest(original, variant, "controlsSha256", relative)?;
            }
            Self::Block { height, .. } => {
                let relative = "inputs/corpus/prefix.index.jsonl";
                replace_index(&original.join(relative), &variant.join(relative), hash, |row| {
                    row.get("height").and_then(Value::as_u64) == Some(*height)
                })?;
                self.replace_manifest(original, variant, "indexSha256", relative)?;
            }
        }
        Ok(())
    }

    fn replace_manifest(&self, original: &Path, variant: &Path, field: &str, index: &str) -> Result<()> {
        let relative = "inputs/corpus/manifest.json";
        let mut manifest = read_json(&original.join(relative))?;
        manifest[field] = json!(sha256_file(&variant.join(index))?);
        write_json(&variant.join(relative), &manifest)
    }
}

fn read_json(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&historical_corpus::read_bounded(path, RECORD_LIMIT)?)?)
}

fn find_row(path: &Path, predicate: impl Fn(&Value) -> bool) -> Result<Value> {
    let mut input = BufReader::new(File::open(path)?);
    while let Some(line) = read_line(&mut input, RECORD_LIMIT)? {
        let value = serde_json::from_slice(&line)?;
        if predicate(&value) { return Ok(value); }
    }
    anyhow::bail!("retained target is absent from {}", path.display())
}

fn replace_index(source: &Path, destination: &Path, hash: &str, predicate: impl Fn(&Value) -> bool) -> Result<()> {
    let mut input = BufReader::new(File::open(source)?);
    let mut output = BufWriter::new(fresh_file(destination)?);
    let mut replaced = 0;
    while let Some(line) = read_line(&mut input, RECORD_LIMIT)? {
        let mut value: Value = serde_json::from_slice(&line)?;
        if predicate(&value) {
            value["rawSha256"] = json!(hash);
            serde_json::to_writer(&mut output, &value)?;
            replaced += 1;
        } else { output.write_all(&line)?; }
        output.write_all(b"\n")?;
    }
    ensure!(replaced == 1, "minimization must replace exactly one retained candidate binding");
    output.flush()?;
    Ok(())
}

fn link_inputs(original: &Path, directory: &Path, variant: &Path, skip: &BTreeSet<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(directory)? {
        let path = entry?.path();
        let relative = path.strip_prefix(original)?;
        let metadata = fs::symlink_metadata(&path)?;
        ensure!(!metadata.file_type().is_symlink(), "retained inputs contain a symbolic link");
        let destination = variant.join(relative);
        if metadata.is_dir() {
            fs::create_dir_all(&destination)?;
            link_inputs(original, &path, variant, skip)?;
        } else {
            ensure!(metadata.is_file(), "retained inputs contain a special file");
            if skip.contains(relative) { continue; }
            if fs::hard_link(&path, &destination).is_err() { fs::copy(&path, &destination)?; }
        }
    }
    Ok(())
}

fn variant_case(original: &Path, destination: &Path, document: &Value, target: &Target,
    raw: &[u8], original_case_hash: &str) -> Result<()> {
    fs::create_dir(destination)?;
    fs::create_dir(destination.join("inputs"))?;
    link_inputs(original, &original.join("inputs"), destination, &target.mutable_paths())?;
    let hash = hex::encode(Sha256::digest(raw));
    target.replace(original, destination, raw, &hash)?;
    {
        let mut inventory = BufWriter::new(fresh_file(&destination.join("input-files.jsonl"))?);
        inventory_files(destination, &destination.join("inputs"), &mut inventory)?;
        inventory.flush()?;
    }
    let mut value = document.clone();
    value["status"] = json!("minimized_not_promoted");
    value["progress"]["rawSha256"] = json!(hash);
    value["inputInventorySha256"] = json!(sha256_file(&destination.join("input-files.jsonl"))?);
    value["minimization"] = json!({"originalCaseSha256":original_case_hash,
        "ancestry":"all original parent blocks and bindings retained unchanged",
        "operation":"candidate byte removal; no proof or PoW bypass", "unqualifiedVariant":true});
    write_json(&destination.join("retained-case.json"), &value)
}

fn decision_signature(event: &Value) -> Option<Value> {
    let candidate = event.get("candidate")?;
    let outcome = candidate.get("outcome")?.as_str()?;
    if !matches!(outcome, "accepted" | "rejected") { return None; }
    let response = candidate.get("response")?;
    let references = event.get("references")?.as_array()?;
    if references.is_empty() { return None; }
    let mut sources = Vec::with_capacity(references.len());
    for source in references {
        if !matches!(source.get("outcome")?.as_str()?, "accepted" | "rejected") { return None; }
        sources.push(json!({"outcome":source.get("outcome"),"code":source.get("code"),
            "stage":source.get("stage"),"blockHash":source.get("blockHash"),"height":source.get("height")}));
    }
    Some(json!({"candidate":{"outcome":outcome,"stage":response.get("stage"),
        "reasonCode":response.get("reasonCode"),"failedNativeKind":candidate.get("failedNativeKind"),
        "blockHash":response.get("blockHash"),"height":response.get("height")},"sources":sources}))
}

fn matches_failure_target(progress: &Value, event: &Value) -> bool {
    if event.get("height").and_then(Value::as_u64) != progress.get("attemptedHeight").and_then(Value::as_u64) {
        return false;
    }
    match progress.get("control").and_then(Value::as_str) {
        Some(name) => event.get("name").and_then(Value::as_str) == Some(name)
            || event.get("control").and_then(|control| control.get("name")).and_then(Value::as_str) == Some(name),
        None => event.get("kind").and_then(Value::as_str) == Some("block"),
    }
}

fn failure_signature(case: &Path) -> Result<Option<Value>> {
    let failure_path = case.join("failure.json");
    if !failure_path.is_file() { return Ok(None); }
    let failure = read_json(&failure_path)?;
    let progress = failure.get("progress").context("failure progress missing")?;
    let height = progress.get("attemptedHeight").and_then(Value::as_u64);
    let phase = string(progress, "phase")?;
    let phase = match phase { "remined_consensus_fuzz" | "retained_fuzz_reproduction" => "consensus_fuzz", phase => phase };
    let error = string(&failure, "error")?;
    let error_class = if phase == "consensus_fuzz" && (error.starts_with("re-mined fuzz case")
        || error == "retained fuzz candidate remains a differential mismatch") {
        "consensus_fuzz_mismatch"
    } else { error.split_once("; see ").map(|(message, _)| message).unwrap_or(error) };
    let mut events = BufReader::new(File::open(case.join("events.jsonl"))?);
    let mut last = None;
    while let Some(line) = read_line(&mut events, RECORD_LIMIT)? {
        let event: Value = serde_json::from_slice(&line)?;
        if height.is_some() && matches_failure_target(progress, &event) {
            if let Some(signature) = decision_signature(&event) { last = Some(signature); }
        }
    }
    Ok(last.map(|decision| json!({"phase":phase,"height":height,"control":progress.get("control"),
        "errorClass":error_class,"decision":decision})))
}

fn replay(options: &Options, case: &Path, output: &Path) -> Result<Option<Value>> {
    let mut trial = options.clone();
    trial.output = output.to_path_buf();
    trial.retained_case = Some(case.to_path_buf());
    trial.stop_height = None;
    trial.fuzz_seconds = 0;
    trial.qualification = false;
    let result = historical_replay::execute(trial);
    let outcome_path = output.parent().context("replay output has no parent")?
        .join(format!("{}.outcome.json", output.file_name().context("replay output has no name")?.to_string_lossy()));
    write_json(&outcome_path, &json!({"completed":result.is_ok(),
        "error":result.as_ref().err().map(|error| format!("{error:#}")),
        "operationalFailuresAreNotConsensusNegatives":true}))?;
    match result {
        Ok(()) => Ok(None),
        Err(error) => failure_signature(output).with_context(|| format!("reading retained trial failure after {error:#}")),
    }
}

pub(crate) fn run(root: PathBuf, args: &[String]) -> Result<()> {
    if args == ["--help"] {
        println!("cargo xtask history-minimize --case RETAINED --profile FILE --adapter ERA --legacy-adapter PHGR --worker LEAN --params DIR --source-archives DIR --output FRESH [--root REPOSITORY] [--canopy-adapter ZEBRA] [--max-trials N] [--deadline-secs N]\nReconstructs every trial from the same original genesis and parent history. Only the failing candidate's bytes can shrink; a trial must preserve the actual typed candidate/source failure signature. Original failures and every trial remain retained and unpromoted.");
        return Ok(());
    }
    let mut filtered = Vec::new();
    let mut max_trials = None;
    let mut arguments = args.iter();
    while let Some(argument) = arguments.next() {
        if argument == "--max-trials" {
            ensure!(max_trials.is_none(), "duplicate --max-trials");
            max_trials = Some(arguments.next().context("--max-trials needs a value")?.parse::<usize>()?);
        } else { filtered.push(argument.clone()); }
    }
    let max_trials = max_trials.unwrap_or(32);
    ensure!((1..=10_000).contains(&max_trials), "--max-trials must be in 1..=10000");
    let options = historical_replay::parse_options(root, &filtered, false)?;
    ensure!(options.stop_height.is_none() && options.fuzz_seconds == 0, "minimization fixes the original endpoint and disables new fuzz generation");
    let case = options.retained_case.as_ref().context("minimization requires --case")?.canonicalize()?;
    ensure!(!options.output.exists(), "--output must be fresh");
    for ancestor in options.output.ancestors() {
        ensure!(ancestor.canonicalize().ok().as_ref() != Some(&case), "minimization cannot write inside the original case");
    }
    let profile = LoadedProfile::load(&options.profile)?;
    let identities = historical_replay::identities(&options, &profile)?;
    let document = historical_replay::verify_case(&case, &identities)?;
    ensure!(string(&document, "status")? == "failure" || string(&document, "status")? == "minimized_not_promoted",
        "minimization requires an original failure or an explicitly unpromoted variant");
    let expected = failure_signature(&case)?.context("case has no retained typed candidate/source failure; retain and replay process failures without relabeling them consensus negatives")?;
    let target = Target::load(&case, &document)?;
    let raw_path = resolve_corpus_path(&case, target.raw().to_str().context("non-UTF8 candidate path")?)?;
    let mut best = historical_corpus::read_bounded(&raw_path, MAX_BLOCK_BYTES)?;
    let original_bytes = best.len();
    let original_case_hash = sha256_file(&case.join("retained-case.json"))?;
    fs::create_dir_all(options.output.join("trials"))?;
    let baseline = options.output.join("baseline");
    ensure!(replay(&options, &case, &baseline)?.as_ref() == Some(&expected), "original typed failure did not reproduce; no minimization or promotion is permitted");
    let mut selected = case.clone();
    let mut granularity = 2_usize;
    let mut trials = 0_usize;
    let mut observations = BufWriter::new(fresh_file(&options.output.join("trials.jsonl"))?);
    while best.len() > 1 && trials < max_trials && Instant::now() < options.deadline {
        let chunk = best.len().div_ceil(granularity);
        let mut reduced = false;
        for start in (0..best.len()).step_by(chunk) {
            if trials == max_trials || Instant::now() >= options.deadline { break; }
            let end = start.saturating_add(chunk).min(best.len());
            if end - start == best.len() { continue; }
            let mut raw = Vec::with_capacity(best.len() - (end - start));
            raw.extend_from_slice(&best[..start]);
            raw.extend_from_slice(&best[end..]);
            let directory = options.output.join("trials").join(format!("{trials:06}"));
            fs::create_dir(&directory)?;
            let variant = directory.join("case");
            variant_case(&case, &variant, &document, &target, &raw, &original_case_hash)?;
            let observed = replay(&options, &variant, &directory.join("replay"))?;
            let preserved = observed.as_ref() == Some(&expected);
            serde_json::to_writer(&mut observations, &json!({"trial":trials,"removedStart":start,"removedEnd":end,
                "candidateBytes":raw.len(),"rawSha256":hex::encode(Sha256::digest(&raw)),
                "preservedTypedFailure":preserved,"observed":observed,"case":variant}))?;
            observations.write_all(b"\n")?;
            observations.flush()?;
            trials += 1;
            if preserved {
                best = raw;
                selected = directory.join("replay");
                granularity = granularity.saturating_sub(1).max(2);
                reduced = true;
                break;
            }
        }
        if !reduced {
            if granularity >= best.len() { break; }
            granularity = granularity.saturating_mul(2).min(best.len());
        }
    }
    historical_replay::verify_case(&case, &identities)?;
    ensure!(sha256_file(&case.join("retained-case.json"))? == original_case_hash, "original case document changed");
    ensure!(historical_replay::identities(&options, &profile)? == identities, "minimization runtime identities changed");
    write_json(&options.output.join("minimization.json"), &json!({"schemaVersion":2,"status":"minimized_not_promoted",
        "originalCase":case,"originalCaseSha256":original_case_hash,"selectedCase":selected,
        "originalBytes":original_bytes,"selectedBytes":best.len(),"smallerCandidateFound":best.len()<original_bytes,
        "trials":trials,"maxTrials":max_trials,"deadlineReached":Instant::now()>=options.deadline,
        "failureSignature":expected,"identities":identities,"originalFailureNeverPromoted":true,
        "ancestry":"unchanged original genesis and every original block through the fixed parent",
        "operator":"contiguous candidate-byte removal; genuine normal validation for every trial"}))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn previous_same_height_control_is_not_a_failure_witness() {
        let progress = json!({"attemptedHeight":120,"control":"bad-binding"});
        assert!(!matches_failure_target(&progress, &json!({"kind":"consensus_control","height":120,
            "control":{"name":"bad-proof"}})));
        assert!(!matches_failure_target(&progress, &json!({"kind":"block","height":120})));
        assert!(matches_failure_target(&progress, &json!({"kind":"consensus_control","height":120,
            "control":{"name":"bad-binding"}})));
    }

    #[test]
    fn operational_provider_is_not_a_consensus_signature() {
        let event = json!({"candidate":{"outcome":"rejected","response":{"stage":"prepare","reasonCode":"amount"}},
            "references":[{"outcome":"operational","code":"database-unavailable","stage":"startup"}]});
        assert!(decision_signature(&event).is_none());
        let event = json!({"candidate":{"outcome":"operational","response":{"reason":"missing receipt"}},
            "references":[{"outcome":"rejected","code":"bad-txns","stage":"TestBlockValidity"}]});
        assert!(decision_signature(&event).is_none());
    }
}
