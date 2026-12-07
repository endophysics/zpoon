//! Streaming protocol supervision and raw or measured evidence for long historical runs.

use validation_core::lifecycle::{BoundedChild, CaptureLimits, LifecycleError};
use validation_core::historical::HISTORICAL_HEADER_CAPACITY;
use anyhow::{anyhow, bail, ensure, Context, Result};
use serde::{de::{MapAccess, SeqAccess, Visitor}, Deserialize, Deserializer, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    fs::{self, File, OpenOptions},
    io::{BufRead, BufReader, BufWriter, Read, Write},
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
};

pub(crate) const FRAME_LIMIT: usize = 64 * 1024 * 1024;
pub(crate) const COMPONENTS: [&str; 12] = [
    "headers", "utxos", "sproutAnchors", "sproutNullifiers", "saplingAnchors",
    "saplingNullifiers", "historyPeaks", "prefix",
    "orchardAnchors", "orchardNullifiers", "ironwoodAnchors", "ironwoodNullifiers",
];

fn snapshot_components(state: &Value) -> Result<&'static [&'static str]> {
    let era = state.get("era").and_then(Value::as_str).context("snapshot era missing")?;
    let components = match era {
        "nu6_3" | "nu7" => &COMPONENTS[..],
        "nu5" | "nu6" | "nu6_1" | "nu6_2" => &COMPONENTS[..10],
        _ => &COMPONENTS[..8],
    };
    let expected_inactive: &[&str] = match era {
        "nu6_3" | "nu7" => &[],
        "nu5" | "nu6" | "nu6_1" | "nu6_2" => &["ironwood"],
        _ => &["orchard", "ironwood"],
    };
    ensure!(
        state.get("inactiveComponents").and_then(Value::as_array).is_some_and(|actual| {
            actual.len() == expected_inactive.len()
                && actual.iter().zip(expected_inactive).all(|(actual, expected)| actual.as_str() == Some(*expected))
        }),
        "{era} snapshot has noncanonical inactive components"
    );
    if matches!(era, "nu6_3" | "nu7") {
        let root = state.get("saplingRoot").and_then(Value::as_str)
            .context("NU6.3/NU7 snapshot omits Sapling root")?;
        ensure!(root.len() == 64 && root.bytes().all(|byte| byte.is_ascii_hexdigit()),
            "NU6.3/NU7 snapshot has a noncanonical Sapling root");
        let frontier = state.get("saplingFrontier").and_then(Value::as_str)
            .context("NU6.3/NU7 snapshot omits Sapling frontier")?;
        ensure!(frontier.len() % 2 == 0 && frontier.bytes().all(|byte| byte.is_ascii_hexdigit()),
            "NU6.3/NU7 snapshot has a noncanonical Sapling frontier");
        state.get("saplingLeafCount").and_then(Value::as_u64)
            .context("NU6.3/NU7 snapshot omits Sapling leaf count")?;
        state.get("saplingValueBalance").and_then(Value::as_u64)
            .context("NU6.3/NU7 snapshot omits Sapling value balance")?;
        let root = state.get("ironwoodRoot").and_then(Value::as_str)
            .context("NU6.3/NU7 snapshot omits Ironwood root")?;
        ensure!(root.len() == 64 && root.bytes().all(|byte| byte.is_ascii_hexdigit()),
            "NU6.3/NU7 snapshot has a noncanonical Ironwood root");
        let frontier = state.get("ironwoodFrontier").and_then(Value::as_str)
            .context("NU6.3/NU7 snapshot omits Ironwood frontier")?;
        ensure!(frontier.len() % 2 == 0 && frontier.bytes().all(|byte| byte.is_ascii_hexdigit()),
            "NU6.3/NU7 snapshot has a noncanonical Ironwood frontier");
        state.get("ironwoodLeafCount").and_then(Value::as_u64)
            .context("NU6.3/NU7 snapshot omits Ironwood leaf count")?;
        state.get("ironwoodValueBalance").and_then(Value::as_u64)
            .context("NU6.3/NU7 snapshot omits Ironwood value balance")?;
        let history = state.get("history").and_then(Value::as_object)
            .context("NU6.3/NU7 snapshot omits history metadata")?;
        history.get("branchId").and_then(Value::as_u64)
            .context("NU6.3/NU7 history omits branch ID")?;
        let history_root = history.get("root").and_then(Value::as_str)
            .context("NU6.3/NU7 history omits root")?;
        ensure!(history_root.len() == 64 && history_root.bytes().all(|byte| byte.is_ascii_hexdigit()),
            "NU6.3/NU7 history has a noncanonical root");
    }
    ensure!(
        state.get("nsmValueBalance").and_then(Value::as_i64).is_some_and(|value| value >= 0),
        "snapshot lacks a nonnegative logical NSM value balance"
    );
    Ok(components)
}

fn validate_snapshot_entry(component: &str, entry: &Value) -> Result<()> {
    if component != "sproutAnchors" {
        return Ok(());
    }
    let tree = entry.as_object().context("Sprout anchor entry must be an object")?;
    ensure!(tree.len() == 3 && tree.contains_key("root") && tree.contains_key("frontier")
        && tree.contains_key("leafCount"), "Sprout anchor entry must contain exactly root, frontier, and leafCount");
    let root = tree.get("root").and_then(Value::as_str).context("Sprout anchor root must be a string")?;
    ensure!(root.len() == 64 && root.bytes().all(|byte| byte.is_ascii_hexdigit()),
        "Sprout anchor root must be canonical Hash32 text");
    let frontier = tree.get("frontier").and_then(Value::as_str).context("Sprout anchor frontier must be a string")?;
    ensure!(frontier.len() % 2 == 0 && frontier.bytes().all(|byte| byte.is_ascii_hexdigit()),
        "Sprout anchor frontier must be canonical hex text");
    tree.get("leafCount").and_then(Value::as_u64).context("Sprout anchor leaf count must be unsigned")?;
    Ok(())
}

struct StrictValue(Value);

impl<'de> Deserialize<'de> for StrictValue {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
        decoder.deserialize_any(StrictVisitor)
    }
}

struct StrictVisitor;

impl<'de> Visitor<'de> for StrictVisitor {
    type Value = StrictValue;

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("JSON with unique object keys")
    }

    fn visit_unit<E: serde::de::Error>(self) -> std::result::Result<Self::Value, E> {
        Ok(StrictValue(Value::Null))
    }

    fn visit_bool<E: serde::de::Error>(self, value: bool) -> std::result::Result<Self::Value, E> {
        Ok(StrictValue(Value::Bool(value)))
    }

    fn visit_i64<E: serde::de::Error>(self, value: i64) -> std::result::Result<Self::Value, E> {
        Ok(StrictValue(Value::from(value)))
    }

    fn visit_u64<E: serde::de::Error>(self, value: u64) -> std::result::Result<Self::Value, E> {
        Ok(StrictValue(Value::from(value)))
    }

    fn visit_f64<E: serde::de::Error>(self, value: f64) -> std::result::Result<Self::Value, E> {
        serde_json::Number::from_f64(value).map(|value| StrictValue(Value::Number(value)))
            .ok_or_else(|| E::custom("non-finite JSON number"))
    }

    fn visit_str<E: serde::de::Error>(self, value: &str) -> std::result::Result<Self::Value, E> {
        self.visit_string(value.to_owned())
    }

    fn visit_string<E: serde::de::Error>(self, value: String) -> std::result::Result<Self::Value, E> {
        Ok(StrictValue(Value::String(value)))
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut input: A) -> std::result::Result<Self::Value, A::Error> {
        let mut values = Vec::new();
        while let Some(StrictValue(value)) = input.next_element()? { values.push(value); }
        Ok(StrictValue(Value::Array(values)))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut input: A) -> std::result::Result<Self::Value, A::Error> {
        let mut values = serde_json::Map::new();
        while let Some(key) = input.next_key::<String>()? {
            match values.entry(key) {
                serde_json::map::Entry::Vacant(entry) => { entry.insert(input.next_value::<StrictValue>()?.0); }
                serde_json::map::Entry::Occupied(entry) => {
                    return Err(serde::de::Error::custom(format!("duplicate JSON object key: {}", entry.key())));
                }
            }
        }
        Ok(StrictValue(Value::Object(values)))
    }
}

pub(crate) fn fresh_file(path: &Path) -> Result<File> {
    Ok(OpenOptions::new().create_new(true).write(true).open(path)
        .with_context(|| format!("creating {}", path.display()))?)
}

pub(crate) fn write_json(path: &Path, value: &impl Serialize) -> Result<()> {
    let mut file = BufWriter::new(fresh_file(path)?);
    serde_json::to_writer_pretty(&mut file, value)?;
    file.write_all(b"\n")?;
    file.flush()?;
    Ok(())
}

pub(crate) fn sha256_file(path: &Path) -> Result<String> {
    let mut file = File::open(path)?;
    let mut digest = Sha256::new();
    let mut buffer = [0u8; 65_536];
    loop {
        let read = file.read(&mut buffer)?;
        if read == 0 { break; }
        digest.update(&buffer[..read]);
    }
    Ok(hex::encode(digest.finalize()))
}

pub(crate) fn read_line(reader: &mut impl BufRead, maximum: usize) -> Result<Option<Vec<u8>>> {
    let mut line = Vec::new();
    let count = reader.take((maximum as u64) + 1).read_until(b'\n', &mut line)?;
    if count == 0 { return Ok(None); }
    ensure!(count <= maximum && line.ends_with(b"\n") && !line.ends_with(b"\r\n"),
        "oversized or noncanonical LF record");
    line.pop();
    Ok(Some(line))
}

const DIAGNOSTIC_PREVIEW_BYTES: usize = 4096;

struct HashingWriter<W> {
    inner: W,
    digest: Sha256,
    bytes: u64,
}

impl<W> HashingWriter<W> {
    fn new(inner: W) -> Self {
        Self { inner, digest: Sha256::new(), bytes: 0 }
    }

    fn finish(self) -> (W, String, u64) {
        (self.inner, hex::encode(self.digest.finalize()), self.bytes)
    }
}

impl<W: Write> Write for HashingWriter<W> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let written = self.inner.write(bytes)?;
        self.digest.update(&bytes[..written]);
        self.bytes = self.bytes.checked_add(written as u64)
            .ok_or_else(|| std::io::Error::other("snapshot byte count overflow"))?;
        Ok(written)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.inner.flush()
    }
}

struct DiagnosticWriter {
    digest: Sha256,
    bytes: u64,
    preview: Vec<u8>,
}

impl DiagnosticWriter {
    fn new() -> Self {
        Self { digest: Sha256::new(), bytes: 0, preview: Vec::with_capacity(DIAGNOSTIC_PREVIEW_BYTES) }
    }

    fn finish(self) -> Value {
        json!({"bytes":self.bytes,"sha256":hex::encode(self.digest.finalize()),
            "jsonPrefix":String::from_utf8_lossy(&self.preview),"truncated":self.bytes>self.preview.len() as u64})
    }
}

impl Write for DiagnosticWriter {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.digest.update(bytes);
        self.bytes = self.bytes.checked_add(bytes.len() as u64)
            .ok_or_else(|| std::io::Error::other("diagnostic byte count overflow"))?;
        let remaining = DIAGNOSTIC_PREVIEW_BYTES.saturating_sub(self.preview.len());
        self.preview.extend_from_slice(&bytes[..bytes.len().min(remaining)]);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn summarize_json(value: &Value) -> Result<Value> {
    let mut writer = DiagnosticWriter::new();
    serde_json::to_writer(&mut writer, value)?;
    Ok(writer.finish())
}

fn summarize_line(line: Option<&[u8]>) -> Result<Value> {
    match line {
        Some(line) => {
            let mut writer = DiagnosticWriter::new();
            writer.write_all(line)?;
            Ok(writer.finish())
        }
        None => Ok(Value::Null),
    }
}

const FAILURE_TAIL_BYTES: usize = 64 * 1024;

enum RequestLog {
    File(BufWriter<File>),
    Digest(Sha256),
}

pub(crate) struct Session {
    label: String,
    child: Option<BoundedChild>,
    input: RequestLog,
    frames: Option<BufWriter<File>>,
    input_bytes: u64,
    stdout_consumed: u64,
    sequence: u64,
    log_root: PathBuf,
    observation_path: PathBuf,
}

impl Session {
    pub(crate) fn spawn(
        run: &Path,
        label: &str,
        executable: &Path,
        arguments: &[String],
        cwd: &Path,
        deadline: Instant,
        measure_io: bool,
    ) -> Result<Self> {
        ensure!(!label.is_empty() && label.bytes().all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_')),
            "invalid process evidence label");
        let log_root = run.join("logs");
        fs::create_dir_all(&log_root)?;
        fs::create_dir_all(run.join("processes"))?;
        let (input, frames, output_files) = if measure_io {
            (RequestLog::Digest(Sha256::new()), None, None)
        } else {
            fs::create_dir_all(run.join("frames"))?;
            let output = fresh_file(&log_root.join(format!("{label}.stdout.raw")))?;
            let error = fresh_file(&log_root.join(format!("{label}.stderr.raw")))?;
            let input = BufWriter::new(fresh_file(&log_root.join(format!("{label}.stdin.raw")))?);
            let frames = BufWriter::new(fresh_file(&run.join("frames").join(format!("{label}.jsonl")))?);
            (RequestLog::File(input), Some(frames), Some((output, error)))
        };
        let mut command = Command::new(executable);
        command.args(arguments).current_dir(cwd);
        let child = BoundedChild::spawn_streaming(
            &mut command, deadline, CaptureLimits::separate(FRAME_LIMIT + 8192, 4 * 1024 * 1024), output_files,
        ).map_err(lifecycle).with_context(|| format!("starting {label}"))?;
        Ok(Self { label: label.to_owned(), child: Some(child), input, frames, input_bytes: 0,
            stdout_consumed: 0, sequence: 0, log_root,
            observation_path: run.join("processes").join(format!("{label}.json")) })
    }

    pub(crate) fn send(&mut self, request: &impl Serialize) -> Result<()> {
        let bytes = serde_json::to_vec(request)?;
        ensure!(bytes.len() < FRAME_LIMIT, "{} request exceeds frame limit", self.label);
        let offset = self.input_bytes;
        match &mut self.input {
            RequestLog::File(file) => {
                file.write_all(&bytes)?;
                file.write_all(b"\n")?;
                file.flush()?;
            }
            RequestLog::Digest(digest) => {
                digest.update(&bytes);
                digest.update(b"\n");
            }
        }
        self.input_bytes = self.input_bytes.checked_add(bytes.len() as u64 + 1).context("stdin evidence offset overflow")?;
        let child = self.child.as_mut().context("process already collected")?;
        child.write_all(&bytes).map_err(lifecycle).with_context(|| format!("writing {} request", self.label))?;
        child.write_all(b"\n").map_err(lifecycle).with_context(|| format!("terminating {} request", self.label))?;
        self.record_frame("request", offset, &bytes)
    }

    pub(crate) fn receive(&mut self) -> Result<Value> {
        loop {
            let complete = {
                let child = self.child.as_mut().context("process already collected")?;
                child.observe().map_err(lifecycle).with_context(|| format!("observing {}", self.label))?;
                if let Some(end) = child.stdout().iter().position(|byte| *byte == b'\n') {
                    ensure!(end < FRAME_LIMIT, "{} response exceeds frame limit", self.label);
                    let bytes = &child.stdout()[..end];
                    ensure!(!bytes.ends_with(b"\r"), "{} emitted CRLF", self.label);
                    let response = serde_json::from_slice::<StrictValue>(bytes)
                        .with_context(|| format!("{} emitted a malformed or duplicate-key JSON response", self.label))?.0;
                    ensure!(response.get("schemaVersion").and_then(Value::as_u64) == Some(2),
                        "{} emitted the wrong protocol schema", self.label);
                    ensure!(response.get("outcome").and_then(Value::as_str).is_some(),
                        "{} response lacks a typed outcome", self.label);
                    let digest = self.frames.is_some().then(|| Sha256::digest(bytes));
                    Some((response, end, digest))
                } else {
                    ensure!(child.stdout().len() < FRAME_LIMIT, "{} unterminated response exceeds frame limit", self.label);
                    ensure!(child.status().is_none(), "{} exited before a complete response", self.label);
                    None
                }
            };
            if let Some((response, end, digest)) = complete {
                if let (Some(frames), Some(digest)) = (&mut self.frames, digest) {
                    self.sequence = self.sequence.checked_add(1).context("frame sequence overflow")?;
                    serde_json::to_writer(&mut *frames, &json!({"sequence":self.sequence,"direction":"response",
                        "offset":self.stdout_consumed,"bytes":end,"sha256":hex::encode(digest)}))?;
                    frames.write_all(b"\n")?;
                    frames.flush()?;
                }
                self.stdout_consumed = self.stdout_consumed.checked_add(end as u64 + 1).context("stdout evidence offset overflow")?;
                self.child.as_mut().context("process already collected")?.consume_streamed_output(end + 1).map_err(lifecycle)?;
                return Ok(response);
            }
            self.child.as_mut().context("process already collected")?
                .wait_for_activity(false, "historical response deadline expired").map_err(lifecycle)
                .with_context(|| format!("waiting for {}", self.label))?;
        }
    }

    pub(crate) fn call(&mut self, request: &impl Serialize) -> Result<Value> {
        self.send(request)?;
        self.receive()
    }

    pub(crate) fn protocol_bytes(&self) -> [u64; 3] {
        let [out, err] = self.child.as_ref().and_then(BoundedChild::streamed_output_bytes)
            .expect("live session has streaming counters");
        [self.input_bytes, out, err]
    }

    fn record_frame(&mut self, direction: &str, offset: u64, bytes: &[u8]) -> Result<()> {
        if let Some(frames) = &mut self.frames {
            self.sequence = self.sequence.checked_add(1).context("frame sequence overflow")?;
            serde_json::to_writer(&mut *frames, &json!({"sequence":self.sequence,"direction":direction,
                "offset":offset,"bytes":bytes.len(),"sha256":hex::encode(Sha256::digest(bytes))}))?;
            frames.write_all(b"\n")?;
            frames.flush()?;
        }
        Ok(())
    }

    pub(crate) fn close(mut self) -> Result<()> {
        let result = (|| {
            let response = self.call(&json!({"schemaVersion":2,"command":"close"}))?;
            ensure!(response.get("outcome").and_then(Value::as_str) == Some("closed"),
                "{} did not acknowledge close", self.label);
            let child = self.child.as_mut().context("process already collected")?;
            ensure!(child.finish().map_err(lifecycle)?.success(), "{} exited unsuccessfully", self.label);
            ensure!(child.stdout().is_empty(), "{} emitted unsolicited output after close", self.label);
            Ok(())
        })();
        let observation = self.persist_observation(result.is_err());
        result?;
        observation
    }

    fn persist_observation(&mut self, abort: bool) -> Result<()> {
        let Some(mut child) = self.child.take() else { return Ok(()); };
        let cleanup_error = if abort { child.abort().err().map(|error| error.detail()) } else { None };
        let observation = child.into_observation();
        let full = self.frames.is_some();
        let raw_path = |stream| full.then(|| format!("logs/{}.{stream}.raw", self.label));
        let input_sha = match &mut self.input {
            RequestLog::File(file) => {
                file.flush()?;
                sha256_file(&self.log_root.join(format!("{}.stdin.raw", self.label)))?
            }
            RequestLog::Digest(digest) => hex::encode(digest.finalize_reset()),
        };
        if let Some(frames) = &mut self.frames { frames.flush()?; }
        if !full && abort {
            for (stream, bytes) in [("stdout", &observation.stdout), ("stderr", &observation.stderr)] {
                if !bytes.is_empty() {
                    fresh_file(&self.log_root.join(format!("{}.{stream}.tail", self.label)))?
                        .write_all(&bytes[bytes.len().saturating_sub(FAILURE_TAIL_BYTES)..])?;
                }
            }
        }
        let spooled = observation.spooled.context("streaming process lost capture identities")?;
        write_json(&self.observation_path, &json!({"schemaVersion":2,"label":self.label,
            "stdin":{"path":raw_path("stdin"),"bytes":self.input_bytes,"sha256":input_sha},
            "stdout":{"path":raw_path("stdout"),"bytes":spooled.stdout_bytes,"sha256":hex::encode(spooled.stdout_sha256)},
            "stderr":{"path":raw_path("stderr"),"bytes":spooled.stderr_bytes,"sha256":hex::encode(spooled.stderr_sha256)},
            "unconsumedStdoutBytes":observation.stdout.len(),"retainedStderrWindowBytes":observation.stderr.len(),
            "exitCode":observation.exit_code,"signal":observation.signal,"stdoutClosed":observation.stdout_closed,
            "stderrClosed":observation.stderr_closed,"cleanupError":cleanup_error,
            "cleanupHandoff":observation.cleanup_handoff.as_ref().map(|handoff|handoff.is_complete())}))
    }
}

impl Drop for Session {
    fn drop(&mut self) { let _ = self.persist_observation(true); }
}

fn lifecycle(error: LifecycleError) -> anyhow::Error { anyhow!(error.detail()) }

#[derive(Serialize)]
#[serde(rename_all="camelCase")]
pub(crate) struct Snapshot {
    pub(crate) state: Value,
    pub(crate) stored_nsm_value_balance: Option<i64>,
    pub(crate) counts: Vec<u64>,
    pub(crate) directory: PathBuf,
    pub(crate) state_sha256: String,
    pub(crate) completion_sha256: String,
    pub(crate) component_sha256: Vec<String>,
    pub(crate) bytes: u64,
}

impl Snapshot {
    pub(crate) fn receipt(&self) -> Value {
        let components = COMPONENTS.iter().zip(&self.component_sha256).map(|(component, sha256)|
            json!({"component":component,"sha256":sha256})).collect::<Vec<_>>();
        let nsm_value_balance = self
            .state
            .get("nsmValueBalance")
            .expect("snapshot parser requires a logical NSM value balance");
        let mut identity = json!({"height":self.state.get("height"),"tip":self.state.get("tip"),
            "chainWork":self.state.get("chainWork"),"deferredValueBalance":self.state.get("deferredValueBalance"),
            "nsmValueBalance":nsm_value_balance});
        for field in ["ironwoodRoot", "ironwoodLeafCount", "ironwoodValueBalance"] {
            if let Some(value) = self.state.get(field) {
                identity[field] = value.clone();
            }
        }
        json!({"identity":identity,"stateSha256":self.state_sha256,"completionSha256":self.completion_sha256,
            "componentSha256":components,"counts":self.counts,"bytes":self.bytes})
    }
}

pub(crate) fn snapshot(session: &mut Session, directory: &Path) -> Result<Snapshot> {
    ensure!(!directory.exists(), "snapshot path already exists");
    fs::create_dir_all(directory)?;
    let mut begin = session.call(&json!({"schemaVersion":2,"command":"snapshot"}))?;
    ensure!(begin.get("outcome").and_then(Value::as_str) == Some("snapshot_begin"), "snapshot did not begin");
    let stored_nsm_value_balance = begin
        .get("storedNsmValueBalance")
        .map(|value| {
            value
                .as_i64()
                .filter(|value| *value >= 0)
                .context("stored NSM diagnostic is not a nonnegative signed integer")
        })
        .transpose()?;
    let state = begin.get_mut("state").context("snapshot metadata missing")?.take();
    ensure!(
        state.get("storedNsmValueBalance").is_none(),
        "stored NSM diagnostic must be outside canonical snapshot state"
    );
    let era = state.get("era").and_then(Value::as_str).context("snapshot era missing")?;
    let components = snapshot_components(&state)?;
    let deferred = state.get("deferredValueBalance").and_then(Value::as_i64)
        .filter(|value| *value >= 0).context("snapshot lacks a nonnegative deferred value balance")?;
    ensure!(matches!(era, "nu6" | "nu6_1" | "nu6_2" | "nu6_3" | "nu7") || deferred == 0,
        "pre-NU6 snapshot has deferred value");
    let tip=state.get("tip").and_then(Value::as_str).context("snapshot tip missing")?;
    ensure!(tip.len()==64 && tip.bytes().all(|byte|byte.is_ascii_hexdigit()), "noncanonical snapshot tip");
    let work=state.get("chainWork").and_then(Value::as_str).context("snapshot chain work must be an exact decimal string")?;
    ensure!(!work.is_empty() && work.len()<=128 && work.bytes().all(|byte|byte.is_ascii_digit())
        && (work=="0" || !work.starts_with('0')), "noncanonical snapshot chain work");
    let mut state_file = HashingWriter::new(BufWriter::new(fresh_file(&directory.join("state.json"))?));
    serde_json::to_writer_pretty(&mut state_file, &state)?;
    state_file.write_all(b"\n")?;
    state_file.flush()?;
    let (_, state_sha256, state_bytes) = state_file.finish();
    let mut files = Vec::with_capacity(components.len());
    for name in components {
        files.push(HashingWriter::new(BufWriter::new(fresh_file(&directory.join(format!("{name}.jsonl")))?)));
    }
    let mut counts = [0u64; COMPONENTS.len()];
    let mut ordinals = [0u64; COMPONENTS.len()];
    let mut current_component = 0;
    loop {
        let response = session.receive()?;
        match response.get("outcome").and_then(Value::as_str) {
            Some("snapshot_page") => {
                let component = response.get("component").and_then(Value::as_str).context("snapshot component missing")?;
                let index = components.iter().position(|known| *known == component).context("unknown snapshot component")?;
                ensure!(index >= current_component, "snapshot components reordered");
                current_component = index;
                ensure!(response.get("ordinal").and_then(Value::as_u64) == Some(ordinals[index]), "snapshot page reordered or duplicated");
                ordinals[index] = ordinals[index].checked_add(1).context("snapshot ordinal overflow")?;
                let entries = response.get("entries").and_then(Value::as_array).context("snapshot entries missing")?;
                ensure!(!entries.is_empty() && entries.len() <= 4096, "invalid snapshot page size");
                counts[index] = counts[index].checked_add(entries.len() as u64).context("snapshot count overflow")?;
                for entry in entries {
                    validate_snapshot_entry(component, entry)?;
                    serde_json::to_writer(&mut files[index], entry)?;
                    files[index].write_all(b"\n")?;
                }
            }
            Some("snapshot_end") => {
                let reported = response.get("counts").and_then(Value::as_object).context("snapshot completion counts missing")?;
                ensure!(reported.len() == components.len(), "snapshot completion omitted a component");
                for (index, component) in components.iter().enumerate() {
                    ensure!(reported.get(*component).and_then(Value::as_u64) == Some(counts[index]), "snapshot count mismatch for {component}");
                    files[index].flush()?;
                }
                let height = state.get("height").and_then(Value::as_u64).context("snapshot height missing")?;
                ensure!(counts[7] == height.checked_add(1).context("snapshot height overflow")?, "snapshot provenance omits original ancestry");
                let header_capacity = u64::try_from(HISTORICAL_HEADER_CAPACITY)
                    .context("historical header capacity exceeds the snapshot count domain")?;
                let contextual_header_count = height
                    .checked_add(1)
                    .context("snapshot height overflow")?
                    .min(header_capacity);
                ensure!(counts[0] == contextual_header_count, "snapshot omitted contextual headers");
                let mut completion_file = HashingWriter::new(BufWriter::new(fresh_file(&directory.join("completion.json"))?));
                serde_json::to_writer_pretty(&mut completion_file, &response)?;
                completion_file.write_all(b"\n")?;
                completion_file.flush()?;
                let (_, completion_sha256, completion_bytes) = completion_file.finish();
                let mut component_sha256 = Vec::with_capacity(components.len());
                let mut bytes = state_bytes.checked_add(completion_bytes).context("snapshot byte count overflow")?;
                for file in files {
                    let (_, sha256, component_bytes) = file.finish();
                    component_sha256.push(sha256);
                    bytes = bytes.checked_add(component_bytes).context("snapshot byte count overflow")?;
                }
                return Ok(Snapshot {
                    state,
                    stored_nsm_value_balance,
                    counts: counts[..components.len()].to_vec(),
                    directory: directory.to_path_buf(),
                    state_sha256,
                    completion_sha256,
                    component_sha256,
                    bytes,
                });
            }
            _ => bail!("snapshot stream ended operationally or emitted an unexpected response"),
        }
    }
}

pub(crate) fn compare_snapshots(left: &Snapshot, right: &Snapshot, diagnostic: &Path) -> Result<()> {
    if left.state != right.state || left.counts != right.counts {
        write_json(diagnostic, &json!({"kind":"snapshot_metadata_mismatch","left":left.receipt(),"right":right.receipt(),
            "leftStoredNsmValueBalance":left.stored_nsm_value_balance,"rightStoredNsmValueBalance":right.stored_nsm_value_balance,
            "leftState":summarize_json(&left.state)?,"rightState":summarize_json(&right.state)?}))?;
        bail!("complete historical snapshot metadata differs; see {}", diagnostic.display());
    }
    for component in &COMPONENTS[..left.counts.len()] {
        let mut left_file = BufReader::new(File::open(left.directory.join(format!("{component}.jsonl")))?);
        let mut right_file = BufReader::new(File::open(right.directory.join(format!("{component}.jsonl")))?);
        let mut index = 0u64;
        loop {
            let left_line = read_line(&mut left_file, FRAME_LIMIT)?;
            let right_line = read_line(&mut right_file, FRAME_LIMIT)?;
            match (&left_line, &right_line) {
                (None, None) => break,
                (Some(left_line), Some(right_line)) => {
                    let left_entry: Value = serde_json::from_slice(left_line)?;
                    let right_entry: Value = serde_json::from_slice(right_line)?;
                    if left_entry != right_entry {
                        write_json(diagnostic, &json!({"kind":"snapshot_entry_mismatch","component":component,"index":index,
                            "leftStoredNsmValueBalance":left.stored_nsm_value_balance,
                            "rightStoredNsmValueBalance":right.stored_nsm_value_balance,
                            "left":summarize_line(Some(left_line))?,"right":summarize_line(Some(right_line))?}))?;
                        bail!("historical {component} state differs at entry {index}; see {}", diagnostic.display());
                    }
                }
                _ => {
                    write_json(diagnostic, &json!({"kind":"snapshot_length_mismatch","component":component,"index":index,
                        "leftStoredNsmValueBalance":left.stored_nsm_value_balance,
                        "rightStoredNsmValueBalance":right.stored_nsm_value_balance,
                        "left":summarize_line(left_line.as_deref())?,"right":summarize_line(right_line.as_deref())?}))?;
                    bail!("historical {component} snapshot length differs at entry {index}; see {}", diagnostic.display());
                }
            }
            index = index.checked_add(1).context("snapshot comparison index overflow")?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod strict_protocol_tests {
    use super::*;

    #[test]
    fn rejects_duplicate_consensus_bindings_at_every_depth() {
        for raw in [
            br#"{"schemaVersion":2,"schemaVersion":1}"#.as_slice(),
            br#"{"job":{"height":1,"\u0068eight":2}}"#.as_slice(),
        ] {
            let error = serde_json::from_slice::<StrictValue>(raw).err()
                .expect("duplicate consensus bindings must be rejected");
            assert!(error.to_string().contains("duplicate JSON object key"), "{error}");
        }
    }

    #[test]
    fn preserves_repeated_field_names_in_distinct_jobs() {
        let actual = serde_json::from_slice::<StrictValue>(
            br#"{"receipts":[{"job":{"height":1},"ok":true},{"job":{"height":2},"ok":false}]}"#,
        ).expect("distinct objects may share field names").0;
        assert_eq!(actual, json!({"receipts":[{"job":{"height":1},"ok":true},{"job":{"height":2},"ok":false}]}));
    }

    #[test]
    fn nu63_and_nu7_snapshots_require_canonical_inventory() {
        let mut state = json!({
            "era":"nu6_3",
            "saplingRoot":"0000000000000000000000000000000000000000000000000000000000000000",
            "saplingFrontier":"",
            "saplingLeafCount":0,
            "saplingValueBalance":0,
            "inactiveComponents":[],
        });
        let error = snapshot_components(&state).expect_err("missing Ironwood root must fail");
        assert!(error.to_string().contains("Ironwood root"));

        state = json!({
            "era":"nu6_3",
            "saplingRoot":"0000000000000000000000000000000000000000000000000000000000000000",
            "saplingFrontier":"",
            "saplingLeafCount":0,
            "saplingValueBalance":0,
            "ironwoodRoot":"0000000000000000000000000000000000000000000000000000000000000000",
            "ironwoodFrontier":"",
            "ironwoodLeafCount":0,
            "ironwoodValueBalance":0,
            "history":{"branchId":933566043,"root":"0000000000000000000000000000000000000000000000000000000000000000"},
            "nsmValueBalance":0,
            "inactiveComponents":[],
        });
        assert_eq!(
            snapshot_components(&state).expect("complete NU6.3 snapshot"),
            &COMPONENTS[..],
        );
        state["era"] = json!("nu7");
        assert_eq!(
            snapshot_components(&state).expect("complete NU7 snapshot"),
            &COMPONENTS[..],
        );
    }
    #[test]
    fn sprout_anchor_snapshot_entries_bind_full_tree_state() {
        let valid = json!({
            "root":"0000000000000000000000000000000000000000000000000000000000000000",
            "frontier":"00",
            "leafCount":4,
        });
        validate_snapshot_entry("sproutAnchors", &valid).expect("full Sprout TreeState");
        for malformed in [
            json!({"root":"00", "frontier":"00", "leafCount":4}),
            json!({"root":"0000000000000000000000000000000000000000000000000000000000000000", "frontier":"00"}),
            json!({"root":"0000000000000000000000000000000000000000000000000000000000000000",
                   "frontier":"00", "leafCount":true}),
            json!({"root":"0000000000000000000000000000000000000000000000000000000000000000",
                   "frontier":"00", "leafCount":4, "ignored":0}),
        ] {
            assert!(validate_snapshot_entry("sproutAnchors", &malformed).is_err(), "{malformed}");
        }
    }
}
