//! Parameterized genesis-derived historical validation, with independent source oracles.

use crate::{
    historical_corpus::{self, Control, Corpus},
    historical_io::{compare_snapshots, fresh_file, sha256_file, snapshot, write_json, Session, Snapshot},
};
use validation_core::historical::{
    Consensus, LoadedProfile, NetworkKind, PrefixEntry, ERA_PIN, LEGACY_PIN, ZEBRA_PIN,
};
use anyhow::{bail, ensure, Context, Result};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{BufWriter, Write},
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

pub(crate) mod nu8_qualification;

pub(crate) const HISTORY_BLAKE2B_ENV: &str = "ZPOON_HISTORY_BLAKE2B";

#[derive(Clone)]
pub(crate) struct Options {
    pub(crate) root: PathBuf,
    pub(crate) profile: PathBuf,
    pub(crate) corpus: PathBuf,
    pub(crate) era_adapter: PathBuf,
    pub(crate) legacy_adapter: PathBuf,
    pub(crate) canopy_adapter: Option<PathBuf>,
    pub(crate) worker: PathBuf,
    pub(crate) params: PathBuf,
    pub(crate) source_archives: PathBuf,
    pub(crate) output: PathBuf,
    pub(crate) deadline: Instant,
    pub(crate) stop_height: Option<u32>,
    pub(crate) fuzz_seconds: u64,
    pub(crate) fuzz_seed: u64,
    pub(crate) qualification: bool,
    measure_io: bool,
    pub(crate) retained_case: Option<PathBuf>,
    pub(crate) focus_control: Option<String>,
}

#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Progress {
    pub(crate) lane: String,
    pub(crate) last_agreed_height: Option<u32>,
    pub(crate) attempted_height: Option<u32>,
    pub(crate) control: Option<String>,
    pub(crate) raw_sha256: Option<String>,
    pub(crate) phase: String,
}

pub(crate) struct Archive {
    pub(crate) root: PathBuf,
    events: BufWriter<File>,
    measurement_started: Option<Instant>,
}

impl Archive {
    fn create(output: &Path, measure_io: bool) -> Result<Self> {
        ensure!(!output.exists(), "--output must name a fresh directory");
        for relative in ["inputs", "snapshots", "diagnostics", "oracle-state"] {
            fs::create_dir_all(output.join(relative))?;
        }
        Ok(Self { root: output.to_path_buf(), events: BufWriter::new(fresh_file(&output.join("events.jsonl"))?),
            measurement_started: measure_io.then(Instant::now) })
    }

    fn compact_retention(&self) -> bool {
        self.measurement_started.is_some()
    }

    pub(crate) fn record(&mut self, value: &Value) -> Result<()> {
        serde_json::to_writer(&mut self.events, value)?;
        self.events.write_all(b"\n")?;
        self.events.flush()?;
        Ok(())
    }

    fn input_root(&self) -> PathBuf { self.root.join("inputs/corpus") }

    fn finish(&mut self, status: &str, profile: &LoadedProfile, identities: &Value, progress: &Progress) -> Result<()> {
        self.events.flush()?;
        let mut inventory = BufWriter::new(fresh_file(&self.root.join("input-files.jsonl"))?);
        inventory_files(&self.root, &self.root.join("inputs"), &mut inventory)?;
        inventory.flush()?;
        let mut case = json!({"schemaVersion":2,"kind":"historical-era-replay","status":status,
            "profileId":profile.document.profile_id,"profileSha256":profile.sha256,"progress":progress,
            "inputInventorySha256":sha256_file(&self.root.join("input-files.jsonl"))?,"identities":identities,
            "originalFailureNeverPromoted":true});
        if self.compact_retention() {
            case["retentionClassification"]=json!("compact_digest_only_not_raw_qualification");
        }
        write_json(&self.root.join("retained-case.json"), &case)
    }
}

#[derive(Clone, Copy)]
struct Nu7Landmark {
    name: &'static str,
    height: u32,
}

fn nu7_landmarks(profile: &LoadedProfile, last: u32) -> Result<Vec<Nu7Landmark>> {
    if !historical_corpus::supports_nu7(profile) {
        return Ok(Vec::new());
    }
    let activation = profile.document.consensus.activations.nu7.context("NU7 landmark activation missing")?;
    if last < activation {
        return Ok(Vec::new());
    }
    let reissuance = profile.document.consensus.nu7.as_ref()
        .context("NU7 landmark parameters missing")?.nsm_reissuance_height;
    let mut landmarks = vec![
        Nu7Landmark { name: "pre-activation", height: activation.checked_sub(1).context("NU7 activation has no parent")? },
        Nu7Landmark { name: "activation", height: activation },
        Nu7Landmark { name: "post-activation", height: activation.checked_add(1).context("NU7 activation height overflow")? },
        Nu7Landmark { name: "reissuance", height: reissuance },
    ];
    match profile.document.profile_id.as_str() {
        "configured-regtest-nu7" => {
            ensure!(activation == 480 && reissuance == 600,
                "configured NU7 primary landmarks differ from the checked profile");
            if last >= 750 {
                landmarks.push(Nu7Landmark { name: "halving", height: 750 });
            }
        }
        "configured-regtest-nu7-funding" => {
            ensure!(activation == 480 && reissuance == 486,
                "configured NU7 funding landmarks differ from the checked profile");
            if last >= 498 {
                landmarks.push(Nu7Landmark { name: "recipient-rotation", height: 498 });
            }
            if last >= 506 {
                landmarks.push(Nu7Landmark { name: "funding-end", height: 506 });
            }
        }
        _ => {}
    }
    landmarks.push(Nu7Landmark { name: "terminal", height: last });
    landmarks.sort_by_key(|landmark| landmark.height);
    landmarks.dedup_by_key(|landmark| landmark.height);
    Ok(landmarks)
}

fn nu7_extra_snapshot_height(profile: &LoadedProfile) -> Option<u32> {
    historical_corpus::supports_nu7(profile)
        .then(|| profile.document.consensus.activations.nu7.and_then(|height| height.checked_sub(2)))
        .flatten()
}

fn nu7_block_role(profile: &LoadedProfile, height: u32) -> Option<&'static str> {
    if !historical_corpus::supports_nu7(profile) {
        return None;
    }
    if profile.document.consensus.activations.nu7 == Some(height) {
        Some("activation")
    } else if profile.document.consensus.nu7.as_ref()
        .is_some_and(|parameters| parameters.nsm_reissuance_height == height)
    {
        Some("reissuance")
    } else {
        None
    }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct RawRequest<'a> { schema_version: u32, command: &'static str, raw_block: &'a str }
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct ValidateRequest<'a> { schema_version: u32, command: &'static str, raw_block: &'a str, commit: bool }
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct PrepareRequest<'a> { schema_version: u32, command: &'static str, block: &'a Value, received_at: u64 }
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct JobsRequest<'a> { schema_version: u32, command: &'static str, jobs: &'a [Value] }
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct FinalizeRequest<'a> { schema_version: u32, command: &'static str, receipts: &'a [Value] }
#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct InitializeRequest<'a> {
    schema_version: u32, command: &'static str, profile_id: &'a str, profile_sha256: &'a str,
    consensus: &'a Consensus, zebra_compatible: bool, block: &'a Value, receipt: &'a Value,
}

const INITIALIZE_FIELDS: [&str; 8] = [
    "schemaVersion", "command", "profileId", "profileSha256", "consensus", "zebraCompatible", "block", "receipt",
];
const CONSENSUS_FIELDS: [&str; 7] = ["genesis", "activations", "pow", "subsidy", "exceptions", "orchardRestrictionStart", "nu7"];
const GENESIS_FIELDS: [&str; 7] = [
    "blockHash", "rawSha256", "rawHex", "emptySproutRoot", "emptySproutFrontier",
    "emptySaplingRoot", "emptySaplingFrontier",
];
const BASE_ACTIVATION_FIELDS: [&str; 6] = ["overwinter", "sapling", "blossom", "heartwood", "canopy", "nu5"];
const PUBLISHED_LATER_ACTIVATION_FIELDS: [&str; 5] = ["nu6", "nu6_1", "nu6_2", "nu6_3", "nu7"];
const FUTURE_ACTIVATION_FIELD: &str = "nu8";
const POW_FIELDS: [&str; 10] = [
    "equihashN", "equihashK", "powLimit", "averagingWindow", "maxAdjustUp", "maxAdjustDown",
    "preBlossomSpacing", "postBlossomSpacing", "noRetargeting", "minDifficultyAfterParentHeight",
];
const SUBSIDY_FIELDS: [&str; 11] = [
    "maxMoney", "maxSubsidy", "slowStartInterval", "preBlossomHalvingInterval",
    "postBlossomHalvingInterval", "coinbaseMaturity", "coinbaseMustBeShielded", "founders",
    "fundingPeriodLength", "fundingStreams", "lockboxDisbursements",
];
const EXCEPTION_FIELDS: [&str; 5] = [
    "localFutureSeconds", "mtpFutureFirstHeight", "mtpFutureSeconds", "zip209Enabled",
    "sproutBalanceCheckpoint",
];
const NU7_FIELDS: [&str; 2] = ["initialNsmValueBalance", "nsmReissuanceHeight"];
const BLOCK_FIELDS: [&str; 10] = [
    "rawSha256", "hash", "parentHash", "version", "time", "nBits", "merkleRoot", "commitment",
    "rawSize", "transactions",
];
const RECEIPT_FIELDS: [&str; 16] = [
    "job", "ok", "code", "sigops", "merkleRoot", "mutated", "sproutRoot", "sproutFrontier",
    "saplingRoot", "saplingFrontier", "anchorTrace", "history", "recoveredOutputs", "proofs",
    "spendSignatures", "bindingSignatures",
];
const JOB_FIELDS: [&str; 13] = [
    "kind", "height", "parentHash", "blockHash", "rawSha256", "profileSha256", "txIndex",
    "joinSplitIndex", "previousOutputs", "sproutFrontier", "saplingFrontier", "sproutAnchorTrees",
    "history",
];
// Circuit selection is deliberately absent from the wire job. The provider derives it from
// this authenticated profile, parent, height, and raw block identity; receipts must echo this
// exact job rather than introduce an unchecked circuit selector.


/// Mechanically checks the narrow Rust/Lean initialization boundary. The field catalog mirrors
/// Lean's `exactObject` decoder rather than relying on Rust serialization to validate itself.
fn validate_initialize_transport(request: &Value, profile: &LoadedProfile) -> Result<()> {
    let request = exact_object(request, &INITIALIZE_FIELDS, "initialize request")?;
    require_wire_u64(request, "schemaVersion", 2)?;
    require_wire_string(request, "command", "initialize")?;
    require_wire_string(request, "profileId", &profile.document.profile_id)?;
    require_wire_string(request, "profileSha256", &profile.sha256)?;
    ensure!(
        request.get("zebraCompatible").and_then(Value::as_bool) == Some(profile.document.network.zebra_compatible),
        "initialize request Zebra applicability differs from the checked profile"
    );
    let consensus = request.get("consensus").context("initialize request lacks consensus")?;
    validate_consensus_layout(consensus, profile)?;
    let decoded: Consensus = serde_json::from_value(consensus.clone())
        .context("initialize request consensus does not match the checked DTO layout")?;
    ensure!(
        decoded == profile.document.consensus,
        "initialize request consensus differs from the checked profile"
    );
    let block = request.get("block").context("initialize request lacks genesis block")?;
    let block = exact_object(block, &BLOCK_FIELDS, "initialize block")?;
    require_wire_string(block, "hash", &profile.document.consensus.genesis.block_hash)?;
    require_wire_string(block, "rawSha256", &profile.document.consensus.genesis.raw_sha256)?;
    block.get("transactions").and_then(Value::as_array).context("initialize block transactions are not an array")?;
    let receipt = request.get("receipt").context("initialize request lacks genesis receipt")?;
    let receipt = exact_object(receipt, &RECEIPT_FIELDS, "initialize receipt")?;
    ensure!(receipt.get("ok") == Some(&Value::Bool(true)), "initialize receipt is not successful");
    let job = receipt.get("job").context("initialize receipt lacks job")?;
    let job = exact_object(job, &JOB_FIELDS, "initialize receipt job")?;
    require_wire_u64(job, "height", 0)?;
    require_wire_string(job, "blockHash", &profile.document.consensus.genesis.block_hash)?;
    require_wire_string(job, "rawSha256", &profile.document.consensus.genesis.raw_sha256)?;
    require_wire_string(job, "profileSha256", &profile.sha256)
}

fn validate_initialized_response(response: &Value, profile: &LoadedProfile) -> Result<()> {
    let response = exact_object(response, &["schemaVersion", "outcome", "height", "blockHash"], "initialize response")?;
    require_wire_u64(response, "schemaVersion", 2)?;
    require_wire_string(response, "outcome", "initialized")?;
    require_wire_u64(response, "height", 0)?;
    require_wire_string(response, "blockHash", &profile.document.consensus.genesis.block_hash)
}

pub(crate) fn validate_operational_transport_response(response: &Value) -> Result<()> {
    let response = exact_object(response, &["schemaVersion", "outcome", "reason"], "operational response")?;
    require_wire_u64(response, "schemaVersion", 2)?;
    require_wire_string(response, "outcome", "operational")?;
    ensure!(
        response.get("reason").and_then(Value::as_str).is_some_and(|reason| !reason.is_empty()),
        "operational response has no reason"
    );
    Ok(())
}

fn validate_consensus_layout(consensus: &Value, profile: &LoadedProfile) -> Result<()> {
    let mut consensus_fields = CONSENSUS_FIELDS[..5].to_vec();
    if consensus.get("orchardRestrictionStart").is_some() {
        consensus_fields.push("orchardRestrictionStart");
    }
    if consensus.get("nu7").is_some() {
        consensus_fields.push("nu7");
    }
    let consensus = exact_object(consensus, &consensus_fields, "initialize consensus")?;
    if let Some(start) = consensus.get("orchardRestrictionStart") {
        ensure!(start.as_u64().and_then(|height| u32::try_from(height).ok()).is_some(),
            "initialize Orchard restriction start is not a u32");
    }
    if let Some(nu7) = consensus.get("nu7") {
        let nu7 = exact_object(nu7, &NU7_FIELDS, "initialize NU7 parameters")?;
        ensure!(
            nu7.get("initialNsmValueBalance").and_then(Value::as_i64).is_some()
                && nu7.get("nsmReissuanceHeight").and_then(Value::as_u64)
                    .and_then(|height| u32::try_from(height).ok()).is_some(),
            "initialize NU7 parameters have the wrong JSON types"
        );
    }
    let genesis = exact_object(consensus.get("genesis").context("consensus lacks genesis")?, &GENESIS_FIELDS, "initialize genesis")?;
    ensure!(GENESIS_FIELDS.iter().all(|field| genesis.get(*field).and_then(Value::as_str).is_some()), "initialize genesis has a non-string field");
    let activation_value = consensus.get("activations").context("consensus lacks activations")?;
    let mut fields = BASE_ACTIVATION_FIELDS.to_vec();
    fields.extend(PUBLISHED_LATER_ACTIVATION_FIELDS.iter().copied().filter(|field| activation_value.get(*field).is_some()));
    if activation_value.get(FUTURE_ACTIVATION_FIELD).is_some() {
        fields.push(FUTURE_ACTIVATION_FIELD);
    }
    let activations = exact_object(activation_value, &fields, "initialize activations")?;
    ensure!(BASE_ACTIVATION_FIELDS.iter().all(|field| activations.get(*field).is_some_and(|value|
        value.is_null() || value.as_u64().and_then(|height| u32::try_from(height).ok()).is_some())),
        "initialize mandatory activations have a non-optional-u32 field");
    for field in &PUBLISHED_LATER_ACTIVATION_FIELDS {
        match activations.get(*field) {
            Some(value) if value.is_null() => ensure!(
                profile.document.network.kind == NetworkKind::ConfiguredRegtest,
                "initialize public activation {field} is unscheduled"
            ),
            Some(value) => ensure!(value.as_u64().and_then(|height| u32::try_from(height).ok()).is_some(),
                "initialize optional activation {field} is not a u32"),
            None => ensure!(
                profile.document.network.kind == NetworkKind::ConfiguredRegtest,
                "initialize public activation {field} is missing"
            ),
        }
    }
    if let Some(value) = activations.get(FUTURE_ACTIVATION_FIELD) {
        ensure!(value.is_null() || value.as_u64().and_then(|height| u32::try_from(height).ok()).is_some(),
            "initialize optional activation {FUTURE_ACTIVATION_FIELD} is not a u32");
    }
    let pow = exact_object(consensus.get("pow").context("consensus lacks PoW")?, &POW_FIELDS, "initialize PoW")?;
    ensure!(pow.get("equihashN").and_then(Value::as_u64).is_some()
        && pow.get("equihashK").and_then(Value::as_u64).is_some()
        && pow.get("powLimit").and_then(Value::as_str).is_some()
        && pow.get("averagingWindow").and_then(Value::as_u64).is_some()
        && pow.get("maxAdjustUp").and_then(Value::as_u64).is_some()
        && pow.get("maxAdjustDown").and_then(Value::as_u64).is_some()
        && pow.get("preBlossomSpacing").and_then(Value::as_u64).is_some()
        && pow.get("postBlossomSpacing").and_then(Value::as_u64).is_some()
        && pow.get("noRetargeting").and_then(Value::as_bool).is_some()
        && pow.get("minDifficultyAfterParentHeight").is_some_and(|value| value.is_null() || value.as_u64().is_some()),
        "initialize PoW has a field with the wrong JSON type");
    let subsidy_value = consensus.get("subsidy").context("consensus lacks subsidy")?;
    let subsidy_fields = if subsidy_value.get("lockboxDisbursements").is_some() {
        &SUBSIDY_FIELDS[..]
    } else {
        &SUBSIDY_FIELDS[..10]
    };
    let subsidy = exact_object(subsidy_value, subsidy_fields, "initialize subsidy")?;
    let founders = subsidy.get("founders").and_then(Value::as_array).context("initialize founders are not an array")?;
    let streams = subsidy.get("fundingStreams").and_then(Value::as_array).context("initialize funding streams are not an array")?;
    for founder in founders {
        exact_object(founder, &["address", "scriptPubKey"], "initialize founder")?;
    }
    for stream in streams {
        let stream = exact_object(stream, &["id", "startHeight", "endHeight", "numerator", "denominator", "recipients"], "initialize funding stream")?;
        let recipients = stream.get("recipients").and_then(Value::as_array).context("initialize recipients are not an array")?;
        for recipient in recipients {
            match recipient.get("kind").and_then(Value::as_str) {
                Some("transparent" | "sapling") => {
                    let recipient = exact_object(recipient, &["kind", "encoded", "scriptPubKey"], "initialize direct funding recipient")?;
                    ensure!(recipient.get("encoded").and_then(Value::as_str).is_some_and(|value| !value.is_empty())
                        && recipient.get("scriptPubKey").and_then(Value::as_str).is_some_and(|value| !value.is_empty()),
                        "initialize direct funding recipient has an empty address or script");
                }
                Some("deferred") => {
                    exact_object(recipient, &["kind"], "initialize deferred funding recipient")?;
                    ensure!(recipients.len() == 1, "initialize deferred funding recipient is not a singleton");
                }
                _ => bail!("initialize funding recipient has an unknown kind"),
            }
        }
    }
    if let Some(disbursements) = subsidy.get("lockboxDisbursements") {
        let disbursements = disbursements.as_array().context("initialize lockbox disbursements are not an array")?;
        for disbursement in disbursements {
            let disbursement = exact_object(disbursement, &["address", "scriptPubKey", "value"], "initialize lockbox disbursement")?;
            ensure!(
                disbursement.get("address").and_then(Value::as_str).is_some_and(|value| !value.is_empty())
                    && disbursement.get("scriptPubKey").and_then(Value::as_str).is_some_and(|value| !value.is_empty())
                    && disbursement.get("value").and_then(Value::as_i64).is_some_and(|value| value >= 0),
                "initialize lockbox disbursement has an invalid field"
            );
        }
    }
    let exceptions = exact_object(consensus.get("exceptions").context("consensus lacks exceptions")?, &EXCEPTION_FIELDS, "initialize exceptions")?;
    if let Some(checkpoint) = exceptions.get("sproutBalanceCheckpoint").filter(|value| !value.is_null()) {
        exact_object(checkpoint, &["height", "blockHash", "value"], "initialize Sprout balance checkpoint")?;
    }
    Ok(())
}

fn exact_object<'a>(value: &'a Value, expected: &[&str], name: &str) -> Result<&'a serde_json::Map<String, Value>> {
    let object = value.as_object().with_context(|| format!("{name} is not an object"))?;
    ensure!(object.len() == expected.len() && expected.iter().all(|field| object.contains_key(*field)),
        "{name} has the wrong fields");
    Ok(object)
}

fn require_wire_string(object: &serde_json::Map<String, Value>, field: &str, expected: &str) -> Result<()> {
    ensure!(object.get(field).and_then(Value::as_str) == Some(expected), "{field} does not match the checked transport binding");
    Ok(())
}

fn require_wire_u64(object: &serde_json::Map<String, Value>, field: &str, expected: u64) -> Result<()> {
    ensure!(object.get(field).and_then(Value::as_u64) == Some(expected), "{field} does not match the checked transport binding");
    Ok(())
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct Decision {
    pub(crate) outcome: String,
    pub(crate) response: Value,
    pub(crate) failed_native_kind: Option<u64>,
    #[serde(skip_serializing)]
    pub(crate) projection: Option<Value>,
    #[serde(skip_serializing)]
    pub(crate) receipts: Vec<Value>,
}

struct ControlRepair {
    name: String,
    target: String,
    parent_height: u32,
    parent_hash: String,
    negative_raw_sha256: String,
}

pub(crate) struct Candidate {
    pub(crate) primitives: Session,
    legacy_primitives: Session,
    modern_primitives: Option<Session>,
    pub(crate) lean: Session,
}

impl Candidate {
    pub(crate) fn start(options: &Options, archive: &Archive, profile: &LoadedProfile, lane: &str) -> Result<Self> {
        let args = adapter_args("primitives", options);
        let mut primitives = Session::spawn(&archive.root, &format!("{lane}-primitives"), &options.era_adapter, &args, &options.root, options.deadline, options.measure_io)?;
        let mut legacy_primitives = Session::spawn(&archive.root, &format!("{lane}-phgr"), &options.legacy_adapter, &args, &options.root, options.deadline, options.measure_io)?;
        hello(&mut primitives, profile, ERA_PIN)?;
        hello(&mut legacy_primitives, profile, LEGACY_PIN)?;
        let lean = Session::spawn(&archive.root, &format!("{lane}-lean"), &options.worker, &[], &options.root, options.deadline, options.measure_io)?;
        Ok(Self { primitives, legacy_primitives, modern_primitives: None, lean })
    }

    pub(crate) fn start_modern(&mut self, options: &Options, archive: &Archive, profile: &LoadedProfile, lane: &str) -> Result<()> {
        ensure!(self.modern_primitives.is_none(), "duplicate modern primitive handoff");
        let executable = options.canopy_adapter.as_ref().context("NU5 needs --canopy-adapter for the pinned provider and reference")?;
        let mut args = vec!["--primitives".to_owned(), "--profile".to_owned(), options.profile.display().to_string()];
        if profile.document.network.kind == NetworkKind::ConfiguredRegtest {
            args.extend(["--prefix-index".to_owned(), archive.input_root().join("prefix.index.jsonl").display().to_string()]);
        }
        // Check the provider contract; each actual proof still selects its circuit by bound context.

        let mut session = Session::spawn(&archive.root, &format!("{lane}-modern-primitives"), executable,
            &args, &options.root, options.deadline, options.measure_io)?;
        let response = hello(&mut session, profile, ZEBRA_PIN)?;
        let capabilities = response.get("capabilities").context("modern provider capabilities missing")?;
        let nu7 = historical_corpus::supports_nu7(profile);
        ensure!(capabilities.get("granularPrimitives").and_then(Value::as_bool) == Some(true)
            && capabilities.get("nu5").and_then(Value::as_bool) == Some(true)
            && capabilities.get("nu6").and_then(Value::as_bool) == Some(true)
            && capabilities.get("nu6_1").and_then(Value::as_bool) == Some(true)
            && capabilities.get("nu6_2").and_then(Value::as_bool) == Some(true)
            && capabilities.get("nu6_3").and_then(Value::as_bool) == Some(true)
            && capabilities.get("v6").and_then(Value::as_bool) == Some(true)
            && capabilities.get("nu7").and_then(Value::as_bool) == Some(nu7)
            && capabilities.get("nu7V4Eligible").and_then(Value::as_bool) == Some(false)
            && capabilities.get("nu7V5Eligible").and_then(Value::as_bool) == Some(nu7)
            && capabilities.get("nu7V6Eligible").and_then(Value::as_bool) == Some(nu7),
            "incorrect modern primitive provider");
        require_u64(capabilities, "nu7BranchId", 0x7719_0ad9)?;
        require_string(capabilities, "nu7HistoryVersion", "V3")?;
        require_string(capabilities, "nu7ActionCircuit", "PostNu6_3")?;
        ensure!(capabilities.get("orchardCircuit").is_none(),
            "modern primitive provider exposes obsolete singular Orchard circuit capability");
        require_exact_string_array(capabilities, "orchardCircuits",
            &["InsecurePreNu6_2", "FixedPostNu6_2", "PostNu6_3"])?;
        require_exact_string_array(capabilities, "ironwoodCircuits", &["PostNu6_3"])?;
        require_string(capabilities, "orchardFrontier", "write_frontier_v1")?;
        require_string(capabilities, "ironwoodFrontier", "write_frontier_v1")?;
        require_u64(capabilities, "historyV2EntryBytes", 253)?;
        require_u64(capabilities, "historyV3EntryBytes", 326)?;
        self.modern_primitives = Some(session);
        Ok(())
    }

    pub(crate) fn project(&mut self, raw_hex: &str) -> Result<Value> {
        self.modern_primitives.as_mut().unwrap_or(&mut self.primitives)
            .call(&RawRequest { schema_version: 2, command: "project", raw_block: raw_hex })
    }

    pub(crate) fn initialize(&mut self, profile: &LoadedProfile) -> Result<()> {
        let (initialized, _) = self.initialize_with_receipt(profile)?;
        require_outcome(&initialized, "initialized")?;
        require_u64(&initialized, "height", 0)?;
        require_string(&initialized, "blockHash", &profile.document.consensus.genesis.block_hash)
    }

    /// Project and validate the original genesis, returning the genuine header
    /// receipt alongside the worker's (possibly operational) response.
    pub(crate) fn initialize_with_receipt(&mut self, profile: &LoadedProfile) -> Result<(Value, Value)> {
        let response = self.project(&profile.document.consensus.genesis.raw_hex)?;
        require_outcome(&response, "ok")?;
        let block = response.get("block").context("genesis projection missing")?;
        require_string(block, "hash", &profile.document.consensus.genesis.block_hash)?;
        require_string(block, "rawSha256", &profile.document.consensus.genesis.raw_sha256)?;
        let job = json!({"kind":0,"height":0,"parentHash":"0".repeat(64),
            "blockHash":profile.document.consensus.genesis.block_hash,"rawSha256":profile.document.consensus.genesis.raw_sha256,
            "profileSha256":profile.sha256,"txIndex":0,"joinSplitIndex":0,"previousOutputs":[],
            "sproutFrontier":"","saplingFrontier":"","sproutAnchorTrees":[],"history":null});
        let mut execution = self.primitives.call(&JobsRequest { schema_version: 2, command: "execute", jobs: std::slice::from_ref(&job) })?;
        require_outcome(&execution, "ok")?;
        let receipts = execution.get_mut("receipts").and_then(Value::as_array_mut).context("genesis receipts missing")?;
        ensure!(receipts.len() == 1, "genesis expected exactly one header receipt");
        let receipt = receipts.pop().context("genesis header receipt missing")?;
        ensure!(receipt.get("job") == Some(&job) && receipt.get("ok") == Some(&Value::Bool(true)),
            "genuine configured genesis header primitives failed");
        let request = serde_json::to_value(InitializeRequest { schema_version: 2, command: "initialize",
            profile_id: &profile.document.profile_id, profile_sha256: &profile.sha256,
            consensus: &profile.document.consensus, zebra_compatible: profile.document.network.zebra_compatible,
            block, receipt: &receipt })?;
        validate_initialize_transport(&request, profile)?;
        let initialized = self.lean.call(&request)?;
        match string(&initialized, "outcome")? {
            "initialized" => validate_initialized_response(&initialized, profile)?,
            "operational" => validate_operational_transport_response(&initialized)?,
            other => bail!("unexpected candidate genesis response: {other}"),
        }
        Ok((initialized, receipt))
    }

    fn prepare_execute_with_projection(&mut self, profile: &LoadedProfile, row: &PrefixEntry, raw_hex: &str,
        received_at: u64) -> Result<(Value, Option<Value>, Vec<Value>)> {
        let mut projected = self.project(raw_hex)?;
        if projected.get("outcome").and_then(Value::as_str) == Some("rejected") {
            return Ok((projected, None, Vec::new()));
        }
        require_outcome(&projected, "ok")?;
        let block = projected.get_mut("block").context("block projection missing")?.take();
        require_string(&block, "rawSha256", &row.raw_sha256)?;
        if !row.block_hash.is_empty() { require_string(&block, "hash", &row.block_hash)?; }
        let prepared = self.lean.call(&PrepareRequest { schema_version: 2, command: "prepare", block: &block, received_at })?;
        if prepared.get("outcome").and_then(Value::as_str) != Some("prepared") {
            return Ok((prepared, Some(block), Vec::new()));
        }
        let jobs = array(&prepared, "jobs")?;
        ensure!(!jobs.is_empty(), "preparation omitted its required primitive plan");
        for job in jobs {
            require_string(job, "profileSha256", &profile.sha256)?;
            require_string(job, "rawSha256", &row.raw_sha256)?;
            require_string(job, "blockHash", string(&block, "hash")?)?;
            require_string(job, "parentHash", string(&block, "parentHash")?)?;
            require_u64(job, "height", u64::from(row.height))?;
            let kind = number(job, "kind")?;
            ensure!(if self.modern_primitives.is_some() { kind <= 17 && kind != 3 } else { kind <= 10 },
                "primitive kind {kind} is outside the active provider's domain");
        }
        let mut receipts = Vec::with_capacity(jobs.len());
        let mut start = 0;
        let mut legacy_projected = false;
        let pre_sapling = profile.document.consensus.activations.sapling.is_none_or(|height| row.height < height);
        let legacy_sprout = |kind| pre_sapling && matches!(kind, 2 | 3 | 8);
        while start < jobs.len() {
            let legacy = legacy_sprout(number(&jobs[start], "kind")?);
            let mut end = start + 1;
            while end < jobs.len() && end - start < 4096 &&
                legacy_sprout(number(&jobs[end], "kind")?) == legacy
            {
                end += 1;
            }
            let provider = if legacy {
                if !legacy_projected {
                    let legacy_projection = self.legacy_primitives.call(&RawRequest { schema_version:2,command:"project",raw_block:raw_hex })?;
                    require_outcome(&legacy_projection, "ok")?;
                    let legacy_block = legacy_projection.get("block").context("legacy projection missing")?;
                    require_string(legacy_block, "rawSha256", &row.raw_sha256)?;
                    require_string(legacy_block, "hash", string(&block, "hash")?)?;
                    require_string(legacy_block, "parentHash", string(&block, "parentHash")?)?;
                    legacy_projected = true;
                }
                &mut self.legacy_primitives
            } else { self.modern_primitives.as_mut().unwrap_or(&mut self.primitives) };
            let mut execution = provider.call(&JobsRequest { schema_version:2,command:"execute",jobs:&jobs[start..end] })?;
            require_outcome(&execution, "ok")?;
            let returned = execution.get_mut("receipts").context("primitive receipts missing")?.take();
            let Value::Array(returned) = returned else { bail!("primitive receipt vector is not an array"); };
            ensure!(!returned.is_empty() && returned.len() <= end - start, "primitive provider omitted or added receipt work");
            let mut invalid = false;
            for (offset, receipt) in returned.into_iter().enumerate() {
                ensure!(receipt.get("job") == Some(&jobs[start + offset]), "native provider relabelled required work");
                let valid = receipt.get("ok").and_then(Value::as_bool).context("primitive result not Boolean")?;
                ensure!(!invalid, "native provider continued after its first invalidity");
                invalid = !valid;
                receipts.push(receipt);
            }
            if invalid { break; }
            ensure!(receipts.len() == end, "successful native provider omitted work");
            start = end;
        }
        Ok((prepared, Some(block), receipts))
    }

    pub(crate) fn prepare_execute(&mut self, profile: &LoadedProfile, row: &PrefixEntry, raw_hex: &str,
        received_at: u64) -> Result<(Value, Vec<Value>)> {
        let (prepared, _, receipts) = self.prepare_execute_with_projection(profile, row, raw_hex, received_at)?;
        Ok((prepared, receipts))
    }

    pub(crate) fn decide(&mut self, profile: &LoadedProfile, row: &PrefixEntry, raw_hex: &str, received_at: u64) -> Result<Decision> {
        let (prepared, projection, receipts) = self.prepare_execute_with_projection(profile, row, raw_hex, received_at)?;
        let response = if prepared.get("outcome").and_then(Value::as_str) == Some("prepared") {
            self.lean.call(&FinalizeRequest { schema_version:2,command:"finalize",receipts:&receipts })?
        } else { prepared };
        let outcome = string(&response, "outcome")?;
        ensure!(matches!(outcome, "accepted" | "rejected" | "unsupported"), "candidate had operational failure: {response}");
        if outcome == "accepted" { require_u64(&response, "height", u64::from(row.height))?; }
        let failed_native_kind = receipts.iter().find(|receipt| receipt.get("ok") == Some(&Value::Bool(false)))
            .and_then(|receipt| receipt.get("job")).and_then(|job| job.get("kind")).and_then(Value::as_u64);
        Ok(Decision { outcome:outcome.to_owned(),response,failed_native_kind,projection,receipts })
    }

    pub(crate) fn close(self) -> Result<()> {
        let primary = self.primitives.close();
        let legacy = self.legacy_primitives.close();
        let modern = self.modern_primitives.map(Session::close).transpose();
        let lean = self.lean.close();
        primary?; legacy?; modern?; lean
    }
}

pub(crate) struct Live {
    pub(crate) candidate: Candidate,
    era: Option<Session>,
    pub(crate) legacy: Option<Session>,
    pub(crate) canopy: Option<Session>,
    retired_protocol_bytes: [u64; 3],
}

impl Live {
    fn start(options: &Options, archive: &Archive, profile: &LoadedProfile, lane: &str) -> Result<Self> {
        let mut args = adapter_args("oracle", options);
        args.extend(["--state-dir".to_owned(), archive.root.join("oracle-state").join(format!("{lane}-era")).display().to_string()]);
        let mut era = Session::spawn(&archive.root, &format!("{lane}-oracle-era"), &options.era_adapter, &args, &options.root, options.deadline, options.measure_io)?;
        hello(&mut era, profile, ERA_PIN)?;
        let mut legacy_args = adapter_args("oracle", options);
        legacy_args.extend(["--state-dir".to_owned(), archive.root.join("oracle-state").join(format!("{lane}-legacy")).display().to_string()]);
        let mut legacy = Session::spawn(&archive.root, &format!("{lane}-oracle-legacy"), &options.legacy_adapter, &legacy_args, &options.root, options.deadline, options.measure_io)?;
        hello(&mut legacy, profile, LEGACY_PIN)?;
        let mut candidate = Candidate::start(options, archive, profile, lane)?;
        candidate.initialize(profile)?;
        Ok(Self { candidate, era: Some(era), legacy: Some(legacy), canopy: None, retired_protocol_bytes: [0; 3] })
    }

    fn start_canopy(&mut self, options: &Options, archive: &mut Archive, profile: &LoadedProfile, lane: &str, parent: u32) -> Result<()> {
        if !profile.document.network.zebra_compatible || self.canopy.is_some() { return Ok(()); }
        let compact = archive.compact_retention();
        let started = Instant::now();
        if compact {
            archive.record(&json!({"kind":"compact_canopy_bootstrap_start","lane":lane,"parentHeight":parent,
                "phase":"canopy_bootstrap","identity":{"profileId":profile.document.profile_id,
                    "profileSha256":profile.sha256,"sourcePin":ZEBRA_PIN}}))?;
        }
        let source = (|| {
            let executable = options.canopy_adapter.as_ref().context("Canopy-compatible profile requires --canopy-adapter")?;
            let args = vec!["--profile".to_owned(),options.profile.display().to_string(),"--prefix-index".to_owned(),
                archive.input_root().join("prefix.index.jsonl").display().to_string(),"--corpus-root".to_owned(),archive.input_root().display().to_string(),
                "--state-dir".to_owned(),archive.root.join("oracle-state").join(format!("{lane}-canopy")).display().to_string(),
                "--parent-height".to_owned(),parent.to_string(),"--lookahead-root".to_owned(),options.corpus.display().to_string(),
                "--evidence-dir".to_owned(),archive.root.join("inputs").join(format!("canopy-checkpoints-{lane}")).display().to_string()];
            let mut source = Session::spawn(&archive.root,&format!("{lane}-canopy"),executable,&args,&options.root,options.deadline,options.measure_io)?;
            hello(&mut source,profile,ZEBRA_PIN)?;
            Ok(source)
        })();
        let source = match source {
            Ok(source) => source,
            Err(error) => {
                if compact {
                    archive.record(&json!({"kind":"compact_canopy_bootstrap_failed","lane":lane,"parentHeight":parent,
                        "phase":"canopy_bootstrap","durationMillis":started.elapsed().as_millis(),"error":format!("{error:#}")}))?;
                }
                return Err(error);
            }
        };
        archive.record(&json!({"kind":"canopy_prefix_materialization","lane":lane,"height":parent,
            "historicalFullValidation":"original bytes already validated by historical SDK composite",
            "zebraPrefixValidation":"checkpoint admission, not full pre-Canopy validation"}))?;
        if compact {
            archive.record(&json!({"kind":"compact_canopy_bootstrap_complete","lane":lane,"parentHeight":parent,
                "phase":"canopy_bootstrap","durationMillis":started.elapsed().as_millis(),
                "identity":{"profileId":profile.document.profile_id,"profileSha256":profile.sha256,"sourcePin":ZEBRA_PIN}}))?;
        }
        self.canopy=Some(source);
        Ok(())
    }

    fn start_modern(&mut self, options: &Options, archive: &mut Archive, profile: &LoadedProfile, lane: &str, parent: &PrefixEntry) -> Result<()> {
        ensure!(self.canopy.is_some() && self.legacy.is_none(),
            "NU5 reference requires the continuous committed Canopy Zebra state");
        self.candidate.start_modern(options, archive, profile, lane)?;
        if let Some(source) = self.era.take() { self.retire(source)?; }
        archive.record(&json!({"kind":"modern_provider_handoff","lane":lane,"height":parent.height + 1,
            "parentHash":parent.block_hash,"sourcePin":ZEBRA_PIN,"activation":"nu5",
            "candidateParent":"accepted Lean state retained","referenceParent":"existing fully validated Canopy Zebra state"}))
    }

    fn enter_nu6(&self, archive: &mut Archive, lane: &str, parent: &PrefixEntry) -> Result<()> {
        ensure!(self.candidate.modern_primitives.is_some() && self.canopy.is_some()
            && self.era.is_none() && self.legacy.is_none(),
            "NU6 requires the existing modern primitives and continuous committed Zebra reference");
        archive.record(&json!({"kind":"nu6_continuous_provider","lane":lane,"height":parent.height + 1,
            "parentHash":parent.block_hash,"candidateProvider":"existing_modern_session",
            "referenceProvider":"existing_canopy_zebra_session","providerRestarted":false}))
    }

    fn retire(&mut self, session: Session) -> Result<()> {
        for (total, bytes) in self.retired_protocol_bytes.iter_mut().zip(session.protocol_bytes()) {
            *total = total.checked_add(bytes).context("retired historical transcript byte count overflow")?;
        }
        session.close()
    }

    pub(crate) fn reference(&mut self, raw_hex: &str, commit: bool) -> Result<Vec<Value>> {
        let responses = self.reference_responses(raw_hex, commit)?;
        for response in &responses {
            ensure!(matches!(string(response,"outcome")?,"accepted"|"rejected"),"source reference failed operationally: {response}");
        }
        Ok(responses)
    }

    fn reference_responses(&mut self, raw_hex: &str, commit: bool) -> Result<Vec<Value>> {
        let request = ValidateRequest {schema_version:2,command:"validate",raw_block:raw_hex,commit};
        let mut responses = Vec::with_capacity(3);
        if let Some(source)=self.era.as_mut() { responses.push(source.call(&request)?); }
        if let Some(source)=self.legacy.as_mut() { responses.push(source.call(&request)?); }
        if let Some(source)=self.canopy.as_mut() { responses.push(source.call(&request)?); }
        ensure!(!responses.is_empty(), "historical validation has no active consensus reference");
        Ok(responses)
    }

    fn protocol_bytes(&self) -> [u64; 3] {
        [Some(&self.candidate.primitives), Some(&self.candidate.legacy_primitives), Some(&self.candidate.lean),
            self.candidate.modern_primitives.as_ref(), self.era.as_ref(), self.legacy.as_ref(), self.canopy.as_ref()]
            .into_iter().flatten().fold(self.retired_protocol_bytes, |[input, output, error], session| {
                let [stdin, stdout, stderr] = session.protocol_bytes();
                [input + stdin, output + stdout, error + stderr]
            })
    }

    fn close(self) -> Result<()> {
        let candidate=self.candidate.close();
        let era=self.era.map(Session::close).transpose();
        let legacy=self.legacy.map(Session::close).transpose();
        let canopy=self.canopy.map(Session::close).transpose();
        candidate?;era?;legacy?;canopy?;Ok(())
    }
}

pub fn historical_qualify(root: PathBuf,args:&[String])->Result<()> {
    if args == ["--help"] { print_help("history-verify"); return Ok(()); }
    execute(parse_options(root,args,true)?)
}

pub fn historical_replay(root: PathBuf,args:&[String])->Result<()> {
    if args == ["--help"] { print_help("history-replay"); return Ok(()); }
    execute(parse_options(root,args,false)?)
}

pub(crate) fn execute(mut options:Options)->Result<()> {
    let mut archive=Archive::create(&options.output, options.measure_io)?;
    let mut progress=Progress::default();
    let profile=LoadedProfile::load(&options.profile)?;
    fs::write(archive.root.join("inputs/profile.json"),&profile.raw)?;
    let identity=identities(&options,&profile)?;
    write_json(&archive.root.join("identities.json"),&identity)?;
    let mut receipt_replay=false;
    if let Some(case)=options.retained_case.as_ref() {
        let retained=verify_case(case,&identity)?;
        options.corpus=case.join("inputs/corpus");
        if string(&retained,"status")?=="failure" || string(&retained,"status")?=="minimized_not_promoted" {
            let previous=retained.get("progress").context("retained progress missing")?;
            receipt_replay=previous.get("phase").and_then(Value::as_str).is_some_and(|phase|phase.starts_with("receipt_"));
            options.focus_control=if receipt_replay {None}else{
                previous.get("control").and_then(Value::as_str).map(str::to_owned)};
            if options.stop_height.is_none() {
                let field=if options.focus_control.is_some(){"lastAgreedHeight"}else{"attemptedHeight"};
                options.stop_height=previous.get(field).and_then(Value::as_u64).map(u32::try_from).transpose()?;
            }
        }
    }
    let mut identities_closed = false;
    let result=(|| {
        let corpus=Corpus::open(&options.corpus,&profile)?;
        if options.qualification { corpus.require_full_era_inventory(&profile)?; }
        corpus.retain_metadata(&archive.input_root())?;
        let last=options.stop_height.unwrap_or(corpus.manifest.last_height);
        ensure!(last<=corpus.manifest.last_height,"requested replay endpoint is outside declared history");
        ensure!(historical_corpus::supports_nu7(&profile)
            || profile.document.consensus.activations.nu7.is_none_or(|height| last < height),
            "historical replay endpoint activates a NU7 deployment with no explicit NU7 parameters");
        if profile.document.consensus.activations.nu5.is_some_and(|height| last >= height) {
            ensure!(profile.document.network.zebra_compatible && options.canopy_adapter.is_some(),
                "NU5+ requires both pinned modern primitives and the continuous Zebra reference");
        }
        if options.measure_io {
            ensure!(corpus.controls.is_empty(),
                "--measure-io requires an original corpus without consensus controls");
            archive.record(&json!({"kind":"replay_measurement_mode",
                "retentionClassification":"compact_digest_only_not_raw_qualification",
                "protocolRetention":"digestOnly","snapshotRetention":"comparisonReceiptsOnly",
                "comparisonReceipts":"per-lane snapshot identities, raw component hashes, counts, and bytes",
                "sampleIntervalBlocks":1000}))?;
        }
        archive.record(&json!({"kind":"start","schemaVersion":2,"profileId":profile.document.profile_id,
            "profileSha256":profile.sha256,"requestedLastHeight":last,"qualification":options.qualification,
            "nu7Enabled":historical_corpus::supports_nu7(&profile),
            "publicMainnet":profile.document.network.kind==NetworkKind::Mainnet,"identities":identity}))?;
        if receipt_replay {
            crate::historical_fuzz::receipt_controls(&options,&mut archive,&profile,&corpus,&mut progress)?;
        } else {
            let primary_snapshots = run_lane(&options,&mut archive,&profile,&corpus,"primary",last,true,None,&mut progress)?;
            if options.qualification {
                if historical_corpus::supports_nu7(&profile)
                    && profile.document.network.kind == NetworkKind::ConfiguredRegtest
                    && profile.document.consensus.activations.nu7.is_some_and(|height| last >= height)
                {
                    run_lane(&options,&mut archive,&profile,&corpus,"cold",last,false,Some(&primary_snapshots),&mut progress)?;
                } else {
                    let interrupted=profile.document.consensus.activations.sapling.context("Sapling absent from qualification")?.saturating_sub(1);
                    run_lane(&options,&mut archive,&profile,&corpus,"interrupted",interrupted,false,None,&mut progress)?;
                    run_lane(&options,&mut archive,&profile,&corpus,"resumed",last,false,None,&mut progress)?;
                    archive.record(&json!({"kind":"interruption_resume","interruptedHeight":interrupted,
                        "resumedThrough":last,"method":"new workers independently replay original genesis and retained bytes; no imported state"}))?;
                }
                crate::historical_fuzz::receipt_controls(&options,&mut archive,&profile,&corpus,&mut progress)?;
            }
        }
        identities_closed = true;
        close_identities(&options, &profile, &identity, &archive.root)?;
        progress.lane="primary".to_owned();progress.last_agreed_height=Some(last);
        progress.attempted_height=Some(last);progress.phase="complete".to_owned();progress.control=None;
        let status=if options.retained_case.is_some(){"replayed_not_promoted"}else{"completed_not_promoted"};
        let provider_assumption = if identity.pointer("/binaries/historyBlake2b").is_some() {
            "exact native parser, nonhistory hashes, proof/signature and pool results, and truthful BLAKE2b; compare native history to the Lean MMR"
        } else {
            "exact native parser, hash, proof/signature, tree and history outputs; no Lean crypto proof"
        };
        archive.record(&json!({"kind":"complete","status":status,"validatedThrough":last,
            "networkKind":profile.document.network.kind,"wholeDeclaredHistoryValidated":!receipt_replay && last==corpus.manifest.last_height,
            "wholePreNu5MainnetHistoryValidated":!receipt_replay && profile.document.network.kind==NetworkKind::Mainnet
                && profile.document.consensus.activations.nu5==last.checked_add(1),"sourceReferenceReplay":!receipt_replay,
            "providerAssumption":provider_assumption}))?;
        let mut report=json!({"schemaVersion":2,"status":status,
            "profileId":profile.document.profile_id,"profileSha256":profile.sha256,"validatedThrough":last,
            "sourceReferenceReplay":!receipt_replay,
            "reproductionScope":if receipt_replay {"candidate-receipt-protocol-from-original-genesis"}else{"full-historical-reference-replay"},
            "nativeSourceSemantics":"zcashd 2.0.7 PHGR and 4.1.1 historical; Zebra full consensus from Canopy on compatible deployments, separately scoped native primitives from NU5",
            "originalEncodingVersusZebra":"ZIP216 original historical versus settled-compatible modern overlap domains explicitly distinct",
            "identities":identity});
        if options.measure_io {
            report["retentionClassification"]=json!("compact_digest_only_not_raw_qualification");
            report["protocolRetention"]=json!("digestOnly");
            report["snapshotRetention"]=json!("comparisonReceiptsOnly");
        }
        write_json(&archive.root.join("qualification.json"),&report)?;
        Ok(status)
    })();
    let result = if identities_closed { result } else {
        match (result, close_identities(&options, &profile, &identity, &archive.root)) {
            (Err(error), Err(closure)) => Err(error.context(format!("runtime identity closure also failed: {closure:#}"))),
            (Err(error), Ok(())) => Err(error),
            (Ok(_), Err(error)) => Err(error),
            (Ok(status), Ok(())) => Ok(status),
        }
    };
    match result {
        Ok(status) => archive.finish(status, &profile, &identity, &progress),
        Err(error) => {
            write_json(&archive.root.join("failure.json"), &json!({"schemaVersion":2,"status":"failure",
                "qualificationOutcome":"failed","consensusNegativeEvidence":false,"profileId":profile.document.profile_id,
                "profileSha256":profile.sha256,"progress":progress,"error":format!("{error:#}"),"identities":identity}))?;
            archive.finish("failure", &profile, &identity, &progress)?;
            Err(error)
        }
    }
}

fn run_lane(options:&Options,archive:&mut Archive,profile:&LoadedProfile,corpus:&Corpus,lane:&str,last:u32,
    controls:bool,cold_expected:Option<&BTreeMap<u32, Value>>,progress:&mut Progress)->Result<BTreeMap<u32, Value>> {
    progress.lane=lane.to_owned();progress.last_agreed_height=None;progress.control=None;progress.phase="startup".to_owned();
    let landmarks = nu7_landmarks(profile, last)?;
    let mut landmark_snapshots = BTreeMap::new();
    let mut index=corpus.index()?;
    let genesis=index.next()?.context("corpus has no genesis")?;
    let genesis_raw=corpus.raw(&genesis.path,&genesis.raw_sha256)?;
    ensure!(genesis_raw==profile.genesis_raw,"corpus genesis bytes differ from configured genesis");
    historical_corpus::retain_raw(&archive.input_root(),&genesis.path,&genesis_raw)?;
    let mut live=Live::start(options,archive,profile,lane)?;
    progress.last_agreed_height=Some(0);progress.attempted_height=Some(0);
    archive.record(&json!({"kind":"genesis","lane":lane,"height":0,"blockHash":genesis.block_hash,
        "rawSha256":genesis.raw_sha256,"genesisDerived":true,"snapshotImport":false}))?;
    let _ = compare_prefix_state(archive,&mut live,lane,0,progress)?;
    record_io_sample(archive,&live,&genesis)?;
    let mut parent=genesis;
    while parent.height<last {
        if profile.document.consensus.activations.canopy==parent.height.checked_add(1) {
            progress.phase="canopy_bootstrap".to_owned();
            live.start_canopy(options,archive,profile,lane,parent.height)?;
            if live.canopy.is_some(){let _ = compare_state_discard(archive,&mut live,lane,parent.height,"handoff_parent",progress)?;}
        }
        if profile.document.consensus.activations.nu5==parent.height.checked_add(1) {
            progress.phase="modern_provider_handoff".to_owned();
            live.start_modern(options,archive,profile,lane,&parent)?;
        }
        if profile.document.consensus.activations.nu6==parent.height.checked_add(1) {
            progress.phase="nu6_continuous_provider".to_owned();
            live.enter_nu6(archive,lane,&parent)?;
        }
        let repairs = if controls {
            run_controls(options,archive,profile,corpus,&mut live,lane,&parent,progress)?
        } else {
            Vec::new()
        };
        let row=index.next()?.context("historical input ended before requested height")?;
        progress.control=None;progress.attempted_height=Some(row.height);progress.raw_sha256=Some(row.raw_sha256.clone());
        progress.phase="retaining_original_raw".to_owned();
        let raw=corpus.raw(&row.path,&row.raw_sha256)?;
        historical_corpus::retain_raw(&archive.input_root(),&row.path,&raw)?;
        let raw_hex=hex::encode(&raw);
        if controls && options.retained_case.is_none() && options.fuzz_seconds>0 && profile.document.consensus.pow.equihash_n==48 {
            crate::historical_fuzz::at_parent(options,archive,profile,corpus,&mut live,lane,&parent,&row,&raw_hex,progress)?;
        }
        progress.raw_sha256=Some(row.raw_sha256.clone());progress.control=None;progress.phase="candidate".to_owned();
        let candidate=live.candidate.decide(profile,&row,&raw_hex,corpus.manifest.received_at)?;
        progress.phase="independent_sources".to_owned();
        let references=live.reference(&raw_hex,true)?;
        let accepted = (|| {
            ensure!(candidate.outcome=="accepted","candidate rejected healthy historical height{}",row.height);
            require_string(&candidate.response,"blockHash",&row.block_hash)?;
            for reference in &references {
                require_outcome(reference,"accepted")?;
                require_string(reference,"blockHash",&row.block_hash)?;
                require_u64(reference,"height",u64::from(row.height))?;
            }
            if profile.document.consensus.activations.nu6_2.is_some_and(|activation| row.height >= activation) {
                ensure!(!candidate.receipts.is_empty() && live.candidate.modern_primitives.is_some()
                    && live.canopy.is_some() && references.len() == 1,
                    "NU6.2 or later original did not undergo native primitive execution and full Zebra comparison");
            }
            Ok(())
        })();
        let ledger_observation = (!options.measure_io && accepted.is_ok() && live.candidate.modern_primitives.is_some())
            .then(|| accepted_ledger_observation(&candidate))
            .transpose()?;
        let repair_response = candidate.response.clone();
        let repair_receipts = candidate.receipts.clone();
        let repair_references = references.clone();
        if !options.measure_io || accepted.is_err() {
            let mut event = json!({"kind":"block","lane":lane,"height":row.height,"parentHeight":parent.height,
                "parentHash":parent.block_hash,
                "blockHash":row.block_hash,"rawSha256":row.raw_sha256,"era":profile.document.consensus.activations.era_at(row.height),
                "candidate":candidate,"references":references,"acceptedLedgerObservation":ledger_observation,
                "legacyFullOraclePresent":live.legacy.is_some(),"canopyFullCommitPresent":live.canopy.is_some()});
            if let Some(role) = nu7_block_role(profile, row.height) {
                event["reviewCapsuleRole"] = json!(role);
            }
            archive.record(&event)?;
        }
        accepted?;
        for repair in repairs {
            archive.record(&json!({"kind":"nu7_control_repair","reviewCapsuleRole":"repair","lane":lane,
                "control":repair.name,"target":repair.target,"parentHeight":repair.parent_height,
                "negativeRawSha256":repair.negative_raw_sha256,"negativeParentHash":repair.parent_hash,
                "healthyOriginal":{"height":row.height,"parentHash":parent.block_hash,"blockHash":row.block_hash,
                    "rawSha256":row.raw_sha256},"acceptedCandidateResponse":repair_response,
                "acceptedPrimitiveReceipts":repair_receipts,"references":repair_references,
                "acceptedStateUnchanged":true,"actualOriginalRepair":true}))?;
        }
        progress.last_agreed_height=Some(row.height);progress.phase="accepted".to_owned();
        if corpus.manifest.selected_snapshots.binary_search(&row.height).is_ok() || row.height==last
            || nu7_extra_snapshot_height(profile) == Some(row.height)
            || landmarks.iter().any(|landmark| landmark.height == row.height)
        {
            if let Some(snapshot) = compare_prefix_state(archive,&mut live,lane,row.height,progress)? {
                if let Some(landmark) = landmarks.iter().find(|landmark| landmark.height == row.height) {
                    let candidate_snapshot = snapshot.receipt();
                    if let Some(primary) = cold_expected.and_then(|snapshots| snapshots.get(&row.height)) {
                        ensure!(primary == &candidate_snapshot,
                            "cold replay candidate snapshot differs from the primary at {}", landmark.name);
                        archive.record(&json!({"kind":"nu7_cold_replay","lane":lane,"profileId":profile.document.profile_id,
                            "profileSha256":profile.sha256,"landmark":landmark.name,"height":row.height,
                            "primaryCandidateSnapshot":primary,"coldCandidateSnapshot":candidate_snapshot,
                            "candidateGenesisDerived":true,"referenceGenesisDerived":true,"snapshotImport":false}))?;
                    }
                    landmark_snapshots.insert(row.height, candidate_snapshot);
                }
            }
        }
        if row.height % 1000 == 0 || row.height == last { record_io_sample(archive,&live,&row)?; }
        if profile.document.consensus.activations.sapling.and_then(|height|height.checked_add(1))==Some(row.height) {
            if let Some(source)=live.legacy.take(){live.retire(source)?;}
        }
        parent=row;
    }
    if controls {
        if profile.document.consensus.activations.canopy==parent.height.checked_add(1) {
            progress.phase="canopy_bootstrap".to_owned();
            live.start_canopy(options,archive,profile,lane,parent.height)?;
        }
        if corpus.controls.contains_key(&parent.height) && profile.document.consensus.activations.nu5==parent.height.checked_add(1) {
            live.start_modern(options,archive,profile,lane,&parent)?;
        }
        let terminal_repairs = run_controls(options,archive,profile,corpus,&mut live,lane,&parent,progress)?;
        ensure!(terminal_repairs.is_empty(), "terminal NU7 controls have no healthy original repair");
        crate::historical_fuzz::replay_retained(options,archive,profile,corpus,&mut live,&parent,progress)?;
    }
    live.close()?;
    if let Some(primary) = cold_expected {
        ensure!(landmark_snapshots.len() == primary.len()
            && landmark_snapshots.keys().eq(primary.keys()),
            "cold replay omitted a required NU7 landmark");
    }
    Ok(landmark_snapshots)
}

fn accepted_ledger_observation(candidate: &Decision) -> Result<Value> {
    let projection = candidate.projection.as_ref().context("accepted candidate lacks its raw-bound block projection")?;
    let transactions = array(projection, "transactions")?;
    let ordinary_transparent_script_receipt_indexes = candidate.receipts.iter().enumerate().filter_map(|(index, receipt)|
        receipt.get("job").filter(|job| {
            job["kind"].as_u64() == Some(1) && job["txIndex"].as_u64().is_some_and(|index| index > 0)
                && job["previousOutputs"].as_array().is_some_and(|outputs| !outputs.is_empty())
        }).map(|_| index))
        .collect::<Vec<_>>();
    let signed_transaction_indexes = transactions.iter().enumerate().skip(1).filter_map(|(index, transaction)| {
        let join_splits = transaction.get("joinSplits").and_then(Value::as_array).is_some_and(|values| !values.is_empty());
        let sapling = transaction.get("saplingSpends").and_then(Value::as_array).is_some_and(|values| !values.is_empty())
            || transaction.get("saplingCommitments").and_then(Value::as_array).is_some_and(|values| !values.is_empty());
        let orchard = transaction.get("orchard").is_some_and(|value| !value.is_null());
        let ironwood = transaction.get("ironwood").is_some_and(|value| !value.is_null());
        (join_splits || sapling || orchard || ironwood).then_some(index)
    }).collect::<Vec<_>>();
    Ok(json!({
        "rawBoundProjection":projection,"primitiveReceipts":candidate.receipts,
        "ordinaryTransparentScriptReceiptIndexes":ordinary_transparent_script_receipt_indexes,
        "signedTransactionIndexes":signed_transaction_indexes,
        "nativeSuppliedMonetaryState":false,
    }))
}

fn require_control_target(control: &Control, candidate: &Decision) -> Result<()> {
    let (native, pure) = match control.target.as_str() {
        "transparent_ecdsa" | "branch_id" => (Some(1), None),
        "joinsplit_signature" | "zip215_legacy_auth" => (Some(2), None),
        "phgr_proof" => (Some(3), None),
        "sprout_groth16" => (Some(5), None),
        "sapling_proof" | "sapling_spend_auth" | "sapling_binding" | "sapling_output_proof"
            | "sapling_anchor_proof_binding" => (Some(6), None),
        "unknown_anchor" => (Some(8), None),
        "zero_ovk" => (Some(10), None),
        "orchard_proof" | "orchard_spend_auth" | "orchard_binding" | "orchard_wrong_circuit" => (Some(11), None),
        "transaction_version" if control.name.starts_with("nu7-") => (None, Some(("prepare", "transaction_version"))),
        "orchard_proof_length" | "transaction_version" => (None, None),
        "orchard_anchor" => (None, Some(("prepare", "unknown_anchor"))),
        "orchard_restricted" => (None, Some(("prepare", "orchard_restricted"))),
        "orchard_recovery" => (Some(14), None),
        "ironwood_proof" | "ironwood_spend_auth" | "ironwood_binding" => (Some(15), None),
        "ironwood_recovery" | "ironwood_recovery_version" => (Some(17), None),
        "ironwood_anchor" => (None, Some(("prepare", "unknown_anchor"))),
        "coinbase_enable_spends_ironwood" | "orchard_coinbase" => (None, Some(("prepare", "coinbase"))),
        "ironwood_proof_length" | "orchard_cross_address_flag" => (None, None),
        "ironwood_reserved_flag" | "nu63_version_group" | "nu63_conditional_fields" =>
            (None, Some(("parse", "non_canonical_block"))),
        "header_equihash" | "header_pow" => (Some(0), None),
        "coinbase_plaintext_version" => (None, Some(("finalize", "coinbase"))),
        "transaction_format" | "nu5_branch_id" | "nu6_1_branch_id" | "nu6_2_branch_id"
            | "transaction_branch" => (None, Some(("prepare", "transaction_version"))),
        "nu6_3_branch_id" if control.name == "nu63-v5-wrong-wire-branch" => (None, Some(("prepare", "transaction_version"))),
        "nu6_3_branch_id" => (None, Some(("parse", "non_canonical_block"))),
        "expiry_height" => (None, Some(("prepare", "timing"))),
        "coinbase_height" => (None, Some(("prepare", "bip34"))),
        "duplicate_nullifier" => (None, Some(("prepare", "duplicate_nullifier"))),
        "subsidy" => (None, Some(("prepare", "subsidy"))),
        "founders_reward" => (None, Some(("prepare", "founders"))),
        "coinbase_maturity" => (None, Some(("prepare", "immature_coinbase"))),
        "forward_transparent_spend" => (None, Some(("prepare", "missing_utxo"))),
        "negative_fee" => (None, Some(("prepare", "conservation"))),
        "header_commitment" | "history_reset" | "history_carry" => (None, Some(("finalize", "commitment"))),
        "sprout_deposit_prohibition" => (None, Some(("prepare", "amount"))),
        "miner_fees" => (None, Some(("prepare", "subsidy"))),
        "nu7_branch_id" => (None, Some(("prepare", "transaction_version"))),
        "shielded_action_limit" => (None, Some(("prepare", "shielded_budget"))),
        "funding_stream" => (None, Some(("finalize", "funding"))),
        target => bail!("unknown historical consensus control target {target}"),
    };
    ensure!(control.targeted_native_kind == native, "control {} declares the wrong rule owner", control.name);
    let native = if matches!(control.target.as_str(), "history_reset" | "history_carry") && candidate.failed_native_kind == Some(9) {
        Some(9)
    } else { native.map(u64::from) };
    ensure!(candidate.failed_native_kind == native, "control {} missed its intended rule owner", control.name);
    if native.is_some() {
        require_string(&candidate.response, "stage", "finalize")?;
        require_string(&candidate.response, "reasonCode", "native_invalid")?;
    } else if let Some((stage, reason)) = pure {
        require_string(&candidate.response, "stage", stage)?;
        require_string(&candidate.response, "reasonCode", reason)?;
    }
    Ok(())
}
fn parse_orchard_proof_length(reason: &str) -> Result<Value> {
    const PREFIX: &str = "Orchard proof has non-canonical length ";
    const SEPARATOR: &str = "; expected ";
    let body = reason.strip_prefix(PREFIX).context("Orchard proof parse rejection has an unrelated reason")?;
    let (actual, expected) = body.split_once(SEPARATOR).context("Orchard proof parse rejection omits expected length")?;
    let expected = expected.strip_suffix(" bytes").context("Orchard proof parse rejection has an invalid suffix")?;
    let decimal = |value: &str, name: &str| -> Result<u32> {
        ensure!(!value.is_empty() && value.bytes().all(|byte| byte.is_ascii_digit())
            && (value == "0" || !value.starts_with('0')),
            "Orchard proof parse rejection has a noncanonical {name}");
        value.parse().with_context(|| format!("Orchard proof parse rejection {name} exceeds u32"))
    };
    let actual = decimal(actual, "actual length")?;
    let expected = decimal(expected, "expected length")?;
    ensure!(expected >= 2720 && (expected - 2720) % 2272 == 0 && expected != 2720 && actual != expected,
        "Orchard proof parse rejection is not a canonical-length failure");
    Ok(json!({"actualProofLength":actual,"expectedProofLength":expected,
        "actionCount":(expected - 2720) / 2272,"reason":reason}))
}

fn require_raw_parse_control<'a>(candidate: &'a Decision, references: &[Value]) -> Result<&'a str> {
    ensure!(candidate.outcome == "rejected" && candidate.failed_native_kind.is_none()
        && candidate.projection.is_none() && candidate.receipts.is_empty()
        && candidate.response.get("jobs").is_none(),
        "raw parser control advanced past block parsing");
    require_string(&candidate.response, "stage", "parse")?;
    require_string(&candidate.response, "reasonCode", "non_canonical_block")?;
    let reason = string(&candidate.response, "reason")?;
    let [reference] = references else { bail!("raw parser control requires one full Zebra observation"); };
    require_outcome(reference, "rejected")?;
    require_string(reference, "stage", "commit")?;
    require_string(reference, "reasonCode", "zebra_rejected")?;
    ensure!(reference.get("jobs").is_none()
        && string(reference, "reason")?.strip_prefix("deserializing raw block: ") == Some(reason),
        "native parser and full Zebra disagree on the raw parse rejection");
    Ok(reason)
}

fn proof_length_diagnostic(candidate: &Decision, references: &[Value], rule: &str) -> Result<Value> {
    let reason = require_raw_parse_control(candidate, references)?
        .strip_prefix("io error: ").context("Action proof length did not fail during I/O decoding")?;
    // The pinned shared Action decoder calls both pools' proof-length failures "Orchard".
    let diagnostic = parse_orchard_proof_length(reason)?;
    Ok(json!({"nativeParseDiagnostic":diagnostic,"fullZebraParseDiagnostics":[diagnostic],
        "nativeJobsDispatched":0,"fullZebraJobsDispatched":0,
        "independentLeanComponentRule":rule}))
}

fn configured_coinbase_claim(projected: &Value) -> Result<u32> {
    let input = projected.pointer("/transactions/0/inputs/0").context("capability block lacks coinbase input")?;
    require_u64(input, "index", u64::from(u32::MAX))?;
    require_string(input, "prevHash", &"0".repeat(64))?;
    let script = hex::decode(string(input, "scriptSig")?)?;
    let [size @ 1..=4, rest @ ..] = script.as_slice() else { bail!("invalid BIP34 integer push"); };
    let encoded = rest.get(..usize::from(*size)).context("short BIP34 integer push")?;
    let last = encoded[encoded.len() - 1];
    ensure!(last & 0x80 == 0 && (last != 0 || encoded.len() > 1 && encoded[encoded.len() - 2] & 0x80 != 0),
        "noncanonical or negative capability coinbase height");
    let mut height = [0; 4];
    height[..encoded.len()].copy_from_slice(encoded);
    Ok(u32::from_le_bytes(height))
}


fn run_controls(options:&Options,archive:&mut Archive,profile:&LoadedProfile,corpus:&Corpus,live:&mut Live,
    lane:&str,parent:&PrefixEntry,progress:&mut Progress)->Result<Vec<ControlRepair>> {
    let Some(controls)=corpus.controls.get(&parent.height) else{return Ok(Vec::new());};
    let mut repairs = Vec::new();
    for control in controls {
        if options.focus_control.as_ref().is_some_and(|name| name!=&control.name) { continue; }
        ensure!(control.parent_hash==parent.block_hash,"control changes its required original parent");
        let next_height = parent.height.checked_add(1).context("control height overflow")?;
        let capability = control.target == "nu7_boundary";
        progress.control=Some(control.name.clone());progress.attempted_height=Some(next_height);
        progress.raw_sha256=Some(control.raw_sha256.clone());
        progress.phase=if capability { "capability_control" } else { "consensus_control" }.to_owned();
        let raw=corpus.raw(&control.path,&control.raw_sha256)?;
        historical_corpus::retain_raw(&archive.input_root(),&control.path,&raw)?;
        let before=compare_state(archive,live,lane,parent.height,&format!("{}-before",control.name))?;
        let raw_hex=hex::encode(&raw);
        let row=PrefixEntry{height:next_height,
            block_hash:String::new(),raw_sha256:control.raw_sha256.clone(),path:control.path.clone()};
        let candidate=live.candidate.decide(profile,&row,&raw_hex,corpus.manifest.received_at)?;
        if capability {
            ensure!(profile.document.consensus.activations.nu7 == Some(row.height)
                && control.targeted_native_kind.is_none() && control.source_stage == "capability"
                && control.source_code == "nu7" && control.source_detail.is_none(),
                "invalid NU7 capability control {}", control.name);
            ensure!(candidate.outcome == "unsupported" && candidate.failed_native_kind.is_none()
                && candidate.receipts.is_empty() && candidate.response.get("jobs").is_none(),
                "NU7 capability control entered native validation");
            require_string(&candidate.response, "stage", "capability")?;
            require_string(&candidate.response, "reasonCode", "nu7")?;
            let projection = candidate.projection.as_ref().context("NU7 control omits its raw projection")?;
            require_string(projection, "parentHash", &parent.block_hash)?;
            let claimed = configured_coinbase_claim(projection)?;
            match control.name.as_str() {
                "nu7-actual-boundary" => ensure!(claimed == next_height, "NU7 truthful control changed its height claim"),
                "nu7-false-claimed-height" => ensure!(claimed < next_height, "NU7 misleading control did not claim an earlier height"),
                name => bail!("unexpected NU7 capability control {name}"),
            }
            let references=live.reference_responses(&raw_hex,false)?;
            ensure!(references.len() == 1 && live.canopy.is_some() && live.candidate.modern_primitives.is_some(),
                "expected the existing modern primitives and continuous Zebra reference at NU7");
            let reference=&references[0];
            require_outcome(reference, "unsupported")?;
            require_string(reference, "stage", "capability")?;
            require_string(reference, "reasonCode", "nu7")?;
            require_u64(reference, "height", u64::from(row.height))?;
            ensure!(reference.get("jobs").is_none(), "NU7 reference dispatched work");
            let after=compare_state(archive,live,lane,parent.height,&format!("{}-after",control.name))?;
            compare_snapshots(&before,&after,&archive.root.join("diagnostics").join(format!("{lane}-{}-nonmutation.json",control.name)))?;
            archive.record(&json!({"kind":"capability_control","lane":lane,"control":control,"height":row.height,
                "nextHeight":next_height,"actualParentDerivedHeight":true,"expectedReasonCode":"nu7",
                "coinbaseClaimedHeight":claimed,
                "candidateJobsDispatched":0,"acceptedStateUnchanged":true,"consensusNegativeEvidence":false,
                "candidate":candidate,"references":references}))?;
            continue;
        }
        let references=live.reference(&raw_hex,false)?;
        let orchard_proof_length_diagnostics = match control.target.as_str() {
            "orchard_proof_length" => Some(proof_length_diagnostic(&candidate, &references, "orchard_proof_length")?),
            "nu6_3_branch_id" if candidate.projection.is_none() => {
                let expected = if control.name == "nu63-v6-wrong-wire-branch" {
                    "io error: Orchard-protocol bundles may not be present in this transaction version under the transaction's consensus branch ID"
                } else {
                    "parse error: v6 transaction must have a NU6.3 or later consensus branch ID"
                };
                ensure!(require_raw_parse_control(&candidate, &references)? == expected,
                    "V6 control did not hit the expected branch parser check");
                None
            }
            "transaction_version" | "nu7_branch_id" if candidate.projection.is_none() => {
                require_raw_parse_control(&candidate, &references)?;
                None
            }
            "orchard_cross_address_flag" | "ironwood_reserved_flag" => {
                ensure!(require_raw_parse_control(&candidate, &references)? == "io error: invalid Orchard flags",
                    "post-NU6.3 flag control missed the canonical pool flag guard");
                None
            }
            "nu63_version_group" => {
                ensure!(require_raw_parse_control(&candidate, &references)? == "io error: Unknown transaction format",
                    "V6 group-ID control did not hit the wire header parser");
                None
            }
            "nu63_conditional_fields" => {
                require_raw_parse_control(&candidate, &references)?;
                None
            }
            _ => None,
        };
        let ironwood_proof_length_diagnostics = (control.target == "ironwood_proof_length")
            .then(|| proof_length_diagnostic(&candidate, &references, "ironwood_proof_length")).transpose()?;
        let mutation_response = candidate.response.clone();
        let mutation_receipts = candidate.receipts.clone();
        let mutation_references = references.clone();
        let mut event = json!({"kind":"consensus_control","lane":lane,"control":control,"height":row.height,
            "candidate":candidate,"references":references,"orchardProofLengthDiagnostics":orchard_proof_length_diagnostics,
            "ironwoodProofLengthDiagnostics":ironwood_proof_length_diagnostics,
            "expectedConsensusNegative":true,"observedConsensusNegative":candidate.outcome=="rejected"
                && references.iter().any(|reference| reference.get("outcome").and_then(Value::as_str)==Some("rejected"))});
        if historical_corpus::supports_nu7(profile) && control.name.starts_with("nu7-") {
            let role = match control.target.as_str() {
                "miner_fees" => "fee",
                "funding_stream" => "funding",
                _ => "reject",
            };
            event["reviewCapsuleRole"] = json!(role);
            let block_hash = candidate.projection.as_ref().map(|block| string(block, "hash")).transpose()?;
            event["primitiveBoundary"] = json!({"blockHash":block_hash,"receipts":candidate.receipts});
        }
        if matches!(control.name.as_str(), "nu63-v6-sapling-known-anchor-proof-binding" | "nu63-mixed-ironwood-proof-invalid") {
            let projection = candidate.projection.as_ref().context("targeted native control lacks a raw projection")?;
            let (failure, earlier) = candidate.receipts.split_last().context("targeted native control did not prepare")?;
            let code = if control.target == "sapling_anchor_proof_binding" { "sapling" } else { "ironwood" };
            require_string(failure, "code", code)?;
            ensure!(failure.get("ok").and_then(Value::as_bool) == Some(false)
                && number(&failure["job"], "txIndex")? == 1
                && earlier.iter().all(|receipt| receipt.get("ok").and_then(Value::as_bool) == Some(true)),
                "targeted native control did not reach its first failed authorization job");
            if code == "ironwood" {
                ensure!(earlier.iter().any(|receipt| receipt.pointer("/job/kind").and_then(Value::as_u64) == Some(11)
                    && receipt.pointer("/job/txIndex").and_then(Value::as_u64) == Some(1)),
                    "mixed negative did not verify the same transaction's Orchard bundle first");
            }
            event["primitiveBoundary"] = json!({"blockHash":string(projection, "hash")?, "receipts":candidate.receipts});
        }
        archive.record(&event)?;
        ensure!(candidate.outcome=="rejected","control{} was not a candidate consensus rejection",control.name);
        require_control_target(control, &candidate)?;
        if control.name == "nu7-v5-old-branch-authorization" {
            let (ordinal, failure) = candidate.receipts.iter().enumerate().find(|(_, receipt)| {
                receipt.pointer("/job/kind").and_then(Value::as_u64) == Some(1)
                    && receipt.pointer("/job/txIndex").and_then(Value::as_u64) == Some(2)
                    && receipt.get("ok") == Some(&Value::Bool(false))
            }).context("NU7 V5 old-branch control did not reach the H482 tx2 transparent authorization")?;
            ensure!(ordinal == 4, "NU7 V5 old-branch receipt moved from its canonical job order");
            require_string(failure, "code", "script")?;
        }
        ensure!(references.iter().any(|response| {
            response.get("outcome").and_then(Value::as_str) == Some("rejected")
                && response.get("stage").and_then(Value::as_str) == Some(control.source_stage.as_str())
                && match &control.source_detail {
                    Some(detail) => response.get("reasonCode").and_then(Value::as_str) == Some(control.source_code.as_str())
                        && response.get("reason").and_then(Value::as_str) == Some(detail),
                    None => response.get("code").and_then(Value::as_str) == Some(control.source_code.as_str()),
                }
        }),
            "control{} did not hit its declared genuine source stage",control.name);
        let after=compare_state(archive,live,lane,parent.height,&format!("{}-after",control.name))?;
        compare_snapshots(&before,&after,&archive.root.join("diagnostics").join(format!("{lane}-{}-nonmutation.json",control.name)))?;
        if historical_corpus::supports_nu7(profile) && control.name.starts_with("nu7-") {
            archive.record(&json!({"kind":"nu7_control_mutation","reviewCapsuleRole":"mutation","lane":lane,
                "control":control.name,"target":control.target,"parentHeight":parent.height,
                "parentHash":parent.block_hash,"negativeRawSha256":control.raw_sha256,
                "candidateResponse":mutation_response,"candidatePrimitiveReceipts":mutation_receipts,
                "references":mutation_references,"beforeSnapshot":before.receipt(),"afterSnapshot":after.receipt(),
                "acceptedStateUnchanged":true,"actualOriginalControl":true}))?;
            repairs.push(ControlRepair { name: control.name.clone(), target: control.target.clone(),
                parent_height: parent.height, parent_hash: parent.block_hash.clone(),
                negative_raw_sha256: control.raw_sha256.clone() });
        }
    }
    progress.control=None;
    Ok(repairs)
}

fn record_io_sample(archive:&mut Archive,live:&Live,row:&PrefixEntry)->Result<()> {
    if let Some(started) = archive.measurement_started {
        let [stdin,stdout,stderr] = live.protocol_bytes();
        archive.record(&json!({"kind":"io_progress","height":row.height,"blockHash":row.block_hash,
            "elapsedMillis":started.elapsed().as_millis(),"stdinBytes":stdin,"stdoutBytes":stdout,"stderrBytes":stderr}))?;
    }
    Ok(())
}

fn compare_prefix_state(archive:&mut Archive,live:&mut Live,lane:&str,height:u32,progress:&mut Progress)->Result<Option<Snapshot>> {
    compare_state_discard(archive,live,lane,height,"accepted",progress)
}

fn compare_state_discard(archive:&mut Archive,live:&mut Live,lane:&str,height:u32,label:&str,
    progress:&mut Progress)->Result<Option<Snapshot>> {
    progress.phase=format!("state_compare_{label}");
    if !archive.compact_retention() {
        return Ok(Some(compare_state(archive,live,lane,height,label)?));
    }
    let scratch = tempfile::tempdir_in(archive.root.join("snapshots"))?;
    let comparison = compare_state_at(archive,live,lane,height,label,scratch.path());
    let cleanup = scratch.close();
    match (comparison, cleanup) {
        (Ok(_), Ok(())) => Ok(None),
        (Err(error), Ok(())) => Err(error),
        (Ok(_), Err(error)) => Err(error).context("removing compact snapshot scratch"),
        (Err(error), Err(cleanup)) => Err(error.context(format!("removing compact snapshot scratch also failed: {cleanup:#}"))),
    }
}

pub(crate) fn compare_state(archive:&mut Archive,live:&mut Live,lane:&str,height:u32,label:&str)->Result<Snapshot> {
    ensure!(!archive.compact_retention(), "compact retention only supports discarded comparison snapshots");
    let base=archive.root.join("snapshots").join(lane).join(format!("{height:010}-{label}"));
    compare_state_at(archive,live,lane,height,label,&base)
}

fn capture_snapshot(archive:&mut Archive,session:&mut Session,base:&Path,lane:&str,height:u32,label:&str,
    source:&str)->Result<Snapshot> {
    let compact = archive.compact_retention();
    let started = Instant::now();
    if compact {
        archive.record(&json!({"kind":"compact_snapshot_start","lane":lane,"height":height,"label":label,
            "source":source,"phase":"snapshot_capture","identity":{"lane":lane,"height":height,"source":source}}))?;
    }
    match snapshot(session,base) {
        Ok(snapshot) => {
            if compact {
                archive.record(&json!({"kind":"compact_snapshot_complete","lane":lane,"height":height,"label":label,
                    "source":source,"phase":"snapshot_capture","durationMillis":started.elapsed().as_millis(),
                    "snapshotBytes":snapshot.bytes,"snapshot":snapshot.receipt()}))?;
            }
            Ok(snapshot)
        }
        Err(error) => {
            if compact {
                archive.record(&json!({"kind":"compact_snapshot_failed","lane":lane,"height":height,"label":label,
                    "source":source,"phase":"snapshot_capture","durationMillis":started.elapsed().as_millis(),
                    "error":format!("{error:#}")}))?;
            }
            Err(error)
        }
    }
}

fn compare_state_at(archive:&mut Archive,live:&mut Live,lane:&str,height:u32,label:&str,base:&Path)->Result<Snapshot> {
    let compact = archive.compact_retention();
    let started = Instant::now();
    if compact {
        archive.record(&json!({"kind":"compact_state_comparison_start","lane":lane,"height":height,"label":label,
            "phase":"state_compare","identity":{"lane":lane,"height":height}}))?;
    }
    let mut snapshots = Vec::with_capacity(4);
    let mut stored_nsm_value_balances = serde_json::Map::new();
    let result = (|| {
        let candidate=capture_snapshot(archive,&mut live.candidate.lean,&base.join("candidate"),lane,height,label,"candidate")?;
        if candidate.state.get("era").and_then(Value::as_str) == Some("nu7") {
            let history = candidate.state.get("history").context("NU7 candidate snapshot lacks history metadata")?;
            require_u64(history, "branchId", 0x7719_0ad9)?;
        }
        stored_nsm_value_balances.insert("candidate".to_owned(), json!(candidate.stored_nsm_value_balance));
        snapshots.push(json!({"source":"candidate","snapshot":candidate.receipt()}));
        if let Some(source)=live.era.as_mut() {
            let era=capture_snapshot(archive,source,&base.join("era-reference"),lane,height,label,"era-reference")?;
            stored_nsm_value_balances.insert("era-reference".to_owned(), json!(era.stored_nsm_value_balance));
            snapshots.push(json!({"source":"era-reference","snapshot":era.receipt()}));
            compare_snapshots(&candidate,&era,&archive.root.join("diagnostics").join(format!("{lane}-{height:010}-{label}-era.json")))?;
        }
        if let Some(source)=live.legacy.as_mut(){
            let legacy=capture_snapshot(archive,source,&base.join("legacy-reference"),lane,height,label,"legacy-reference")?;
            stored_nsm_value_balances.insert("legacy-reference".to_owned(), json!(legacy.stored_nsm_value_balance));
            snapshots.push(json!({"source":"legacy-reference","snapshot":legacy.receipt()}));
            compare_snapshots(&candidate,&legacy,&archive.root.join("diagnostics").join(format!("{lane}-{height:010}-{label}-legacy.json")))?;
        }
        if let Some(source)=live.canopy.as_mut(){
            let canopy=capture_snapshot(archive,source,&base.join("canopy-reference"),lane,height,label,"canopy-reference")?;
            stored_nsm_value_balances.insert("canopy-reference".to_owned(), json!(canopy.stored_nsm_value_balance));
            snapshots.push(json!({"source":"canopy-reference","snapshot":canopy.receipt()}));
            compare_snapshots(&candidate,&canopy,&archive.root.join("diagnostics").join(format!("{lane}-{height:010}-{label}-canopy.json")))?;
        }
        let mut event=json!({"kind":"complete_state_equal","lane":lane,"height":height,"label":label,
            "comparisonOutcome":"identical","snapshotRetention":if compact {"comparisonReceiptsOnly"} else {"fullRawSnapshots"},
            "snapshots":snapshots,"storedNsmValueBalances":stored_nsm_value_balances,
            "legacyPresent":live.legacy.is_some(),"canopyPresent":live.canopy.is_some()});
        if !compact {
            event["counts"]=json!(candidate.counts);
            event["state"]=candidate.state.clone();
        }
        archive.record(&event)?;
        Ok(candidate)
    })();
    match result {
        Ok(snapshot) => {
            if compact {
                archive.record(&json!({"kind":"compact_state_comparison_complete","lane":lane,"height":height,"label":label,
                    "phase":"state_compare","durationMillis":started.elapsed().as_millis(),
                    "comparisonOutcome":"identical","snapshots":snapshots}))?;
            }
            Ok(snapshot)
        }
        Err(error) => {
            if compact {
                archive.record(&json!({"kind":"compact_state_comparison_failed","lane":lane,"height":height,"label":label,
                    "phase":"state_compare","durationMillis":started.elapsed().as_millis(),
                    "snapshots":snapshots,"error":format!("{error:#}")}))?;
            }
            Err(error)
        }
    }
}

pub(crate) fn adapter_args(mode:&str,options:&Options)->Vec<String> {
    vec![mode.to_owned(),"--profile".to_owned(),options.profile.display().to_string(),"--params".to_owned(),options.params.display().to_string()]
}

fn hello(session:&mut Session,profile:&LoadedProfile,pin:&str)->Result<Value> {
    let response=session.call(&json!({"schemaVersion":2,"command":"hello"}))?;
    require_outcome(&response,"ok")?;
    require_string(&response,"profileId",&profile.document.profile_id)?;
    require_string(&response,"profileSha256",&profile.sha256)?;
    require_string(&response,"sourcePin",pin)?;
    Ok(response)
}

pub(crate) fn identities(options:&Options,profile:&LoadedProfile)->Result<Value> {
    let mut binaries=BTreeMap::new();
    let runner = std::env::current_exe().context("locating historical host executable")?;
    binaries.insert("runner", json!({"sha256":sha256_file(&runner)?,"bytes":fs::metadata(&runner)?.len()}));
    for (name,path) in [("worker",&options.worker),("era",&options.era_adapter),("legacy",&options.legacy_adapter)] {
        ensure!(fs::metadata(path)?.is_file() && fs::metadata(path)?.permissions().mode()&0o111!=0,"{name} is not an executable regular file");
        binaries.insert(name,json!({"sha256":sha256_file(path)?,"bytes":fs::metadata(path)?.len()}));
    }
    if let Some(path)=options.canopy_adapter.as_ref(){
        ensure!(fs::metadata(path)?.is_file() && fs::metadata(path)?.permissions().mode()&0o111!=0,"Canopy reference is not executable");
        binaries.insert("canopy",json!({"sha256":sha256_file(path)?,"bytes":fs::metadata(path)?.len()}));
    }
    if let Some(path) = std::env::var_os(HISTORY_BLAKE2B_ENV).map(PathBuf::from) {
        let metadata = fs::metadata(&path).context("reading selected history BLAKE2b executable")?;
        ensure!(path.is_absolute() && metadata.is_file() && metadata.permissions().mode() & 0o111 != 0,
            "history BLAKE2b backend is not an absolute executable file");
        binaries.insert("historyBlake2b", json!({"sha256": sha256_file(&path)?, "bytes": metadata.len()}));
    }
    let mut parameters=BTreeMap::new();
    for parameter in &profile.document.parameters {
        let path=options.params.join(&parameter.name);
        let hash=sha256_file(&path)?;
        ensure!(hash==parameter.sha256 && fs::metadata(&path)?.len()==parameter.bytes,"parameter artifact{} changed",parameter.name);
        parameters.insert(parameter.name.as_str(),json!({"sha256":hash,"bytes":parameter.bytes,"role":parameter.role}));
    }
    let mut source_archives = BTreeMap::new();
    for source in &profile.document.sources {
        let upstream = if source.role == "canopy" { "zebra" } else { "zcash" };
        let path = options.source_archives.join(format!("{upstream}-{}.tar.gz", source.revision));
        let hash = sha256_file(&path).with_context(|| format!("reading captured {} source archive", source.role))?;
        ensure!(hash == source.archive_sha256, "captured {} source archive changed", source.role);
        source_archives.insert(source.role.as_str(), json!({"revision":source.revision,
            "sha256":hash,"bytes":fs::metadata(&path)?.len()}));
    }
    ensure!(sha256_file(&options.profile)?==profile.sha256,"runtime profile changed after load");
    Ok(json!({"schemaVersion":2,"profileId":profile.document.profile_id,"profileSha256":profile.sha256,
        "sources":profile.document.sources,"sourceArchives":source_archives,"parameters":parameters,"binaries":binaries}))
}

fn close_identities(options: &Options, profile: &LoadedProfile, before: &Value, output: &Path) -> Result<()> {
    match identities(options, profile) {
        Ok(after) => {
            write_json(&output.join("identities-after.json"), &after)?;
            ensure!(&after == before, "source/profile/parameter/binary identity changed during replay");
            Ok(())
        }
        Err(error) => {
            write_json(&output.join("identities-after.json"), &json!({"outcome":"operational",
                "error":format!("{error:#}")}))?;
            Err(error)
        }
    }
}

pub(crate) fn inventory_files(root:&Path,directory:&Path,output:&mut impl Write)->Result<()> {
    let mut paths=fs::read_dir(directory)?.map(|entry|entry.map(|entry|entry.path())).collect::<std::io::Result<Vec<_>>>()?;
    paths.sort_unstable();
    for path in paths {
        let metadata=fs::symlink_metadata(&path)?;
        ensure!(!metadata.file_type().is_symlink(),"case inventory contains a symbolic link");
        if metadata.is_dir(){inventory_files(root,&path,output)?;}else{
            ensure!(metadata.is_file(),"case inventory contains a special file");
            serde_json::to_writer(&mut *output,&json!({"path":path.strip_prefix(root)?.to_str().context("nonUTF8casepath")?,
                "bytes":metadata.len(),"sha256":sha256_file(&path)?}))?;
            output.write_all(b"\n")?;
        }
    }
    Ok(())
}

pub(crate) fn verify_case(case:&Path,current_identities:&Value)->Result<Value> {
    let document:Value=serde_json::from_slice(&historical_corpus::read_bounded(&case.join("retained-case.json"),4*1024*1024)?)?;
    require_u64(&document,"schemaVersion",2)?;
    require_string(&document,"kind","historical-era-replay")?;
    ensure!(matches!(string(&document,"status")?,"failure"|"completed_not_promoted"|"replayed_not_promoted"|"minimized_not_promoted"),
        "retained historical case status is not replayable");
    ensure!(document.get("identities")==Some(current_identities),"historical replay binary/source/profile/parameter identities changed");
    require_string(&document,"inputInventorySha256",&sha256_file(&case.join("input-files.jsonl"))?)?;
    let mut actual = Sha256::new();
    inventory_files(case, &case.join("inputs"), &mut actual)?;
    require_string(&document, "inputInventorySha256", &hex::encode(actual.finalize()))?;
    Ok(document)
}

pub(crate) fn parse_options(root:PathBuf,args:&[String],qualification:bool)->Result<Options> {
    let allowed:BTreeSet<&str>=["--root","--profile","--corpus","--case","--adapter","--legacy-adapter","--canopy-adapter",
        "--worker","--params","--source-archives","--output","--deadline-secs","--stop-height","--fuzz-seconds","--fuzz-seed"].into_iter().collect();
    let mut values=BTreeMap::new();
    let mut measure_io = false;
    let mut args=args.iter();
    while let Some(name)=args.next(){
        if name == "--measure-io" {
            ensure!(!measure_io, "duplicate --measure-io");
            measure_io = true;
            continue;
        }
        ensure!(allowed.contains(name.as_str()),"unknown historical option{name}");
        let value=args.next().with_context(||format!("{name} needs a value"))?;
        ensure!(!value.starts_with("--") && values.insert(name.as_str(),value.as_str()).is_none(),"missing or duplicate historical option{name}");
    }
    let selected_root = values.get("--root").map_or(root.as_path(), |value| Path::new(*value));
    let root = selected_root.canonicalize()
        .with_context(|| format!("opening historical repository root {}", selected_root.display()))?;
    let path=|name:&str|->Result<PathBuf>{
        let value=values.get(name).with_context(||format!("missing{name}"))?;
        let path=PathBuf::from(value);
        Ok(if path.is_absolute(){path}else{root.join(path)})
    };
    let retained_case=if values.contains_key("--case"){Some(path("--case")?)}else{None};
    ensure!(!(retained_case.is_some() && values.contains_key("--corpus")),"--case and --corpus are mutually exclusive");
    ensure!(!qualification || retained_case.is_none(),"qualification takes original corpus, not an existing status claim");
    let corpus=if let Some(case)=retained_case.as_ref(){case.join("inputs/corpus")}else{path("--corpus")?};
    let seconds=values.get("--deadline-secs").map(|value|value.parse::<u64>()).transpose()?.unwrap_or(86_400);
    ensure!(seconds>=60,"historical deadline must allow real parameter/proof startup");
    let deadline=Instant::now().checked_add(Duration::from_secs(seconds)).context("historical operation deadline overflow")?;
    let fuzz_seconds=values.get("--fuzz-seconds").map(|value|value.parse::<u64>()).transpose()?.unwrap_or(if qualification{60}else{0});
    ensure!(fuzz_seconds<seconds,"fuzz duration consumes the entire operation deadline");
    ensure!(!measure_io || (!qualification && retained_case.is_none() && fuzz_seconds == 0),
        "--measure-io requires a non-qualification replay of an original corpus with fuzzing disabled");
    let options=Options {profile:path("--profile")?,corpus,era_adapter:path("--adapter")?,legacy_adapter:path("--legacy-adapter")?,
        canopy_adapter:if values.contains_key("--canopy-adapter"){Some(path("--canopy-adapter")?)}else{None},worker:path("--worker")?,
        params:path("--params")?,source_archives:path("--source-archives")?,output:path("--output")?,deadline,
        stop_height:values.get("--stop-height").map(|value|value.parse()).transpose()?,
        fuzz_seconds,fuzz_seed:values.get("--fuzz-seed").map(|value|value.parse()).transpose()?.unwrap_or(0x5035_4552_4153),
        qualification,measure_io,retained_case,focus_control:None,root};
    Ok(options)
}

pub(crate) fn array<'a>(value:&'a Value,key:&str)->Result<&'a [Value]> {
    value.get(key).and_then(Value::as_array).map(Vec::as_slice).with_context(||format!("missing array{key}"))
}
pub(crate) fn string<'a>(value:&'a Value,key:&str)->Result<&'a str> {
    value.get(key).and_then(Value::as_str).with_context(||format!("missing string{key}"))
}
pub(crate) fn number(value:&Value,key:&str)->Result<u64> {
    value.get(key).and_then(Value::as_u64).with_context(||format!("missing unsigned{key}"))
}
#[cfg(test)]
mod transport_tests {
    use super::*;

    fn checked_profile(name: &str, nu8: Option<Value>) -> anyhow::Result<LoadedProfile> {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../profiles").join(name);
        let mut document: Value = serde_json::from_slice(&std::fs::read(path)?)?;
        if let Some(value) = nu8 {
            document["consensus"]["activations"]["nu8"] = value;
        }
        load_document(&document)
    }

    fn load_document(document: &Value) -> anyhow::Result<LoadedProfile> {
        let file = tempfile::NamedTempFile::new()?;
        std::fs::write(file.path(), serde_json::to_vec(document)?)?;
        LoadedProfile::load(file.path())
    }

    fn initialize_request(profile: &LoadedProfile) -> Value {
        let genesis = &profile.document.consensus.genesis;
        let block = json!({"rawSha256": genesis.raw_sha256, "hash": genesis.block_hash,
            "parentHash": "", "version": 0, "time": 0, "nBits": 0, "merkleRoot": "",
            "commitment": "", "rawSize": 0, "transactions": []});
        let job = json!({"kind": 0, "height": 0, "parentHash": "", "blockHash": genesis.block_hash,
            "rawSha256": genesis.raw_sha256, "profileSha256": profile.sha256, "txIndex": 0,
            "joinSplitIndex": 0, "previousOutputs": [], "sproutFrontier": "", "saplingFrontier": "",
            "sproutAnchorTrees": [], "history": null});
        let receipt = json!({"job": job, "ok": true, "code": "", "sigops": 0, "merkleRoot": "",
            "mutated": false, "sproutRoot": "", "sproutFrontier": "", "saplingRoot": "",
            "saplingFrontier": "", "anchorTrace": [], "history": null, "recoveredOutputs": [],
            "proofs": [], "spendSignatures": [], "bindingSignatures": []});
        serde_json::to_value(InitializeRequest { schema_version: 2, command: "initialize",
            profile_id: &profile.document.profile_id, profile_sha256: &profile.sha256,
            consensus: &profile.document.consensus, zebra_compatible: profile.document.network.zebra_compatible,
            block: &block, receipt: &receipt }).unwrap()
    }

    #[test]
    fn scheduled_nu8_survives_initialize_transport() {
        for (name, height) in [("configured-regtest-nu7.json", 482),
            ("zcash-historical-mainnet-nu7.json", 3_543_407)] {
            let profile = checked_profile(name, Some(json!(height))).unwrap();
            let request = initialize_request(&profile);
            assert_eq!(request["consensus"]["activations"]["nu8"], json!(height));
            validate_initialize_transport(&request, &profile).unwrap();
        }
    }

    #[test]
    fn nu8_transport_accepts_unscheduled_and_binds_scheduled_profiles() {
        for (name, height) in [("configured-regtest-nu7.json", 482),
            ("zcash-historical-mainnet-nu7.json", 3_543_407)] {
            for input in [None, Some(Value::Null)] {
                let profile = checked_profile(name, input).unwrap();
                assert_eq!(profile.document.consensus.activations.nu8, None);
                let mut request = initialize_request(&profile);
                assert!(request["consensus"]["activations"].get("nu8").is_none());
                validate_initialize_transport(&request, &profile).unwrap();
                request["consensus"]["activations"]["nu8"] = Value::Null;
                validate_initialize_transport(&request, &profile).unwrap();
            }
            let profile = checked_profile(name, Some(json!(height))).unwrap();
            let request = initialize_request(&profile);
            let decoded: Consensus = serde_json::from_value(request["consensus"].clone()).unwrap();
            assert_eq!(decoded.activations.nu8, Some(height));
            for value in [None, Some(Value::Null), Some(json!(height + 1))] {
                let mut altered = request.clone();
                let activations = altered["consensus"]["activations"].as_object_mut().unwrap();
                if let Some(value) = value {
                    activations.insert("nu8".into(), value);
                } else {
                    activations.remove("nu8");
                }
                assert_eq!(validate_initialize_transport(&altered, &profile).unwrap_err().to_string(),
                    "initialize request consensus differs from the checked profile");
            }
        }
    }

    #[test]
    fn nu8_transport_rejects_unknown_fields_and_invalid_values() {
        for (name, height) in [("configured-regtest-nu7.json", 482),
            ("zcash-historical-mainnet-nu7.json", 3_543_407)] {
            let profile = checked_profile(name, Some(json!(height))).unwrap();
            let request = initialize_request(&profile);
            let mut unknown = request.clone();
            let fields = unknown["consensus"]["activations"].as_object_mut().unwrap();
            fields.remove("nu8");
            fields.insert("futureUnknown".into(), json!(height));
            assert_eq!(validate_initialize_transport(&unknown, &profile).unwrap_err().to_string(),
                "initialize activations has the wrong fields");
            for value in [json!(-1), json!(u64::from(u32::MAX) + 1), json!("482"),
                json!(true), json!(1.5), json!([]), json!({})] {
                let mut invalid = request.clone();
                invalid["consensus"]["activations"]["nu8"] = value;
                assert!(validate_initialize_transport(&invalid, &profile).is_err());
            }
        }
        let profile = checked_profile("zcash-historical-mainnet-nu7.json", None).unwrap();
        for value in [None, Some(Value::Null)] {
            let mut request = initialize_request(&profile);
            let activations = request["consensus"]["activations"].as_object_mut().unwrap();
            if let Some(value) = value {
                activations.insert("nu7".into(), value);
            } else {
                activations.remove("nu7");
            }
            assert!(validate_initialize_transport(&request, &profile).is_err());
        }
    }

    #[test]
    fn nu8_invalid_predecessor_schedules_fail_profile_loading() {
        for (name, height) in [("configured-regtest-nu7.json", 482),
            ("zcash-historical-mainnet-nu7.json", 3_543_407)] {
            let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../profiles").join(name);
            let original: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
            for cutoff in [height - 2, height - 3] {
                let mut document = original.clone();
                document["consensus"]["activations"]["nu8"] = json!(cutoff);
                assert!(load_document(&document).err().unwrap().to_string().contains("nu8 activation is out of order"));
            }
            let mut document = original;
            document["consensus"]["activations"]["nu7"] = Value::Null;
            document["consensus"]["activations"]["nu8"] = json!(height);
            assert!(load_document(&document).err().unwrap().to_string().contains("nu8 activation is out of order"));
        }
    }

    #[test]
    fn requires_exact_supported_orchard_circuits() {
        let expected = ["InsecurePreNu6_2", "FixedPostNu6_2", "PostNu6_3"];
        assert!(require_exact_string_array(&json!({"orchardCircuits": expected}), "orchardCircuits", &expected).is_ok());
        for actual in [
            json!(["FixedPostNu6_2", "InsecurePreNu6_2"]),
            json!(["InsecurePreNu6_2"]),
            json!(["InsecurePreNu6_2", "FixedPostNu6_2"]),
            json!(["InsecurePreNu6_2", "FixedPostNu6_2", "PostNu6_3", "Nu7"]),
            json!("InsecurePreNu6_2"),
        ] {
            assert!(require_exact_string_array(&json!({"orchardCircuits": actual}), "orchardCircuits", &expected).is_err());
        }
    }

    #[test]
    fn circuit_revision_is_not_a_receipt_selected_job_field() {
        assert!(!JOB_FIELDS.contains(&"orchardCircuit") && !JOB_FIELDS.contains(&"orchardCircuits"));
    }
    #[test]
    fn recognizes_only_canonical_orchard_length_diagnostics() {
        let diagnostic = parse_orchard_proof_length(
            "Orchard proof has non-canonical length 4991; expected 4992 bytes",
        ).expect("exact short-proof diagnostic");
        assert_eq!(diagnostic["actualProofLength"].as_u64(), Some(4991));
        assert_eq!(diagnostic["expectedProofLength"].as_u64(), Some(4992));
        assert_eq!(diagnostic["actionCount"].as_u64(), Some(1));
        for reason in [
            "block deserialization failed",
            "Orchard proof has non-canonical length 4991; expected 4992",
            "Orchard proof has non-canonical length 4991; expected 4993 bytes",
            "Orchard proof has non-canonical length 4992; expected 4992 bytes",
        ] {
            assert!(parse_orchard_proof_length(reason).is_err(), "{reason}");
        }
    }

}

pub(crate) fn require_string(value:&Value,key:&str,expected:&str)->Result<()> {
    ensure!(string(value,key)?==expected,"unexpected{key}: expected{expected}, observed{}",value.get(key).unwrap_or(&Value::Null));Ok(())
}
fn require_exact_string_array(value: &Value, key: &str, expected: &[&str]) -> Result<()> {
    let actual = value.get(key).and_then(Value::as_array).with_context(|| format!("missing array{key}"))?;
    ensure!(actual.len() == expected.len()
        && actual.iter().zip(expected).all(|(actual, expected)| actual.as_str() == Some(*expected)),
        "unexpected {key} capability");
    Ok(())
}

pub(crate) fn require_u64(value:&Value,key:&str,expected:u64)->Result<()> {
    ensure!(number(value,key)?==expected,"unexpected{key}: expected{expected}");Ok(())
}
pub(crate) fn require_outcome(value:&Value,expected:&str)->Result<()> {require_string(value,"outcome",expected)}

fn print_help(command:&str) {
    println!("cargo xtask {command} --profile FILE --corpus DIR --adapter ERA --legacy-adapter PHGR --worker LEAN --params DIR --source-archives DIR --output FRESH [--root REPOSITORY] [--canopy-adapter ZEBRA] [--stop-height N] [--deadline-secs N] [--fuzz-seconds N] [--fuzz-seed N]\n\nUse --case RETAINED instead of --corpus to verify and replay original retained inputs. Every run reconstructs state from the configured genesis. Mainnet uses the same engine and explicit unchanged Mainnet profile; Regtest evidence is never a Mainnet replay claim.");
    if command == "history-replay" {
        println!("\n--measure-io enables compact digest-only protocol retention and temporary comparison snapshots for an original corpus through every supported era. It rejects retained cases, fuzzing, and corpora with controls; qualification always retains full raw protocol logs and snapshots.");
    }
}
