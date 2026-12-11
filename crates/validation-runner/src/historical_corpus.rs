//! Source-bound sequential historical inputs; raw history is never loaded wholesale.

use crate::historical_io::{fresh_file, read_line, sha256_file};
use validation_core::historical::{
    resolve_corpus_path, validate_hex, LoadedProfile, PrefixEntry, ERA_PIN, MAX_BLOCK_BYTES, ZEBRA_PIN,
};
use anyhow::{bail, ensure, Context, Result};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File},
    io::{BufReader, Read, Write},
    path::{Path, PathBuf},
};

const INDEX_LINE_LIMIT: usize = 1024 * 1024;

#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Manifest {
    pub(crate) schema_version: u32,
    pub(crate) profile_id: String,
    pub(crate) profile_sha256: String,
    pub(crate) source_pin: String,
    pub(crate) first_height: u32,
    pub(crate) last_height: u32,
    pub(crate) received_at: u64,
    pub(crate) index_sha256: String,
    pub(crate) controls_sha256: String,
    pub(crate) selected_snapshots: Vec<u32>,
    pub(crate) generation: Value,
    pub(crate) coverage: Value,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(crate) struct Control {
    pub(crate) name: String,
    pub(crate) parent_height: u32,
    pub(crate) parent_hash: String,
    pub(crate) raw_sha256: String,
    pub(crate) path: String,
    pub(crate) target: String,
    pub(crate) source_code: String,
    pub(crate) source_stage: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) source_detail: Option<String>,
    pub(crate) targeted_native_kind: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) witness_height: Option<u32>,
}

pub(crate) struct Corpus {
    pub(crate) root: PathBuf,
    pub(crate) manifest: Manifest,
    pub(crate) controls: BTreeMap<u32, Vec<Control>>,
    manifest_sha256: String,
}

pub(crate) struct Index {
    input: BufReader<File>,
    next_height: u64,
}

impl Index {
    pub(crate) fn open(path: &Path) -> Result<Self> {
        Ok(Self { input: BufReader::new(File::open(path)?), next_height: 0 })
    }

    pub(crate) fn next(&mut self) -> Result<Option<PrefixEntry>> {
        let Some(line) = read_line(&mut self.input, INDEX_LINE_LIMIT)? else { return Ok(None); };
        let row: PrefixEntry = serde_json::from_slice(&line).context("decoding historical index row")?;
        ensure!(u64::from(row.height) == self.next_height, "historical index skips or reorders height{}", self.next_height);
        validate_hex(&row.block_hash, Some(32), "index block hash")?;
        validate_hex(&row.raw_sha256, Some(32), "index raw SHA-256")?;
        ensure!(!row.path.is_empty() && Path::new(&row.path).components().all(|part| matches!(part, std::path::Component::Normal(_))),
            "historical raw path escapes corpus");
        self.next_height += 1;
        Ok(Some(row))
    }
}

/// NU7 is available only when its deployment and NSM parameters are both explicit.
/// A scheduled activation without the parameters remains the preserved legacy cutoff.
pub(crate) fn supports_nu7(profile: &LoadedProfile) -> bool {
    profile.document.consensus.activations.nu7.is_some()
        && profile.document.consensus.nu7.is_some()
}

impl Corpus {
    pub(crate) fn open(root: &Path, profile: &LoadedProfile) -> Result<Self> {
        let root = root.canonicalize().context("opening historical corpus")?;
        let manifest_raw = read_bounded(&root.join("manifest.json"), 4 * 1024 * 1024)?;
        let manifest_sha256 = hex::encode(Sha256::digest(&manifest_raw));
        let manifest: Manifest = serde_json::from_slice(&manifest_raw).context("decoding historical corpus manifest")?;
        ensure!(manifest.schema_version == 2 && manifest.first_height == 0, "historical corpus must start from genesis under schema2");
        ensure!(manifest.profile_id == profile.document.profile_id && manifest.profile_sha256 == profile.sha256,
            "historical corpus/profile identity mismatch");
        ensure!(!profile.document.consensus.activations.unsupported_nu8_at(manifest.last_height),
            "historical corpus reaches unsupported nu8");
        let source = if profile.document.consensus.activations.nu5.is_some_and(|height| manifest.last_height >= height) {
            ZEBRA_PIN
        } else {
            ERA_PIN
        };
        ensure!(manifest.source_pin == source, "historical corpus does not bind the producer for its final era");
        ensure!(manifest.generation.is_object() && manifest.coverage.is_object(), "historical corpus metadata missing");
        validate_hex(&manifest.index_sha256, Some(32), "historical index SHA-256")?;
        validate_hex(&manifest.controls_sha256, Some(32), "historical controls SHA-256")?;
        ensure!(sha256_file(&root.join("prefix.index.jsonl"))? == manifest.index_sha256,
            "historical raw index changed");
        ensure!(sha256_file(&root.join("controls.index.jsonl"))? == manifest.controls_sha256,
            "historical control index changed");
        let mut previous = None;
        for height in &manifest.selected_snapshots {
            ensure!(*height <= manifest.last_height && previous.is_none_or(|previous| previous < *height),
                "snapshot heights are outside history or not strictly ordered");
            previous = Some(*height);
        }
        let mut index = Index::open(&root.join("prefix.index.jsonl"))?;
        let mut last = None;
        while let Some(row) = index.next()? {
            if row.height == 0 {
                ensure!(row.block_hash == profile.document.consensus.genesis.block_hash
                    && row.raw_sha256 == profile.document.consensus.genesis.raw_sha256,
                    "historical raw index substitutes a different genesis");
            }
            last = Some(row.height);
        }
        ensure!(last == Some(manifest.last_height), "historical manifest and raw index length differ");
        let mut controls: BTreeMap<u32, Vec<Control>> = BTreeMap::new();
        let mut names = BTreeSet::new();
        let mut input = BufReader::new(File::open(root.join("controls.index.jsonl"))?);
        while let Some(line) = read_line(&mut input, INDEX_LINE_LIMIT)? {
            ensure!(names.len() < 100_000, "historical controls exceed operational index limit");
            let row: Control = serde_json::from_slice(&line).context("decoding historical control row")?;
            ensure!(row.parent_height <= manifest.last_height && !row.name.is_empty()
                && row.name.bytes().all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'_'))
                && names.insert(row.name.clone()), "invalid or duplicate historical control");
            validate_hex(&row.parent_hash, Some(32), "control parent hash")?;
            validate_hex(&row.raw_sha256, Some(32), "control raw SHA-256")?;
            ensure!(!row.target.is_empty() && !row.source_code.is_empty() && !row.source_stage.is_empty(),
                "control omits actual source rejection target");
            if row.source_code == "zebra_rejected" {
                ensure!(row.source_detail.as_ref().is_some_and(|detail| !detail.is_empty() && detail.len() <= 8192),
                    "Zebra control omits its actual bounded rejection detail");
            }
            ensure!(row.targeted_native_kind.is_none_or(|kind| kind <= 17), "control targets unknown primitive kind");
            ensure!(!row.path.is_empty() && Path::new(&row.path).components().all(|part| matches!(part, std::path::Component::Normal(_))),
                "control raw path escapes corpus");
            let next_height = row.parent_height.checked_add(1).context("control parent height overflow")?;
            ensure!(!profile.document.consensus.activations.unsupported_nu8_at(next_height),
                "historical control reaches unsupported nu8");
            ensure!(row.witness_height.is_none_or(|height| height == next_height),
                "historical control witness height is not the actual next height");
            if row.target == "nu7_boundary" {
                if supports_nu7(profile) {
                    bail!("NU7-capable corpus must not retain a legacy NU7 refusal control");
                }
                ensure!(profile.document.consensus.activations.nu7 == Some(next_height)
                    && row.witness_height == Some(next_height)
                    && row.targeted_native_kind.is_none() && row.source_stage == "capability"
                    && row.source_code == "nu7" && row.source_detail.is_none(),
                    "NU7 capability control is not an actual parent-derived refusal");
            } else {
                ensure!(!matches!(row.target.as_str(), "nu6_boundary" | "nu6_1_boundary" | "nu6_2_boundary" | "nu6_3_boundary"),
                    "obsolete capability control target");
            }
            controls.entry(row.parent_height).or_default().push(row);
        }
        let corpus = Self { root, manifest, controls, manifest_sha256 };
        corpus.require_configured_endpoint(profile)?;
        Ok(corpus)
    }


    pub(crate) fn index(&self) -> Result<Index> { Index::open(&self.root.join("prefix.index.jsonl")) }

    pub(crate) fn raw(&self, relative: &str, expected_sha256: &str) -> Result<Vec<u8>> {
        let path = resolve_corpus_path(&self.root, relative)?;
        let raw = read_bounded(&path, MAX_BLOCK_BYTES)?;
        ensure!(hex::encode(Sha256::digest(&raw)) == expected_sha256,
            "original historical raw bytes changed: {relative}");
        Ok(raw)
    }

    pub(crate) fn retain_metadata(&self, destination: &Path) -> Result<()> {
        ensure!(!destination.exists(), "retained corpus metadata already exists");
        fs::create_dir_all(destination)?;
        for (name, expected) in [("prefix.index.jsonl", &self.manifest.index_sha256),
            ("controls.index.jsonl", &self.manifest.controls_sha256)] {
            fs::copy(self.root.join(name), destination.join(name))?;
            ensure!(sha256_file(&destination.join(name))? == *expected, "historical metadata changed during retention");
        }
        fs::copy(self.root.join("manifest.json"), destination.join("manifest.json"))?;
        ensure!(sha256_file(&destination.join("manifest.json"))? == self.manifest_sha256,
            "original historical manifest changed during retention");
        Ok(())
    }
    /// Configured legacy lanes end immediately before their next scheduled upgrade.
    /// NU7-capable lanes instead require an admitted post-activation original.
    fn require_configured_endpoint(&self, profile: &LoadedProfile) -> Result<()> {
        if profile.document.network.kind != validation_core::historical::NetworkKind::ConfiguredRegtest {
            return Ok(());
        }
        let activations = &profile.document.consensus.activations;
        if supports_nu7(profile) {
            let activation = activations.nu7.context("NU7-capable profile omits its activation")?;
            ensure!(self.manifest.last_height > activation,
                "NU7-capable corpus has no admitted post-activation original");
            return Ok(());
        }
        if !activations.nu6.is_some_and(|height| height <= self.manifest.last_height) {
            return Ok(());
        }
        let nu6_3_active = activations.nu6_3.is_some_and(|height| height <= self.manifest.last_height);
        let next_upgrade = if nu6_3_active {
            activations.nu7.context("configured NU6.3 corpus omits the recorded NU7 boundary")?
        } else if activations.nu6_2.is_some_and(|height| height <= self.manifest.last_height) {
            activations.nu6_3.context("configured NU6.2 corpus omits the recorded NU6.3 boundary")?
        } else if activations.nu6_1.is_some_and(|height| height <= self.manifest.last_height) {
            activations.nu6_2.context("configured NU6.1 corpus omits the recorded NU6.2 boundary")?
        } else {
            activations.nu6_1.context("configured NU6 corpus omits the recorded NU6.1 boundary")?
        };
        ensure!(self.manifest.last_height.checked_add(1) == Some(next_upgrade),
            "configured NU6 corpus does not end immediately before its next upgrade");
        Ok(())
    }


    pub(crate) fn require_full_era_inventory(&self, profile: &LoadedProfile) -> Result<()> {
        ensure!(!self.controls.is_empty(), "qualification has no consensus controls");
        let activations = &profile.document.consensus.activations;
        let nu7_supported = supports_nu7(profile);
        if profile.document.network.kind == validation_core::historical::NetworkKind::ConfiguredRegtest
            && activations.nu6_3.is_some_and(|height| height <= self.manifest.last_height)
            && !nu7_supported
        {
            let mut boundary = self.controls.values().flatten().filter(|control| control.target == "nu7_boundary");
            let (Some(first), Some(second), None) = (boundary.next(), boundary.next(), boundary.next())
                else { bail!("configured NU6.3 qualification requires two actual NU7 capability controls"); };
            ensure!(first.parent_height == self.manifest.last_height
                && second.parent_height == self.manifest.last_height && first.raw_sha256 != second.raw_sha256,
                "NU7 controls require distinct raw candidates at the final supported parent");
        }
        if let Some(activation) = activations.nu7 {
            if nu7_supported
                && profile.document.network.kind == validation_core::historical::NetworkKind::ConfiguredRegtest
            {
                ensure!(self.manifest.last_height > activation,
                    "NU7 qualification must include an admitted post-activation original");
            } else if !nu7_supported {
                ensure!(self.manifest.last_height < activation,
                    "historical qualification extends into unsupported NU7");
            }
        }
        let supported_eras = if nu7_supported && activations.nu7.is_some_and(|height| height <= self.manifest.last_height) {
            11
        } else if activations.nu6_3.is_some_and(|height| height <= self.manifest.last_height) {
            10
        } else if activations.nu6_2.is_some_and(|height| height <= self.manifest.last_height) {
            9
        } else if activations.nu6_1.is_some_and(|height| height <= self.manifest.last_height) {
            8
        } else if activations.nu6.is_some_and(|height| height <= self.manifest.last_height) {
            7
        } else if activations.nu5.is_some() {
            6
        } else {
            5
        };
        for (era, height) in activations.ordered().into_iter().take(supported_eras) {
            let height = height.with_context(|| format!("full historical qualification omits {era}"))?;
            ensure!(height.checked_add(1).is_some_and(|last| last <= self.manifest.last_height),
                "qualification stops before the {era} boundary triplet");
        }
        for height in activations.boundary_heights(self.manifest.last_height) {
            ensure!(self.manifest.selected_snapshots.binary_search(&height).is_ok(),
                "qualification omits complete state at boundary height{height}");
        }
        if nu7_supported
            && profile.document.network.kind == validation_core::historical::NetworkKind::ConfiguredRegtest
            && activations.nu7.is_some_and(|height| height <= self.manifest.last_height)
        {
            let expected: &[u32] = match profile.document.profile_id.as_str() {
                "configured-regtest-nu7" => &[479, 480, 481, 592, 593, 599, 600, 601, 749, 750, 751, 780],
                "configured-regtest-nu7-funding" => &[479, 480, 481, 485, 486, 487, 497, 498, 499, 505, 506, 507],
                profile => bail!("unregistered configured NU7 qualification profile {profile}"),
            };
            ensure!(expected.iter().all(|height| self.manifest.selected_snapshots.binary_search(height).is_ok()),
                "NU7 qualification omits required state boundaries");
            let nu7 = profile.document.consensus.nu7.as_ref().context("NU7 profile lost its parameters")?;
            match profile.document.profile_id.as_str() {
                "configured-regtest-nu7" => ensure!(activations.nu7 == Some(480)
                    && nu7.initial_nsm_value_balance == 20_001 && nu7.nsm_reissuance_height == 600
                    && self.manifest.last_height == 780, "configured NU7 primary profile landmarks differ"),
                "configured-regtest-nu7-funding" => ensure!(activations.nu7 == Some(480)
                    && nu7.initial_nsm_value_balance == 20_001 && nu7.nsm_reissuance_height == 486
                    && self.manifest.last_height == 507, "configured NU7 funding profile landmarks differ"),
                _ => {}
            }
            let expected_controls: &[(&str, u32, &str, &str, Option<u32>)] = match profile.document.profile_id.as_str() {
                "configured-regtest-nu7" => &[
                    ("nu7-activation-claim", 479, "subsidy", "commit", None),
                    ("nu7-gross-miner-fees", 481, "miner_fees", "commit", None),
                    ("nu7-double-deducted-fees", 481, "miner_fees", "commit", None),
                    ("nu7-v5-old-branch-authorization", 481, "transparent_ecdsa", "commit", Some(1)),
                    ("nu7-v4-post-activation", 481, "transaction_version", "commit", None),
                    ("nu7-v6-wrong-wire-branch", 482, "nu7_branch_id", "commit", None),
                    ("nu7-mixed-shielded-budget", 482, "shielded_action_limit", "commit", None),
                ],
                "configured-regtest-nu7-funding" => &[
                    ("nu7-activation-claim", 479, "subsidy", "commit", None),
                    ("nu7-funding-stale-recipient", 497, "funding_stream", "commit", None),
                    ("nu7-funding-noncanonical-push", 497, "funding_stream", "commit", None),
                    ("nu7-funding-wrong-amount", 497, "funding_stream", "commit", None),
                    ("nu7-funding-post-end-payment", 505, "subsidy", "commit", None),
                ],
                profile => bail!("unregistered configured NU7 control profile {profile}"),
            };
            let actual_nu7_controls = self.controls.values().flatten()
                .filter(|control| control.name.starts_with("nu7-")).collect::<Vec<_>>();
            ensure!(actual_nu7_controls.len() == expected_controls.len(),
                "NU7 qualification has an unexpected control inventory");
            for (name, parent_height, target, source_stage, targeted_native_kind) in expected_controls {
                let matches = actual_nu7_controls.iter().filter(|control| {
                    control.name == *name && control.parent_height == *parent_height && control.target == *target
                        && control.source_stage == *source_stage && control.source_code == "zebra_rejected"
                        && control.source_detail.is_some() && control.targeted_native_kind == *targeted_native_kind
                        && control.witness_height == parent_height.checked_add(1)
                }).count();
                ensure!(matches == 1, "NU7 control {name} has the wrong genuine source binding");
            }
        }
        if profile.document.network.kind == validation_core::historical::NetworkKind::ConfiguredRegtest
            && !nu7_supported
            && activations.nu6.is_some_and(|height| height <= self.manifest.last_height)
        {
            let nu6 = activations.nu6.context("configured NU6 qualification has no NU6 activation")?;
            for height in nu6.saturating_sub(1)..=self.manifest.last_height {
                ensure!(self.manifest.selected_snapshots.binary_search(&height).is_ok(),
                    "configured NU6 qualification omits complete state at height{height}");
            }
        }
        if profile.document.consensus.pow.equihash_n==48 {
            let seeds=self.manifest.coverage.get("fuzzSeeds").and_then(Value::as_array).context("fast era qualification omits fuzz seeds")?;
            let mut eras=BTreeSet::new();
            for seed in seeds {
                let height=seed.get("height").and_then(Value::as_u64).context("fuzz seed height missing")?;
                let height=u32::try_from(height)?;
                let era=seed.get("era").and_then(Value::as_str).context("fuzz seed era missing")?;
                ensure!(height>0 && height<=self.manifest.last_height && era==activations.era_at(height)
                    && eras.insert(era), "fuzz seed does not identify a unique actual era");
            }
            ensure!(eras==["sprout","overwinter","sapling","blossom","heartwood","canopy"].into_iter().collect(),
                "fast qualification must fuzz every historical era");
        }
        Ok(())
    }
}

pub(crate) fn retain_raw(root: &Path, relative: &str, raw: &[u8]) -> Result<()> {
    ensure!(Path::new(relative).components().all(|part| matches!(part, std::path::Component::Normal(_))),
        "retained raw path escapes case");
    let destination = root.join(relative);
    if destination.exists() {
        ensure!(fs::metadata(&destination)?.len() == raw.len() as u64
            && sha256_file(&destination)? == hex::encode(Sha256::digest(raw)), "retained historical input changed");
        return Ok(());
    }
    if let Some(parent) = destination.parent() { fs::create_dir_all(parent)?; }
    let mut file = fresh_file(&destination)?;
    file.write_all(raw)?;
    file.flush()?;
    Ok(())
}

pub(crate) fn read_bounded(path: &Path, maximum: usize) -> Result<Vec<u8>> {
    let mut raw = Vec::new();
    File::open(path)?.take(maximum as u64 + 1).read_to_end(&mut raw)?;
    ensure!(raw.len() <= maximum, "historical input exceeds operational byte limit: {}", path.display());
    Ok(raw)
}
