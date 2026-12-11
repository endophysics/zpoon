//! Direct observation of Zebra's pinned target calculator.
//!
//! The fixture input is chronological (oldest header first). Zebra's calculator
//! deliberately receives that history in its own reverse-height representation.
//! This endpoint is parameter observation only: a supplied history is not proof
//! of accepted ancestry.

use std::{
    collections::BTreeSet,
    ffi::OsString,
    path::PathBuf,
};

use chrono::{DateTime, Utc};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use validation_core::historical::LoadedProfile;
use zebra_chain::{
    block::Height,
    parameters::{
        testnet::{ConfiguredActivationHeights, Parameters},
        Network,
    },
    work::difficulty::CompactDifficulty,
};

use super::profile;

// This compiles the pinned implementation's target calculator directly. It is
// intentionally a path include rather than a local arithmetic transcription:
// `AdjustedDifficulty` is crate-private in zebra-state.
#[path = "../../../../vendor/zebra/zebra-state/src/service/check/difficulty.rs"]
mod pinned_zebra_difficulty;

const OBSERVATION_SCHEMA_VERSION: u32 = 1;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    schema_version: u32,
    vectors: Vec<Vector>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Vector {
    id: String,
    selector: Selector,
    candidate_height: u32,
    candidate_time: i64,
    /// Oldest retained header first. Times are deliberately not required to be
    /// monotonic: consensus median selection does not impose that condition.
    history: Vec<Header>,
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "camelCase", rename_all_fields = "camelCase", deny_unknown_fields)]
enum Selector {
    Public { network: PublicNetwork },
    /// A configuration-only Testnet. It has Testnet—not Regtest—semantics and
    /// exists only to make parameter boundaries observable.
    ConfiguredTestnet {
        nu7_activation: u32,
        pow_limit_bits: u32,
    },
    /// A checked-in historical profile. Configured profiles need their captured
    /// prefix index because Zebra requires checkpoint coverage to construct them.
    Profile {
        profile_path: PathBuf,
        #[serde(skip_serializing_if = "Option::is_none")]
        prefix_index: Option<PathBuf>,
    },
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
enum PublicNetwork {
    Mainnet,
    Testnet,
    Regtest,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Header {
    time: i64,
    bits: u32,
}

pub(super) fn run(arguments: &[OsString]) -> Result<(), String> {
    let [input] = arguments else {
        return Err("--observe-difficulty requires a JSON vector file".into());
    };
    let input_path = PathBuf::from(input);
    let bytes = std::fs::read(&input_path)
        .map_err(|error| format!("reading difficulty vector file {}: {error}", input_path.display()))?;
    let request: Request = serde_json::from_slice(&bytes)
        .map_err(|error| format!("parsing difficulty vector file {}: {error}", input_path.display()))?;
    if request.schema_version != OBSERVATION_SCHEMA_VERSION {
        return Err(format!(
            "difficulty vector schema must be {OBSERVATION_SCHEMA_VERSION}, got {}",
            request.schema_version
        ));
    }
    if request.vectors.is_empty() {
        return Err("difficulty vector file must contain at least one vector".into());
    }

    let mut ids = BTreeSet::new();
    let mut observations = Vec::with_capacity(request.vectors.len());
    for vector in request.vectors {
        if vector.id.is_empty() {
            return Err("difficulty vector id must not be empty".into());
        }
        if !ids.insert(vector.id.clone()) {
            return Err(format!("duplicate difficulty vector id {}", vector.id));
        }
        observations.push(observe(vector)?);
    }

    let reply = json!({
        "schemaVersion": OBSERVATION_SCHEMA_VERSION,
        "outcome": "ok",
        "implementation": "pinned-zebra-state::service::check::difficulty::AdjustedDifficulty",
        "requestSha256": hex::encode(Sha256::digest(bytes)),
        "observations": observations,
    });
    serde_json::to_writer(std::io::stdout().lock(), &reply)
        .map_err(|error| format!("writing difficulty observation: {error}"))?;
    println!();
    Ok(())
}

fn observe(vector: Vector) -> Result<Value, String> {
    if vector.candidate_height == 0 {
        return Err(format!("{}: candidateHeight must be at least one", vector.id));
    }
    if vector.history.is_empty() {
        return Err(format!("{}: history must contain the candidate parent", vector.id));
    }
    if vector.history.len() > pinned_zebra_difficulty::MAX_POW_ADJUSTMENT_BLOCK_SPAN {
        return Err(format!(
            "{}: history has {} headers, exceeding Zebra's {}-header difficulty context",
            vector.id,
            vector.history.len(),
            pinned_zebra_difficulty::MAX_POW_ADJUSTMENT_BLOCK_SPAN,
        ));
    }
    let candidate_time = timestamp(vector.candidate_time, &vector.id, "candidateTime")?;
    let (network, selector, profile_id) = selected_network(&vector.selector, &vector.id, vector.candidate_height)?;
    let context = vector
        .history
        .iter()
        .enumerate()
        .rev()
        .map(|(index, header)| {
            let compact = CompactDifficulty::from_bytes_in_display_order(&header.bits.to_be_bytes())
                .map_err(|_| format!("{}: history[{index}].bits is not a valid compact target", vector.id))?;
            let time = timestamp(header.time, &vector.id, &format!("history[{index}].time"))?;
            Ok((compact, time))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let adjustment = pinned_zebra_difficulty::AdjustedDifficulty::new_from_header_time(
        candidate_time,
        Height(vector.candidate_height - 1),
        &network,
        context,
    );
    let bits = u32::from_be_bytes(
        adjustment
            .expected_difficulty_threshold()
            .bytes_in_display_order(),
    );

    let mut observation = json!({
        "id": vector.id,
        "selector": &vector.selector,
        "selectorType": selector,
        "network": network.to_string(),
        "networkSemantics": network_semantics(&network),
        "candidateHeight": vector.candidate_height,
        "candidateTime": vector.candidate_time,
        "historyOrder": "chronological",
        "historyLength": vector.history.len(),
        "bits": bits,
        "bitsHex": format!("0x{bits:08x}"),
    });
    if let Some(profile_id) = profile_id {
        observation["profileId"] = json!(profile_id);
    }
    Ok(observation)
}

fn selected_network(selector: &Selector, id: &str, candidate_height: u32) -> Result<(Network, &'static str, Option<String>), String> {
    match selector {
        Selector::Public { network } => {
            let (network, name) = match network {
                PublicNetwork::Mainnet => (
                    profile::parameter_observation_network(profile::ParameterNetwork::Mainnet),
                    "public-mainnet",
                ),
                PublicNetwork::Testnet => (
                    profile::parameter_observation_network(profile::ParameterNetwork::Testnet),
                    "public-testnet",
                ),
                PublicNetwork::Regtest => (
                    profile::parameter_observation_network(profile::ParameterNetwork::Regtest),
                    "public-regtest",
                ),
            };
            Ok((network.map_err(|error| format!("{id}: {error}"))?, name, None))
        }
        Selector::ConfiguredTestnet {
            nu7_activation,
            pow_limit_bits,
        } => {
            let compact = CompactDifficulty::from_bytes_in_display_order(&pow_limit_bits.to_be_bytes())
                .map_err(|_| format!("{id}: selector.powLimitBits is not a valid compact target"))?;
            let pow_limit = compact
                .to_expanded()
                .ok_or_else(|| format!("{id}: selector.powLimitBits has no expanded target"))?;
            let network = Parameters::build()
                .with_slow_start_interval(Height::MIN)
                .with_activation_heights(ConfiguredActivationHeights {
                    blossom: Some(1),
                    nu7: Some(*nu7_activation),
                    ..Default::default()
                })
                .map_err(|error| format!("{id}: configured Testnet activation parameters: {error}"))?
                .with_funding_streams(Vec::new())
                .with_target_difficulty_limit(pow_limit)
                .map_err(|error| format!("{id}: configured Testnet PoW limit: {error}"))?
                .to_network()
                .map_err(|error| format!("{id}: building configured Testnet: {error}"))?;
            Ok((network, "configured-testnet", None))
        }
        Selector::Profile {
            profile_path,
            prefix_index,
        } => {
            let loaded = LoadedProfile::load(profile_path)
                .map_err(|error| format!("{id}: loading profile {}: {error:#}", profile_path.display()))?;
            if loaded.document.consensus.activations.unsupported_nu8_at(candidate_height) {
                return Err(format!("{id}: unsupported nu8 difficulty observation"));
            }
            let network = profile::observer_network(&loaded, prefix_index.as_deref())
                .map_err(|error| format!("{id}: {error}"))?;
            Ok((network, "historical-profile", Some(loaded.document.profile_id)))
        }
    }
}

fn timestamp(seconds: i64, id: &str, field: &str) -> Result<DateTime<Utc>, String> {
    DateTime::from_timestamp(seconds, 0)
        .ok_or_else(|| format!("{id}: {field} is outside Zebra's timestamp range"))
}

fn network_semantics(network: &Network) -> &'static str {
    if network.is_regtest() {
        "regtest"
    } else if network.is_a_test_network() {
        "testnet"
    } else {
        "mainnet"
    }
}
