//! The single immutable offline consensus profile and its checked deployment agreement.

use std::{
    fmt, fs,
    path::Path,
    sync::LazyLock,
};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use thiserror::Error;
use validation_core::offline::types::OfflineProfileBinding;
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::Height,
    parameters::{
        testnet::{ConfiguredActivationHeights, Parameters, ParametersBuilder},
        Magic, Network, NetworkUpgrade,
    },
    transparent::MIN_TRANSPARENT_COINBASE_MATURITY,
    work::{difficulty::CompactDifficulty, equihash::Solution},
};

include!("profile_generated.rs");

/// Errors while building or agreeing the configured-Testnet profile.
#[derive(Debug, Error)]
pub enum ProfileError {
    /// A fixed offline value cannot be represented by Zebra's parameter builder.
    #[error("invalid fixed offline target difficulty")]
    InvalidTarget,
    /// Zebra rejected the fixed offline configured-Testnet parameter set.
    #[error("invalid fixed offline configured-Testnet parameters: {0}")]
    Parameters(String),
    /// The fixed offline NSM amount cannot be represented as a non-negative amount.
    #[error("invalid fixed offline NSM amount")]
    NsmAmount,
    /// The selected profile document could not be read.
    #[error("reading selected configured profile: {0}")]
    ProfileRead(#[source] std::io::Error),
    /// The selected profile document has no supported agreement shape.
    #[error("invalid selected configured profile: {0}")]
    ProfileDocument(String),
    /// The selected profile and an actual runtime component disagree.
    #[error("configured profile agreement failed: {0}")]
    Agreement(String),
}


/// Selected profile identity retained with the effective configuration receipt.
#[derive(Clone, Debug, Serialize)]
pub struct ProfileDocumentReceipt {
    path: String,
    sha256: String,
    profile_id: String,
}

/// A configuration agreement made before any fixture is constructed.
#[derive(Clone, Debug, Serialize)]
pub struct ConfigurationAgreement {
    selected_profile: ProfileDocumentReceipt,
    native_configuration: RuntimeConfiguration,
    lean_configuration: RuntimeConfiguration,
    effective_agreement: bool,
}

/// One deliberate, executable negative control over the production profile
/// agreement implementation.
#[derive(Debug, Serialize)]
pub struct ConfigurationControl {
    name: &'static str,
    executed: bool,
    passed: bool,
    diagnostic: String,
}

#[derive(Clone, Deserialize)]
struct SelectedProfile {
    schema_version: u32,
    profile_id: String,
    profile_state: String,
    role: String,
    build: ProfileBuild,
    network_routing: ProfileRouting,
}

#[derive(Clone, Deserialize, Eq, PartialEq)]
struct ProfileBuild {
    execution_backends: Vec<ProfileBackend>,
}

#[derive(Clone, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
struct ProfileBackend {
    id: String,
    executable: Option<String>,
    role: String,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
struct ProfileRouting {
    routing_kind: String,
    deployment: Deployment,
    unsupported_outcome: String,
}

static SELECTED: LazyLock<SelectedProfile> = LazyLock::new(|| {
    serde_json::from_slice(include_bytes!("../../../profiles/configured-offline-nu7.json"))
        .expect("generated offline profile has the selected deployment and backends")
});

/// Native agreement evidence retained until the independent Lean configuration
/// export is bound to the same selected profile.
pub struct NativeProfileAgreement {
    receipt: ProfileDocumentReceipt,
    document: SelectedProfile,
    native_configuration: RuntimeConfiguration,
}

static NETWORK: LazyLock<Network> = LazyLock::new(|| {
    build_network().expect("the compile-time offline configured-Testnet profile is valid")
});

/// Returns the immutable configured-Testnet network used for all offline parsing,
/// mining, and validation.
///
/// This deliberately does not use `Parameters::new_regtest`: that constructor
/// unconditionally disables proof-of-work validation upstream.
pub fn network() -> &'static Network {
    &NETWORK
}

/// Returns the profile binding used by offline DTOs. The digest commits to every
/// fixed profile parameter rather than trusting a caller-provided profile name.
pub fn profile_binding() -> OfflineProfileBinding {
    // The generated digest binds all deployment values and the exchange shape.
    OfflineProfileBinding {
        profile_id: PROFILE_ID.to_owned(),
        profile_digest: PROFILE_DIGEST,
    }
}

/// Returns the validated PoW limit in Zebra's compact representation.
pub fn target_difficulty() -> Result<CompactDifficulty, ProfileError> {
    CompactDifficulty::from_bytes_in_display_order(&TARGET_COMPACT.to_be_bytes())
        .map_err(|_| ProfileError::InvalidTarget)
}

/// Verifies the selected profile, actual worker selection, and constructed
/// Zebra network before any candidate fixture may be generated.
pub fn verify_selected_profile(
    profile_path: &Path,
    worker: &Path,
    context_probe: &Path,
) -> Result<NativeProfileAgreement, ProfileError> {
    let bytes = fs::read(profile_path).map_err(ProfileError::ProfileRead)?;
    let document = serde_json::from_slice::<SelectedProfile>(&bytes)
        .map_err(|error| ProfileError::ProfileDocument(error.to_string()))?;
    let native_configuration = observe_network(network())?;
    verify_document(&document, &native_configuration)?;
    verify_worker_selection(worker, context_probe)?;
    Ok(NativeProfileAgreement {
        receipt: ProfileDocumentReceipt {
            path: profile_path.display().to_string(),
            sha256: hex::encode(Sha256::digest(&bytes)),
            profile_id: document.profile_id.clone(),
        },
        document,
        native_configuration,
    })
}

impl NativeProfileAgreement {
    /// Binds an independently executed Lean configuration export to the
    /// already-observed Zebra network configuration.
    pub fn bind_lean(
        self,
        lean_configuration: RuntimeConfiguration,
    ) -> Result<ConfigurationAgreement, ProfileError> {
        if self.native_configuration != lean_configuration {
            return Err(ProfileError::Agreement(format!(
                "Lean runtime configuration differs from the constructed Zebra network: native={:?}, lean={:?}",
                self.native_configuration, lean_configuration
            )));
        }
        Ok(ConfigurationAgreement {
            selected_profile: self.receipt,
            native_configuration: self.native_configuration,
            lean_configuration,
            effective_agreement: true,
        })
    }

    /// Runs fixed negative controls through the same document agreement
    /// function used for the selected profile, without constructing fixtures.
    pub fn controls(&self) -> Vec<ConfigurationControl> {
        let mut altered_activation = self.document.clone();
        altered_activation.network_routing.deployment.nu7_activation_height += 1;
        let activation = control(
            "altered_configured_nu7_activation",
            verify_document(&altered_activation, &self.native_configuration),
        );

        let mut misnamed_worker = self.document.clone();
        if let Some(worker) = misnamed_worker.build.execution_backends.first_mut() {
            worker.executable = Some("unrecognized_worker".to_owned());
        }
        let worker = control(
            "misnamed_configured_worker",
            verify_document(&misnamed_worker, &self.native_configuration),
        );

        vec![activation, worker]
    }
}

fn control(name: &'static str, result: Result<(), ProfileError>) -> ConfigurationControl {
    match result {
        Ok(()) => ConfigurationControl {
            name,
            executed: true,
            passed: false,
            diagnostic: "altered configuration unexpectedly agreed".to_owned(),
        },
        Err(error) => ConfigurationControl {
            name,
            executed: true,
            passed: true,
            diagnostic: error.to_string(),
        },
    }
}

fn verify_document(
    document: &SelectedProfile,
    actual: &RuntimeConfiguration,
) -> Result<(), ProfileError> {
    if document.schema_version != SELECTED.schema_version
        || document.profile_id != SELECTED.profile_id
        || document.profile_state != SELECTED.profile_state
        || document.role != SELECTED.role
    {
        return Err(ProfileError::Agreement(
            "profile identity or immutable selected role differs".to_owned(),
        ));
    }
    let routing = &document.network_routing;
    if routing != &SELECTED.network_routing || routing.deployment != actual.deployment {
        return Err(ProfileError::Agreement(format!(
            "profile network routing differs from instantiated Zebra configuration: selected={routing:?}, native={:?}",
            actual.deployment
        )));
    }
    if actual.effective_upgrade_before_nu7 != upgrade_code(PREDECESSOR_UPGRADE)
        || actual.effective_upgrade_at_nu7 != upgrade_code(ACTIVATION_UPGRADE)
    {
        return Err(ProfileError::Agreement(format!(
            "constructed Zebra selectors disagree with the configured NU7 boundary: before={}, at={}",
            actual.effective_upgrade_before_nu7, actual.effective_upgrade_at_nu7,
        )));
    }
    if document.build != SELECTED.build {
        return Err(ProfileError::Agreement(
            "profile does not select the configured offline worker, context probe, and full-Commit backend in order"
                .to_owned(),
        ));
    }
    Ok(())
}

fn verify_worker_selection(worker: &Path, context_probe: &Path) -> Result<(), ProfileError> {
    verify_worker_name(worker, OFFLINE_WORKER_NAME)?;
    verify_worker_name(context_probe, OFFLINE_CONTEXT_PROBE_NAME)
}

fn verify_worker_name(path: &Path, expected: &str) -> Result<(), ProfileError> {
    if path.file_name().and_then(|name| name.to_str()) != Some(expected) {
        return Err(ProfileError::Agreement(format!(
            "selected executable {} is not the profile-selected {expected}",
            path.display()
        )));
    }
    Ok(())
}

fn observe_network(network: &Network) -> Result<RuntimeConfiguration, ProfileError> {
    let invalid = |detail: &str| ProfileError::Agreement(detail.to_owned());
    let Network::Testnet(parameters) = network else {
        return Err(invalid("offline profile did not instantiate a configured Testnet"));
    };
    if network.is_regtest()
        || network.is_default_testnet()
        || !parameters.funding_streams().is_empty()
        || !parameters.lockbox_disbursements().is_empty()
        || parameters.temporary_orchard_disabling_soft_fork_height().is_some()
        || parameters.checkpoints().max_height() != Height::MIN
    {
        return Err(invalid("constructed Zebra network violates a fixed configured deployment control"));
    }
    let nu7 = ACTIVATION_UPGRADE.activation_height(network)
        .ok_or_else(|| invalid("constructed network has no NU7 activation"))?;
    let before_nu7 = Height(nu7.0.checked_sub(1)
        .ok_or_else(|| invalid("constructed network activates NU7 at genesis"))?);
    let predecessor = PREDECESSOR_UPGRADE.activation_height(network)
        .ok_or_else(|| invalid("constructed network has no NU7 predecessor activation"))?;
    if EARLIER_UPGRADES.iter().any(|upgrade| upgrade.activation_height(network) != Some(predecessor))
        || NetworkUpgrade::current(network, Height::MAX) != ACTIVATION_UPGRADE
    {
        return Err(invalid("constructed Zebra network does not use the fixed collapsed upgrade schedule"));
    }
    let equihash_solution_bytes = Solution::serialized_size(network).checked_sub(3)
        .and_then(|size| u32::try_from(size).ok())
        .ok_or_else(|| invalid("constructed network has an invalid Equihash solution size"))?;
    let nsm_reissuance = network.nsm_reissuance_height()
        .ok_or_else(|| invalid("constructed network has no NSM reissuance height"))?;
    Ok(RuntimeConfiguration {
        deployment: Deployment {
            profile_id: PROFILE_ID.to_owned(),
            network_name: parameters.network_name().to_owned(),
            network_magic: network.magic().0,
            proof_of_work_enabled: !network.disable_pow(),
            allow_unshielded_coinbase_spends: parameters.should_allow_unshielded_coinbase_spends(),
            equihash_n: ZEBRA_EQUIHASH_N,
            equihash_k: ZEBRA_EQUIHASH_K,
            equihash_solution_bytes,
            pow_limit_bits: u32::from_be_bytes(
                parameters.target_difficulty_limit().to_compact().bytes_in_display_order(),
            ),
            predecessor_activation_height: predecessor.0,
            nu7_activation_height: nu7.0,
            maximum_height: Height::MAX.0,
            slow_start_interval: parameters.slow_start_interval().0,
            pre_blossom_halving_interval: u32::try_from(parameters.pre_blossom_halving_interval())
                .map_err(|_| invalid("observed pre-Blossom halving interval is out of range"))?,
            post_blossom_halving_interval: u32::try_from(parameters.post_blossom_halving_interval())
                .map_err(|_| invalid("observed post-Blossom halving interval is out of range"))?,
            coinbase_maturity: MIN_TRANSPARENT_COINBASE_MATURITY,
            initial_nsm_zat: u64::from(network.initial_nsm_value_balance()),
            nsm_reissuance_deployment_height: nsm_reissuance.0,
        },
        effective_upgrade_before_nu7: upgrade_code(NetworkUpgrade::current(network, before_nu7)),
        effective_upgrade_at_nu7: upgrade_code(NetworkUpgrade::current(network, nu7)),
    })
}

fn build_network() -> Result<Network, ProfileError> {
    network_builder()?.to_network().map_err(parameter_error)
}

fn network_builder() -> Result<ParametersBuilder, ProfileError> {
    let nsm = Amount::<NonNegative>::try_from(INITIAL_NSM_VALUE_BALANCE)
        .map_err(|_| ProfileError::NsmAmount)?;
    let target = target_difficulty()?
        .to_expanded()
        .ok_or(ProfileError::InvalidTarget)?;

    let builder = Parameters::build()
        .with_network_name(NETWORK_NAME)
        .map_err(parameter_error)?
        .with_network_magic(Magic(NETWORK_MAGIC))
        .map_err(parameter_error)?
        .with_activation_heights(configured_heights())
        .map_err(parameter_error)?
        .with_slow_start_interval(Height(SLOW_START_INTERVAL))
        .clear_funding_streams()
        .with_target_difficulty_limit(target)
        .map_err(parameter_error)?
        .with_disable_pow(!PROOF_OF_WORK_ENABLED)
        .with_unshielded_coinbase_spends(ALLOW_UNSHIELDED_COINBASE_SPENDS)
        .with_initial_nsm_value_balance(nsm)
        .with_nsm_reissuance_height(NSM_REISSUANCE_HEIGHT)
        .with_halving_interval(PRE_BLOSSOM_HALVING_INTERVAL.into())
        .map_err(parameter_error)?
        .with_lockbox_disbursements(Vec::new())
        .clear_checkpoints()
        .map_err(parameter_error)?
        .disable_temporary_orchard_disabling_soft_fork();

    Ok(builder)
}

fn parameter_error(error: impl fmt::Display) -> ProfileError {
    ProfileError::Parameters(error.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn actual_native_deployment_drift_is_rejected() {
        let changed = network_builder().unwrap().with_disable_pow(true).to_network().unwrap();
        let observed = observe_network(&changed).unwrap();
        assert!(!observed.deployment.proof_of_work_enabled);
        assert!(matches!(verify_document(&SELECTED, &observed), Err(ProfileError::Agreement(_))));
    }

    #[test]
    fn offline_exchange_rejects_invalid_records_before_agreement() {
        let selected = observe_network(network()).unwrap();
        let mut record = serde_json::json!({
            "schema_version": CONFIGURATION_REQUEST.schema_version,
            "command": CONFIGURATION_REQUEST.command,
            "outcome": "ok",
            "configuration": selected,
        });
        let valid = serde_json::to_string(&record).unwrap();
        assert!(serde_json::from_str::<ConfigurationResponse>(&valid).unwrap().matches_request());
        let duplicate = valid.replace("\"outcome\":\"ok\"", "\"outcome\":\"ok\",\"outcome\":\"ok\"");
        assert!(serde_json::from_str::<ConfigurationResponse>(&duplicate).is_err());
        let fields = record["configuration"]["deployment"].as_object_mut().unwrap();
        let old = fields.remove("network_magic").unwrap();
        assert!(serde_json::from_value::<ConfigurationResponse>(record.clone()).is_err());
        record["configuration"]["deployment"]["network_magic"] = serde_json::json!([90, 80, 52, 256]);
        assert!(serde_json::from_value::<ConfigurationResponse>(record.clone()).is_err());
        record["configuration"]["deployment"]["network_magic"] = old;
        record["configuration"]["deployment"]["maximum_height"] = serde_json::json!(true);
        assert!(serde_json::from_value::<ConfigurationResponse>(record.clone()).is_err());
        record["configuration"]["deployment"]["maximum_height"] = serde_json::json!(Height::MAX.0);
        record["configuration"]["unexpected"] = serde_json::json!(0);
        assert!(serde_json::from_value::<ConfigurationResponse>(record).is_err());
    }
}
