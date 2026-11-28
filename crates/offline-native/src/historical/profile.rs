use std::{fmt, path::Path, str::FromStr};

use validation_core::historical::{
    AddressNetwork, FundingRecipient, HistoricalProfile, LoadedProfile, NetworkKind,
};
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::{Hash, Height},
    parameters::{
        subsidy::{
            block_subsidy_fraction_numerator, funding_stream_address_period,
            FundingStreamReceiver, ParameterSubsidy,
        },
        testnet::{
            ConfiguredActivationHeights, ConfiguredCheckpoints, ConfiguredFundingStreamRecipient,
            ConfiguredFundingStreams, ConfiguredLockboxDisbursement, Parameters,
        },
        Magic, Network, NetworkUpgrade,
    },
    sapling,
    sprout,
    transparent,
    work::difficulty::CompactDifficulty,
};

const CONFIGURED_POW_COMPACT: u32 = 0x200f_0f0f;
const CONFIGURED_POW_LIMIT: &str =
    "0f0f0f0000000000000000000000000000000000000000000000000000000000";
const MAINNET_POW_LIMIT: &str =
    "0007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
const POW_AVERAGING_WINDOW: u32 = 17;
const POW_MAX_ADJUST_UP: u32 = 16;
const POW_MAX_ADJUST_DOWN: u32 = 32;
const PRE_BLOSSOM_SPACING: u32 = 150;
const POST_BLOSSOM_SPACING: u32 = 75;
const TESTNET_MIN_DIFFICULTY_AFTER: u32 = 299_187;
const TESTNET_MTP_FUTURE_FIRST: u32 = 653_606;
const MAINNET_MAGIC: &str = "24e92764";

const MAINNET_INITIAL_NSM_VALUE_BALANCE: i64 = 36_858_445_520;
const MAINNET_NSM_REISSUANCE_HEIGHT: u32 = 8_939_664;
const TESTNET_INITIAL_NSM_VALUE_BALANCE: u64 = 55_768_414_957;
const TESTNET_NSM_REISSUANCE_HEIGHT: u32 = 7_305_222;

/// Selects an actual Zebra parameter set for parameter-only observation.
///
/// This makes no claim about public-chain ancestry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ParameterNetwork {
    Mainnet,
    Testnet,
    Regtest,
}

pub(super) fn parameter_observation_network(
    target: ParameterNetwork,
) -> Result<Network, UnsupportedProfile> {
    let network = match target {
        ParameterNetwork::Mainnet => Network::Mainnet,
        ParameterNetwork::Testnet => Network::new_default_testnet(),
        ParameterNetwork::Regtest => Network::new_regtest(Default::default()),
    };
    validate_public_nu7_parameters(target, &network)?;
    Ok(network)
}

/// Returns whether the historical adapter implements an upgrade under this profile.
///
/// A scheduled NU7 without parameters is an intentional legacy cutoff. Parameters without a
/// schedule are rejected while loading the profile.
pub(super) fn supports_upgrade(profile: &HistoricalProfile, upgrade: NetworkUpgrade) -> bool {
    match upgrade {
        NetworkUpgrade::Genesis | NetworkUpgrade::BeforeOverwinter => true,
        NetworkUpgrade::Overwinter => profile.consensus.activations.overwinter.is_some(),
        NetworkUpgrade::Sapling => profile.consensus.activations.sapling.is_some(),
        NetworkUpgrade::Blossom => profile.consensus.activations.blossom.is_some(),
        NetworkUpgrade::Heartwood => profile.consensus.activations.heartwood.is_some(),
        NetworkUpgrade::Canopy => profile.consensus.activations.canopy.is_some(),
        NetworkUpgrade::Nu5 => profile.consensus.activations.nu5.is_some(),
        NetworkUpgrade::Nu6 => profile.consensus.activations.nu6.is_some(),
        NetworkUpgrade::Nu6_1 => profile.consensus.activations.nu6_1.is_some(),
        NetworkUpgrade::Nu6_2 => profile.consensus.activations.nu6_2.is_some(),
        NetworkUpgrade::Nu6_3 => profile.consensus.activations.nu6_3.is_some(),
        NetworkUpgrade::Nu7 => {
            profile.consensus.activations.nu7.is_some() && profile.consensus.nu7.is_some()
        }
    }
}

#[derive(Debug)]
pub struct UnsupportedProfile(pub String);

impl fmt::Display for UnsupportedProfile {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for UnsupportedProfile {}


pub fn build_network(
    loaded: &LoadedProfile,
    checkpoints: &[(Height, Hash)],
) -> Result<Network, UnsupportedProfile> {
    let profile = &loaded.document;
    let network = match profile.network.kind {
        NetworkKind::Mainnet => {
            validate_mainnet(profile)?;
            Network::Mainnet
        }
        NetworkKind::ConfiguredRegtest => build_configured_testnet(profile, checkpoints)?,
    };
    validate_checkpoints(profile, checkpoints, &network)?;
    Ok(network)
}

/// Build the same configured parameters as the independent reference, using
/// the real checkpoint identities already captured by the runner. This
/// constructor never opens the raw blocks, a Zebra database or a verifier.
pub(super) fn primitive_network(loaded: &LoadedProfile, prefix_index: Option<&Path>) -> Result<Network, UnsupportedProfile> {
    let profile = &loaded.document;
    match profile.network.kind {
        NetworkKind::Mainnet => {
            validate_mainnet(profile)?;
            Ok(Network::Mainnet)
        }
        NetworkKind::ConfiguredRegtest => {
            let index = prefix_index.ok_or_else(|| UnsupportedProfile("configured primitives require --prefix-index".into()))?;
            let parent = profile.consensus.activations.canopy.and_then(|h| h.checked_sub(1))
                .ok_or_else(|| UnsupportedProfile("configured primitives require the Canopy parent".into()))?;
            let prefix = super::engine::load_prefix(index, parent).map_err(UnsupportedProfile)?;
            let checkpoints = super::engine::prefix_checkpoints(&prefix).map_err(UnsupportedProfile)?;
            build_configured_testnet(profile, &checkpoints)
        }
    }
}

/// Builds a configuration-only network for policy observation. Configured
/// networks require the already-verified pre-Canopy prefix index solely to
/// satisfy Zebra's mandatory checkpoint coverage; no candidate raw block,
/// database, or verifier is opened.
pub(super) fn observer_network(
    loaded: &LoadedProfile,
    prefix_index: Option<&Path>,
) -> Result<Network, UnsupportedProfile> {
    let profile = &loaded.document;
    match profile.network.kind {
        NetworkKind::Mainnet => {
            validate_mainnet(profile)?;
            Ok(Network::Mainnet)
        }
        NetworkKind::ConfiguredRegtest => {
            let index = prefix_index.ok_or_else(|| {
                UnsupportedProfile("configured policy observation requires --prefix-index".into())
            })?;
            let parent = profile
                .consensus
                .activations
                .canopy
                .and_then(|height| height.checked_sub(1))
                .ok_or_else(|| {
                    UnsupportedProfile("configured policy observation requires the Canopy parent".into())
                })?;
            let prefix = super::engine::load_prefix(index, parent).map_err(UnsupportedProfile)?;
            let checkpoints = super::engine::prefix_checkpoints(&prefix).map_err(UnsupportedProfile)?;
            build_configured_testnet(profile, &checkpoints)
        }
    }
}

fn validate_mainnet(profile: &HistoricalProfile) -> Result<(), UnsupportedProfile> {
    let lockbox_total = validate_lockbox_disbursements(
        profile,
        zebra_chain::parameters::NetworkKind::Mainnet,
        None,
    )?;
    require(
        profile.network.address_network == AddressNetwork::Mainnet,
        "Mainnet profile must retain Mainnet address encoding",
    )?;
    require(
        profile.network.name == Network::Mainnet.to_string(),
        "Mainnet profile name differs from Zebra Mainnet",
    )?;
    require(
        profile.network.magic == MAINNET_MAGIC,
        "Mainnet profile magic differs from Zebra Mainnet",
    )?;
    require(profile.network.zebra_compatible, "profile excludes Zebra compatibility")?;
    validate_fixed_consensus(profile, MAINNET_POW_LIMIT, None, Some(2))?;
    validate_genesis_state(profile)?;
    validate_activations(profile, &Network::Mainnet)?;
    validate_nu7_parameters(profile, &Network::Mainnet)?;
    validate_orchard_restriction(profile, &Network::Mainnet)?;
    validate_rewards(profile, &Network::Mainnet, lockbox_total)?;
    Ok(())
}

fn build_configured_testnet(
    profile: &HistoricalProfile,
    checkpoints: &[(Height, Hash)],
) -> Result<Network, UnsupportedProfile> {
    require(
        profile.network.address_network == AddressNetwork::Testnet,
        "configured profile must use Testnet transparent address encoding",
    )?;
    require(profile.network.zebra_compatible, "profile excludes Zebra compatibility")?;
    validate_fixed_consensus(
        profile,
        CONFIGURED_POW_LIMIT,
        Some(TESTNET_MIN_DIFFICULTY_AFTER),
        Some(TESTNET_MTP_FUTURE_FIRST),
    )?;

    let canopy = profile
        .consensus
        .activations
        .canopy
        .ok_or_else(|| UnsupportedProfile("configured profile omits Canopy activation".into()))?;
    require(
        canopy >= POW_AVERAGING_WINDOW + 11,
        "configured Zebra overlap needs a complete17+11 header difficulty window; original SDK and Zebra warmup rules differ",
    )?;
    let magic = parse_magic(&profile.network.magic)?;
    let compact = CompactDifficulty::from_bytes_in_display_order(&CONFIGURED_POW_COMPACT.to_be_bytes())
        .map_err(|_| UnsupportedProfile("configured 200,9 target compact encoding is invalid".into()))?;
    let target = compact
        .to_expanded()
        .ok_or_else(|| UnsupportedProfile("configured 200,9 target has no expanded form".into()))?;
    let funding_streams = configured_funding_streams(profile)?;
    let nu7_parameters = configured_nu7_parameters(profile)?;
    let mut lockbox_disbursements =
        Vec::with_capacity(profile.consensus.subsidy.lockbox_disbursements.len());
    let lockbox_total = validate_lockbox_disbursements(
        profile,
        zebra_chain::parameters::NetworkKind::Testnet,
        Some(&mut lockbox_disbursements),
    )?;
    let orchard_restriction_start = configured_orchard_restriction_start(profile)?;



    let builder = Parameters::build()
        .with_network_name(&profile.network.name)
        .map_err(parameter_error)?
        .with_network_magic(Magic(magic))
        .map_err(parameter_error)?
        .with_genesis_hash(&profile.consensus.genesis.block_hash)
        .map_err(parameter_error)?
        .with_activation_heights(ConfiguredActivationHeights {
            before_overwinter: Some(1),
            overwinter: profile.consensus.activations.overwinter,
            sapling: profile.consensus.activations.sapling,
            blossom: profile.consensus.activations.blossom,
            heartwood: profile.consensus.activations.heartwood,
            canopy: profile.consensus.activations.canopy,
            nu5: profile.consensus.activations.nu5,
            nu6: profile.consensus.activations.nu6,
            nu6_1: profile.consensus.activations.nu6_1,
            nu6_2: profile.consensus.activations.nu6_2,
            nu6_3: profile.consensus.activations.nu6_3,
            nu7: profile.consensus.activations.nu7,
        })
        .map_err(parameter_error)?
        .with_slow_start_interval(Height(profile.consensus.subsidy.slow_start_interval))
        .with_halving_interval(profile.consensus.subsidy.pre_blossom_halving_interval.into())
        .map_err(parameter_error)?
        .with_funding_streams(funding_streams)
        .with_target_difficulty_limit(target)
        .map_err(parameter_error)?
        .with_disable_pow(false)
        .with_unshielded_coinbase_spends(!profile.consensus.subsidy.coinbase_must_be_shielded)
        .with_lockbox_disbursements(lockbox_disbursements)
        .with_checkpoints(ConfiguredCheckpoints::HeightsAndHashes(checkpoints.to_vec()))
        .map_err(parameter_error)?;
    let builder = if let Some((initial_nsm_value_balance, nsm_reissuance_height)) = nu7_parameters {
        builder
            .with_initial_nsm_value_balance(initial_nsm_value_balance)
            .with_nsm_reissuance_height(nsm_reissuance_height)
    } else {
        builder
    };
    let builder = match orchard_restriction_start {
        Some(height) => builder.with_temporary_orchard_disabling_soft_fork_height(height),
        None => builder.disable_temporary_orchard_disabling_soft_fork(),
    };
    let network = builder.to_network().map_err(parameter_error)?;

    require(!network.disable_pow(), "configured network unexpectedly disables proof of work")?;
    validate_activations(profile, &network)?;
    validate_nu7_parameters(profile, &network)?;
    validate_orchard_restriction(profile, &network)?;
    validate_rewards(profile, &network, lockbox_total)?;
    Ok(network)
}

fn configured_nu7_parameters(
    profile: &HistoricalProfile,
) -> Result<Option<(Amount<NonNegative>, Height)>, UnsupportedProfile> {
    validated_nu7_parameters(profile)
        .map(|parameters| parameters.map(|(_, reissuance_height, initial_value_balance)| {
            (initial_value_balance, reissuance_height)
        }))
}

fn validated_nu7_parameters(
    profile: &HistoricalProfile,
) -> Result<Option<(Height, Height, Amount<NonNegative>)>, UnsupportedProfile> {
    let Some(parameters) = profile.consensus.nu7.as_ref() else {
        return Ok(None);
    };
    let activation = profile
        .consensus
        .activations
        .nu7
        .ok_or_else(|| UnsupportedProfile("NU7 NSM parameters require a scheduled activation".into()))?;
    require(
        activation > 1 && activation % 3 == 0,
        "NU7 activation height is outside the supported domain",
    )?;
    require(
        profile
            .consensus
            .activations
            .blossom
            .is_some_and(|blossom| blossom < activation),
        "NU7 activation must follow Blossom",
    )?;
    let initial_value_balance = Amount::<NonNegative>::try_from(parameters.initial_nsm_value_balance)
        .map_err(|error| UnsupportedProfile(format!("NU7 initial NSM value balance is invalid: {error}")))?;
    let reissuance_height = Height(parameters.nsm_reissuance_height);
    require(
        reissuance_height >= Height(activation) && reissuance_height.0 < 500_000_000,
        "NU7 NSM reissuance height is outside the supported domain",
    )?;
    let post_nu7_halving_interval = u64::from(profile.consensus.subsidy.post_blossom_halving_interval)
        .checked_mul(3)
        .ok_or_else(|| UnsupportedProfile("NU7 post-Blossom halving interval overflows".into()))?;
    require(
        post_nu7_halving_interval > 0,
        "zero NU7 post-Blossom halving interval",
    )?;
    let fraction_numerator = 6_931_680_000u64 / post_nu7_halving_interval;
    require(
        (1..=10_000_000_000).contains(&fraction_numerator),
        "NU7 NSM fraction numerator is outside the positive bounded domain",
    )?;
    Ok(Some((
        Height(activation),
        reissuance_height,
        initial_value_balance,
    )))
}

fn validate_nu7_parameters(
    profile: &HistoricalProfile,
    network: &Network,
) -> Result<(), UnsupportedProfile> {
    let Some((activation, reissuance_height, initial_value_balance)) =
        validated_nu7_parameters(profile)?
    else {
        return Ok(());
    };
    require(
        NetworkUpgrade::Nu7.activation_height(network) == Some(activation),
        "NU7 activation differs from the effective Zebra network",
    )?;
    require(
        network.initial_nsm_value_balance() == initial_value_balance,
        "NU7 initial NSM value balance differs from the effective Zebra network",
    )?;
    require(
        network.nsm_reissuance_height() == Some(reissuance_height),
        "NU7 NSM reissuance height differs from the effective Zebra network",
    )?;
    let post_nu7_halving_interval = u64::try_from(network.post_blossom_halving_interval())
        .ok()
        .and_then(|interval| interval.checked_mul(3))
        .ok_or_else(|| UnsupportedProfile("effective NU7 post-Blossom halving interval is invalid".into()))?;
    let expected_numerator = 6_931_680_000u64 / post_nu7_halving_interval;
    require(
        (1..=10_000_000_000).contains(&expected_numerator)
            && block_subsidy_fraction_numerator(activation, network) == expected_numerator,
        "NU7 NSM fraction numerator differs from the effective Zebra network",
    )?;
    if profile.network.kind == NetworkKind::Mainnet {
        require(
            u64::from(initial_value_balance) == MAINNET_INITIAL_NSM_VALUE_BALANCE as u64
                && reissuance_height.0 == MAINNET_NSM_REISSUANCE_HEIGHT,
            "Mainnet NU7 parameters differ from the independent public constants",
        )?;
    }
    Ok(())
}

fn validate_public_nu7_parameters(
    target: ParameterNetwork,
    network: &Network,
) -> Result<(), UnsupportedProfile> {
    let (activation, initial_value_balance, reissuance_height, regtest) = match target {
        ParameterNetwork::Mainnet => (
            3_543_405,
            MAINNET_INITIAL_NSM_VALUE_BALANCE as u64,
            Some(MAINNET_NSM_REISSUANCE_HEIGHT),
            false,
        ),
        ParameterNetwork::Testnet => (
            4_465_026,
            TESTNET_INITIAL_NSM_VALUE_BALANCE,
            Some(TESTNET_NSM_REISSUANCE_HEIGHT),
            false,
        ),
        ParameterNetwork::Regtest => (0, 0, None, true),
    };
    require(
        network.is_regtest() == regtest,
        "parameter observation selected the wrong Zebra network semantics",
    )?;
    require(
        NetworkUpgrade::Nu7.activation_height(network).map(|height| height.0)
            == (!regtest).then_some(activation),
        "public NU7 activation differs from Zebra",
    )?;
    require(
        u64::from(network.initial_nsm_value_balance()) == initial_value_balance
            && network.nsm_reissuance_height().map(|height| height.0) == reissuance_height,
        "public NU7 NSM parameters differ from Zebra",
    )?;
    Ok(())
}

fn validate_fixed_consensus(
    profile: &HistoricalProfile,
    expected_limit: &str,
    expected_min_difficulty: Option<u32>,
    expected_mtp_future_first: Option<u32>,
) -> Result<(), UnsupportedProfile> {
    let consensus = &profile.consensus;
    let pow = &consensus.pow;
    require(
        (pow.equihash_n, pow.equihash_k) == (200, 9),
        "Zebra verifies only genuine Equihash 200,9; 48,5 is unsupported",
    )?;
    require(
        pow.pow_limit == expected_limit,
        "profile changes a fixed Zebra target difficulty limit",
    )?;
    require(
        pow.averaging_window == POW_AVERAGING_WINDOW
            && pow.max_adjust_up == POW_MAX_ADJUST_UP
            && pow.max_adjust_down == POW_MAX_ADJUST_DOWN
            && pow.pre_blossom_spacing == PRE_BLOSSOM_SPACING
            && pow.post_blossom_spacing == POST_BLOSSOM_SPACING
            && !pow.no_retargeting,
        "profile changes Zebra's fixed pre-NU5 difficulty algorithm",
    )?;
    require(
        pow.min_difficulty_after_parent_height == expected_min_difficulty,
        "profile changes Zebra's fixed minimum-difficulty start height",
    )?;
    require(
        consensus.exceptions.local_future_seconds == 7_200
            && consensus.exceptions.mtp_future_seconds == 5_400
            && consensus.exceptions.mtp_future_first_height == expected_mtp_future_first
            && consensus.exceptions.zip209_enabled,
        "profile changes a fixed historical timestamp or ZIP-209 setting",
    )?;
    require(
        consensus.subsidy.max_money == 2_100_000_000_000_000
            && consensus.subsidy.max_subsidy == 1_250_000_000
            && consensus.subsidy.coinbase_maturity == 100,
        "profile changes a fixed Zebra monetary constant",
    )?;
    require(
        consensus.subsidy.post_blossom_halving_interval
            == consensus.subsidy.pre_blossom_halving_interval.saturating_mul(2),
        "profile has a non-Zebra Blossom halving interval",
    )?;
    Ok(())
}

fn validate_genesis_state(profile: &HistoricalProfile) -> Result<(), UnsupportedProfile> {
    let genesis = &profile.consensus.genesis;
    let sprout = sprout::tree::NoteCommitmentTree::default();
    let sapling = sapling::tree::NoteCommitmentTree::default();
    require(
        genesis.empty_sprout_root == hex::encode(sprout.root().bytes_in_display_order())
            && genesis.empty_sprout_frontier == "000000",
        "profile empty Sprout state differs from Zebra",
    )?;
    require(
        genesis.empty_sapling_root == hex::encode(sapling.root().bytes_in_display_order())
            && genesis.empty_sapling_frontier == hex::encode(sapling.to_rpc_bytes()),
        "profile empty Sapling state differs from Zebra",
    )
}

fn validate_activations(
    profile: &HistoricalProfile,
    network: &Network,
) -> Result<(), UnsupportedProfile> {
    let expected = [
        ("Overwinter", profile.consensus.activations.overwinter, NetworkUpgrade::Overwinter),
        ("Sapling", profile.consensus.activations.sapling, NetworkUpgrade::Sapling),
        ("Blossom", profile.consensus.activations.blossom, NetworkUpgrade::Blossom),
        ("Heartwood", profile.consensus.activations.heartwood, NetworkUpgrade::Heartwood),
        ("Canopy", profile.consensus.activations.canopy, NetworkUpgrade::Canopy),
        ("NU5", profile.consensus.activations.nu5, NetworkUpgrade::Nu5),
        ("NU6", profile.consensus.activations.nu6, NetworkUpgrade::Nu6),
        ("NU6.1", profile.consensus.activations.nu6_1, NetworkUpgrade::Nu6_1),
        ("NU6.2", profile.consensus.activations.nu6_2, NetworkUpgrade::Nu6_2),
        ("NU6.3", profile.consensus.activations.nu6_3, NetworkUpgrade::Nu6_3),
        ("NU7", profile.consensus.activations.nu7, NetworkUpgrade::Nu7),
    ];
    for (name, profile_height, upgrade) in expected {
        let observed = upgrade.activation_height(network).map(|height| height.0);
        require(
            observed == profile_height,
            &format!("profile {name} activation is not representable by Zebra"),
        )?;
    }
    Ok(())
}

fn configured_orchard_restriction_start(
    profile: &HistoricalProfile,
) -> Result<Option<Height>, UnsupportedProfile> {
    let Some(start) = profile.consensus.orchard_restriction_start else {
        return Ok(None);
    };
    let start = Height::try_from(start).map_err(|_| {
        UnsupportedProfile("temporary Orchard restriction start is outside Zebra's range".into())
    })?;
    let nu6_1 = profile
        .consensus
        .activations
        .nu6_1
        .ok_or_else(|| UnsupportedProfile("Orchard restriction requires NU6.1".into()))
        .and_then(|height| {
            Height::try_from(height).map_err(|_| {
                UnsupportedProfile("NU6.1 activation is outside Zebra's range".into())
            })
        })?;
    require(
        start >= nu6_1,
        "temporary Orchard restriction starts before NU6.1",
    )?;
    if let Some(nu6_2) = profile.consensus.activations.nu6_2 {
        let nu6_2 = Height::try_from(nu6_2).map_err(|_| {
            UnsupportedProfile("NU6.2 activation is outside Zebra's range".into())
        })?;
        require(
            start < nu6_2,
            "temporary Orchard restriction must end before NU6.2",
        )?;
    }
    Ok(Some(start))
}

fn validate_orchard_restriction(
    profile: &HistoricalProfile,
    network: &Network,
) -> Result<(), UnsupportedProfile> {
    let configured_start = configured_orchard_restriction_start(profile)?;
    require(
        network.temporary_orchard_disabling_soft_fork_height() == configured_start,
        "profile temporary Orchard restriction start differs from Zebra",
    )?;

    if let Some(start) = configured_start {
        let nu6_1 = NetworkUpgrade::Nu6_1
            .activation_height(network)
            .ok_or_else(|| UnsupportedProfile("Orchard restriction requires NU6.1".into()))?;
        require(
            start >= nu6_1,
            "temporary Orchard restriction starts before NU6.1",
        )?;
        let before_start = start.previous().map_err(|_| {
            UnsupportedProfile("temporary Orchard restriction cannot start at genesis".into())
        })?;
        require(
            !network.is_orchard_temporarily_disabled(before_start)
                && network.is_orchard_temporarily_disabled(start),
            "temporary Orchard restriction start does not match Zebra's interval",
        )?;
    }

    match NetworkUpgrade::Nu6_2.activation_height(network) {
        Some(nu6_2) => {
            if let Some(start) = configured_start {
                require(
                    start < nu6_2,
                    "temporary Orchard restriction must end before NU6.2",
                )?;
                let before_nu6_2 = nu6_2.previous().map_err(|_| {
                    UnsupportedProfile("NU6.2 cannot activate at genesis".into())
                })?;
                require(
                    network.is_orchard_temporarily_disabled(before_nu6_2)
                        && !network.is_orchard_temporarily_disabled(nu6_2),
                    "temporary Orchard restriction stop does not match Zebra's interval",
                )?;
            } else {
                require(
                    !network.is_orchard_temporarily_disabled(nu6_2),
                    "Zebra enabled an unspecified temporary Orchard restriction",
                )?;
            }
        }
        None => {
            if let Some(start) = configured_start {
                require(
                    network.is_orchard_temporarily_disabled(start),
                    "unscheduled NU6.2 unexpectedly ends the Orchard restriction",
                )?;
            }
        }
    }
    Ok(())
}

fn validate_lockbox_disbursements(
    profile: &HistoricalProfile,
    expected_network: zebra_chain::parameters::NetworkKind,
    mut configured: Option<&mut Vec<ConfiguredLockboxDisbursement>>,
) -> Result<Amount<NonNegative>, UnsupportedProfile> {
    let disbursements = &profile.consensus.subsidy.lockbox_disbursements;
    require(
        disbursements.is_empty() || profile.consensus.activations.nu6_1.is_some(),
        "lockbox disbursements require a scheduled NU6.1 activation",
    )?;

    let mut total = Amount::<NonNegative>::zero();
    for disbursement in disbursements {
        require_address_script(
            &disbursement.address,
            &disbursement.script_pub_key,
            expected_network,
        )?;
        let amount = Amount::<NonNegative>::try_from(disbursement.value).map_err(|error| {
            UnsupportedProfile(format!("profile lockbox disbursement amount is invalid: {error}"))
        })?;
        total = (total + amount).map_err(|error| {
            UnsupportedProfile(format!("profile lockbox disbursement total is invalid: {error}"))
        })?;
        if let Some(outputs) = configured.as_deref_mut() {
            outputs.push(ConfiguredLockboxDisbursement {
                address: disbursement.address.clone(),
                amount,
            });
        }
    }
    Ok(total)
}

fn validate_network_lockbox_disbursements(
    profile: &HistoricalProfile,
    network: &Network,
    profile_total: Amount<NonNegative>,
) -> Result<(), UnsupportedProfile> {
    let profile_disbursements = &profile.consensus.subsidy.lockbox_disbursements;
    let activation = NetworkUpgrade::Nu6_1.activation_height(network);
    require(
        activation.map(|height| height.0) == profile.consensus.activations.nu6_1,
        "lockbox payout activation differs from NU6.1",
    )?;
    let Some(activation) = activation else {
        return require(
            profile_disbursements.is_empty() && profile_total.is_zero(),
            "lockbox disbursements require a scheduled NU6.1 activation",
        );
    };
    if profile.network.kind == NetworkKind::Mainnet {
        require(
            !profile_disbursements.is_empty(),
            "Mainnet profile omits the fixed NU6.1 lockbox disbursements",
        )?;
    }

    let expected = network.lockbox_disbursements(activation);
    require(
        profile_disbursements.len() == expected.len(),
        "profile lockbox output multiplicity differs from Zebra",
    )?;
    for (profile_output, (address, amount)) in profile_disbursements.iter().zip(expected) {
        require(
            profile_output.address == address.to_string()
                && profile_output.value == amount.zatoshis(),
            "profile lockbox output differs from Zebra",
        )?;
    }
    require(
        network.lockbox_disbursement_total_amount(activation) == profile_total,
        "profile lockbox output total differs from Zebra",
    )?;

    let before = activation.previous().map_err(|_| {
        UnsupportedProfile("NU6.1 lockbox payout cannot activate at genesis".into())
    })?;
    let after = activation.next().map_err(|_| {
        UnsupportedProfile("NU6.1 lockbox payout cannot activate at the maximum height".into())
    })?;
    for height in [before, after] {
        require(
            network.lockbox_disbursements(height).is_empty()
                && network.lockbox_disbursement_total_amount(height).is_zero(),
            "Zebra lockbox payout is not limited to NU6.1 activation",
        )?;
    }
    Ok(())
}

fn selected_funding_recipient_count(
    start: Height,
    end: Height,
    network: &Network,
) -> Result<usize, UnsupportedProfile> {
    let last = end.previous().map_err(|_| {
        UnsupportedProfile("funding stream selected overlap is empty".into())
    })?;
    let count = funding_stream_address_period(last, network)
        .checked_sub(funding_stream_address_period(start, network))
        .and_then(|periods| periods.checked_add(1))
        .and_then(|periods| usize::try_from(periods).ok())
        .ok_or_else(|| {
            UnsupportedProfile("Zebra funding recipient period count is outside profile range".into())
        })?;
    Ok(count)
}

fn validate_rewards(
    profile: &HistoricalProfile,
    network: &Network,
    lockbox_total: Amount<NonNegative>,
) -> Result<(), UnsupportedProfile> {
    let subsidy = &profile.consensus.subsidy;
    validate_network_lockbox_disbursements(profile, network, lockbox_total)?;
    let expected_slow_start = network.slow_start_interval().0;
    let expected_pre_halving = u32::try_from(network.pre_blossom_halving_interval())
        .map_err(|_| UnsupportedProfile("Zebra pre-Blossom halving interval is outside profile range".into()))?;
    let expected_post_halving = u32::try_from(network.post_blossom_halving_interval())
        .map_err(|_| UnsupportedProfile("Zebra post-Blossom halving interval is outside profile range".into()))?;
    let expected_funding_period = expected_post_halving / 48;
    require(
        subsidy.slow_start_interval == expected_slow_start
            && subsidy.pre_blossom_halving_interval == expected_pre_halving
            && subsidy.post_blossom_halving_interval == expected_post_halving
            && subsidy.funding_period_length == expected_funding_period,
        "profile subsidy schedule differs from Zebra",
    )?;
    require(
        subsidy.coinbase_must_be_shielded == !network.should_allow_unshielded_coinbase_spends(),
        "profile coinbase shielding policy differs from Zebra",
    )?;
    require(
        subsidy.founders.len() == network.founder_address_list().len(),
        "profile founders table is incomplete or has unsupported entries",
    )?;
    for (founder, expected) in subsidy.founders.iter().zip(network.founder_address_list()) {
        require(
            founder.address == *expected,
            "profile founders address differs from Zebra's selected network table",
        )?;
        require_address_script(&founder.address, &founder.script_pub_key, network.t_addr_kind())?;
    }

    // A scheduled NU7 without explicit parameters deliberately retains the legacy cutoff.
    let capability_end = (!supports_upgrade(profile, NetworkUpgrade::Nu7))
        .then(|| NetworkUpgrade::Nu7.activation_height(network))
        .flatten();
    let expected_groups = network
        .all_funding_streams()
        .iter()
        .filter(|group| capability_end.is_none_or(|end| group.height_range().start < end))
        .collect::<Vec<_>>();
    let supported_streams = subsidy
        .funding_streams
        .iter()
        .filter(|stream| capability_end.is_none_or(|end| stream.start_height < end.0))
        .collect::<Vec<_>>();
    let mut profile_ranges = supported_streams
        .iter()
        .map(|stream| (stream.start_height, stream.end_height))
        .collect::<Vec<_>>();
    profile_ranges.sort_unstable();
    profile_ranges.dedup();
    require(
        profile_ranges.len() == expected_groups.len(),
        "profile funding groups differ from Zebra's supported funding epochs",
    )?;

    for expected_group in expected_groups {
        let range = expected_group.height_range();
        let selected_end = capability_end.map_or(range.end, |end| range.end.min(end));
        let mut group = Vec::with_capacity(expected_group.recipients().len());
        for stream in supported_streams
            .iter()
            .copied()
            .filter(|stream| stream.start_height == range.start.0)
        {
            let stream_end = Height::try_from(stream.end_height).map_err(|_| {
                UnsupportedProfile("profile funding stream end height is outside Zebra's range".into())
            })?;
            let stream_selected_end = capability_end.map_or(stream_end, |end| stream_end.min(end));
            if stream_selected_end == selected_end {
                group.push(stream);
            }
        }
        require(
            group.len() == expected_group.recipients().len(),
            "profile funding group has the wrong receiver multiplicity",
        )?;
        for id in 0..=3 {
            let receiver = funding_receiver(id)?;
            let profile_stream = group.iter().copied().find(|stream| stream.id == id);
            let zebra_recipient = expected_group.recipient(receiver);
            match (profile_stream, zebra_recipient) {
                (None, None) => {}
                (Some(_), None) | (None, Some(_)) => {
                    return Err(UnsupportedProfile("profile funding receiver differs from Zebra".into()));
                }
                (Some(stream), Some(expected)) => {
                    require(
                        stream.denominator == 100 && u64::from(stream.numerator) == expected.numerator(),
                        "profile funding amount differs from Zebra's instantiated table",
                    )?;
                    if receiver == FundingStreamReceiver::Deferred {
                        require(
                            expected.addresses().is_empty()
                                && stream.recipients.len() == 1
                                && matches!(stream.recipients.first(), Some(FundingRecipient::Deferred)),
                            "profile deferred funding destination differs from Zebra",
                        )?;
                        continue;
                    }

                    let selected_recipients =
                        selected_funding_recipient_count(range.start, selected_end, network)?;
                    require(
                        stream.recipients.len() >= selected_recipients
                            && expected.addresses().len() >= selected_recipients,
                        "profile funding recipient table does not cover Zebra's selected periods",
                    )?;
                    if selected_end == range.end {
                        require(
                            stream.recipients.len() == expected.addresses().len(),
                            "profile funding recipient table differs from Zebra's full schedule",
                        )?;
                    }
                    for (recipient, address) in stream
                        .recipients
                        .iter()
                        .take(selected_recipients)
                        .zip(expected.addresses().iter().take(selected_recipients))
                    {
                        let FundingRecipient::Transparent { encoded, script_pub_key } = recipient else {
                            return Err(UnsupportedProfile("profile funding recipient is not a Zebra transparent address".into()));
                        };
                        require(
                            encoded == &address.to_string(),
                            "profile funding address differs from Zebra's selected recipient",
                        )?;
                        require_address_script(encoded, script_pub_key, network.t_addr_kind())?;
                    }
                }
            }
        }
    }
    Ok(())
}

fn configured_funding_streams(
    profile: &HistoricalProfile,
) -> Result<Vec<ConfiguredFundingStreams>, UnsupportedProfile> {
    let streams = &profile.consensus.subsidy.funding_streams;
    if streams.is_empty() {
        return Ok(Vec::new());
    }
    let mut ranges = streams
        .iter()
        .map(|stream| (stream.start_height, stream.end_height))
        .collect::<Vec<_>>();
    ranges.sort_unstable();
    ranges.dedup();

    let mut configured = Vec::with_capacity(ranges.len());
    for (start, end) in ranges {
        let group = streams
            .iter()
            .filter(|stream| stream.start_height == start && stream.end_height == end)
            .collect::<Vec<_>>();
        let mut recipients = Vec::with_capacity(group.len());
        for id in 0..=3 {
            let Some(stream) = group.iter().copied().find(|stream| stream.id == id) else {
                continue;
            };
            let receiver = funding_receiver(id)?;
            let addresses = match stream.recipients.as_slice() {
                [FundingRecipient::Deferred] if receiver == FundingStreamReceiver::Deferred => None,
                recipients if receiver != FundingStreamReceiver::Deferred => {
                    let mut addresses = Vec::with_capacity(recipients.len());
                    for recipient in recipients {
                        let FundingRecipient::Transparent { encoded, script_pub_key } = recipient else {
                            return Err(UnsupportedProfile("configured Zebra funding recipients must be transparent".into()));
                        };
                        require_address_script(
                            encoded,
                            script_pub_key,
                            zebra_chain::parameters::NetworkKind::Testnet,
                        )?;
                        addresses.push(encoded.clone());
                    }
                    require(!addresses.is_empty(), "configured funding stream has no recipients")?;
                    Some(addresses)
                }
                _ => return Err(UnsupportedProfile("configured deferred stream must be its singleton deferred destination".into())),
            };
            recipients.push(ConfiguredFundingStreamRecipient {
                receiver,
                numerator: u64::from(stream.numerator),
                addresses,
            });
        }
        require(
            recipients.len() == group.len(),
            "configured funding stream group has duplicate or unsupported receiver IDs",
        )?;
        configured.push(ConfiguredFundingStreams {
            height_range: Some(Height(start)..Height(end)),
            recipients: Some(recipients),
        });
    }
    Ok(configured)
}

fn validate_checkpoints(
    profile: &HistoricalProfile,
    checkpoints: &[(Height, Hash)],
    network: &Network,
) -> Result<(), UnsupportedProfile> {
    let canopy = profile
        .consensus
        .activations
        .canopy
        .ok_or_else(|| UnsupportedProfile("profile omits Canopy activation".into()))?;
    require(canopy > 0, "Canopy cannot activate at genesis")?;
    let parent = Height(canopy - 1);
    require(
        checkpoints.last().map(|(height, _)| *height) == Some(parent),
        "per-height checkpoint set must end exactly at Canopy-1",
    )?;
    require(
        checkpoints.first().map(|(height, hash)| (*height, *hash))
            == Some((Height::MIN, network.genesis_hash())),
        "checkpoint genesis does not bind the selected network genesis",
    )?;
    for (expected, (height, _)) in checkpoints.iter().enumerate() {
        require(
            height.0 == u32::try_from(expected).unwrap_or(u32::MAX),
            "checkpoint list is not an explicit contiguous original prefix",
        )?;
    }
    Ok(())
}

fn funding_receiver(id: u32) -> Result<FundingStreamReceiver, UnsupportedProfile> {
    match id {
        0 => Ok(FundingStreamReceiver::Ecc),
        1 => Ok(FundingStreamReceiver::ZcashFoundation),
        2 => Ok(FundingStreamReceiver::MajorGrants),
        3 => Ok(FundingStreamReceiver::Deferred),
        _ => Err(UnsupportedProfile("unsupported funding stream receiver".into())),
    }
}

fn parse_magic(value: &str) -> Result<[u8; 4], UnsupportedProfile> {
    let bytes = hex::decode(value)
        .map_err(|_| UnsupportedProfile("profile network magic is not hexadecimal".into()))?;
    bytes
        .try_into()
        .map_err(|_| UnsupportedProfile("profile network magic is not four bytes".into()))
}

fn require_address_script(
    encoded: &str,
    script_pub_key: &str,
    expected_network: zebra_chain::parameters::NetworkKind,
) -> Result<(), UnsupportedProfile> {
    let address = transparent::Address::from_str(encoded)
        .map_err(|_| UnsupportedProfile("profile transparent address is not Zebra-parseable".into()))?;
    require(
        address.network_kind() == expected_network,
        "profile transparent address belongs to the wrong network",
    )?;
    require(
        hex::encode(address.script().as_raw_bytes()) == script_pub_key,
        "profile transparent scriptPubKey does not bind its encoded address",
    )
}

fn require(condition: bool, message: &str) -> Result<(), UnsupportedProfile> {
    condition.then_some(()).ok_or_else(|| UnsupportedProfile(message.into()))
}

fn parameter_error(error: impl fmt::Display) -> UnsupportedProfile {
    UnsupportedProfile(format!("profile cannot be represented by Zebra: {error}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use zebra_chain::parameters::subsidy::{funding_stream_address, height_for_halving};


    const MAINNET_NU62: u32 = 3_364_600;
    const MAINNET_NU63: u32 = 3_428_143;
    const MAINNET_NU63_INTERIOR: u32 = 3_461_400;
    const MAINNET_NU7: u32 = 3_543_405;
    const MAINNET_ADJUSTED_THIRD_HALVING: u32 = 6_132_390;
    const FINAL_EPOCH: u32 = 3_146_400;

    fn profile(document: &str) -> HistoricalProfile {
        serde_json::from_str(document).expect("checked-in profile decodes")
    }

    fn mainnet_profile() -> HistoricalProfile {
        profile(include_str!("../../../../profiles/zcash-historical-mainnet-v2.json"))
    }

    fn mainnet_nu7_profile() -> HistoricalProfile {
        profile(include_str!(
            "../../../../profiles/zcash-historical-mainnet-nu7.json"
        ))
    }
    #[derive(Clone, Copy)]
    struct PublicNu7Parameters {
        activation: u32,
        blossom: u32,
        first_halving: u32,
        second_halving: u32,
        adjusted_third_halving: u32,
        reissuance: u32,
        seed: u64,
    }

    const MAINNET_NU7_PARAMETERS: PublicNu7Parameters = PublicNu7Parameters {
        activation: 3_543_405,
        blossom: 653_600,
        first_halving: 1_046_400,
        second_halving: 2_726_400,
        adjusted_third_halving: 6_132_390,
        reissuance: 8_939_664,
        seed: 36_858_445_520,
    };

    const TESTNET_NU7_PARAMETERS: PublicNu7Parameters = PublicNu7Parameters {
        activation: 4_465_026,
        blossom: 584_000,
        first_halving: 1_116_000,
        second_halving: 2_796_000,
        adjusted_third_halving: 4_497_948,
        reissuance: 7_305_222,
        seed: 55_768_414_957,
    };

    fn independently_derived_reissuance(parameters: PublicNu7Parameters) -> u32 {
        const MAX_MONEY: u128 = 2_100_000_000_000_000;
        const MAX_SUBSIDY: u128 = 1_250_000_000;
        const SLOW_START_INTERVAL: u128 = 20_000;
        const SLOW_START_SHIFT: u128 = SLOW_START_INTERVAL / 2;
        const POST_NU7_SUBSIDY: u128 = MAX_SUBSIDY / 2 / 3;
        const THIRD_HALVING_SUBSIDY: u128 = POST_NU7_SUBSIDY / 8;
        const BLOCK_SUBSIDY_FRACTION_DENOMINATOR: u128 = 10_000_000_000;
        const LN2_SCALED: u128 = 6_931_680_000;
        const POST_BLOSSOM_HALVING_INTERVAL: u128 = 1_680_000;

        let fraction_numerator = LN2_SCALED / (POST_BLOSSOM_HALVING_INTERVAL * 3);
        assert_eq!(fraction_numerator, 1_375);

        let slow_start_total = (MAX_SUBSIDY / SLOW_START_INTERVAL)
            * ((SLOW_START_INTERVAL - 1) * SLOW_START_INTERVAL / 2
                + SLOW_START_INTERVAL
                - SLOW_START_SHIFT);
        let issued_before_third = slow_start_total
            + u128::from(parameters.blossom - SLOW_START_INTERVAL as u32) * MAX_SUBSIDY
            + u128::from(parameters.first_halving - parameters.blossom) * (MAX_SUBSIDY / 2)
            + u128::from(parameters.second_halving - parameters.first_halving)
                * (MAX_SUBSIDY / 4)
            + u128::from(parameters.activation - parameters.second_halving)
                * (MAX_SUBSIDY / 8)
            + u128::from(parameters.adjusted_third_halving - parameters.activation)
                * (MAX_SUBSIDY / 2 / 3 / 4);
        let reserve_before_third = MAX_MONEY - issued_before_third;
        let strict_upper_bound =
            (THIRD_HALVING_SUBSIDY - 1) * BLOCK_SUBSIDY_FRACTION_DENOMINATOR;
        let weighted_reserve = reserve_before_third * fraction_numerator;
        let per_block_decrease = THIRD_HALVING_SUBSIDY * fraction_numerator;
        let blocks_after_third =
            (weighted_reserve - strict_upper_bound).div_ceil(per_block_decrease);

        u32::try_from(u128::from(parameters.adjusted_third_halving) + blocks_after_third)
            .expect("public reissuance height fits the block-height domain")
    }

    fn independently_crosses_reissuance_at(
        parameters: PublicNu7Parameters,
        height: u32,
    ) -> bool {
        const MAX_MONEY: u128 = 2_100_000_000_000_000;
        const MAX_SUBSIDY: u128 = 1_250_000_000;
        const SLOW_START_INTERVAL: u128 = 20_000;
        const SLOW_START_SHIFT: u128 = SLOW_START_INTERVAL / 2;
        const BLOCK_SUBSIDY_FRACTION_DENOMINATOR: u128 = 10_000_000_000;
        const FRACTION_NUMERATOR: u128 = 1_375;
        const THIRD_HALVING_SUBSIDY: u128 = MAX_SUBSIDY / 2 / 3 / 8;

        assert!(height > parameters.adjusted_third_halving);
        let slow_start_total = (MAX_SUBSIDY / SLOW_START_INTERVAL)
            * ((SLOW_START_INTERVAL - 1) * SLOW_START_INTERVAL / 2
                + SLOW_START_INTERVAL
                - SLOW_START_SHIFT);
        let issued_before_third = slow_start_total
            + u128::from(parameters.blossom - SLOW_START_INTERVAL as u32) * MAX_SUBSIDY
            + u128::from(parameters.first_halving - parameters.blossom) * (MAX_SUBSIDY / 2)
            + u128::from(parameters.second_halving - parameters.first_halving)
                * (MAX_SUBSIDY / 4)
            + u128::from(parameters.activation - parameters.second_halving)
                * (MAX_SUBSIDY / 8)
            + u128::from(parameters.adjusted_third_halving - parameters.activation)
                * (MAX_SUBSIDY / 2 / 3 / 4);
        let reserve = MAX_MONEY
            - issued_before_third
            - u128::from(height - parameters.adjusted_third_halving) * THIRD_HALVING_SUBSIDY;
        let reference = (reserve * FRACTION_NUMERATOR)
            .div_ceil(BLOCK_SUBSIDY_FRACTION_DENOMINATOR);

        reference < THIRD_HALVING_SUBSIDY
    }

    fn configured_nu7_checkpoints(profile: &HistoricalProfile) -> Vec<(Height, Hash)> {
        let canopy = profile
            .consensus
            .activations
            .canopy
            .expect("configured profile schedules Canopy");
        let genesis = profile
            .consensus
            .genesis
            .block_hash
            .parse::<Hash>()
            .expect("configured genesis hash parses");

        (0..canopy)
            .map(|height| {
                let hash = if height == 0 {
                    genesis
                } else {
                    let mut bytes = [0; 32];
                    bytes[..4].copy_from_slice(&height.to_le_bytes());
                    Hash(bytes)
                };
                (Height(height), hash)
            })
            .collect()
    }

    fn configured_nu7_network(profile: &HistoricalProfile) -> Network {
        let checkpoints = configured_nu7_checkpoints(profile);
        build_configured_testnet(profile, &checkpoints)
            .expect("configured NU7 parameters construct a Zebra Testnet")
    }
    #[test]
    fn public_nu7_parameters_match_zebra_and_independent_integer_crossovers() {
        for (target, parameters) in [
            (ParameterNetwork::Mainnet, MAINNET_NU7_PARAMETERS),
            (ParameterNetwork::Testnet, TESTNET_NU7_PARAMETERS),
        ] {
            let network =
                parameter_observation_network(target).expect("public Zebra parameters are valid");
            let activation = Height(parameters.activation);

            assert_eq!(
                NetworkUpgrade::Nu7.activation_height(&network),
                Some(activation)
            );
            let heights = [Height(parameters.activation - 1), activation, Height(parameters.activation + 1)];
            let upgrades = heights.map(|height| NetworkUpgrade::current(&network, height));
            assert_eq!(upgrades, [NetworkUpgrade::Nu6_3, NetworkUpgrade::Nu7, NetworkUpgrade::Nu7]);
            let branches = upgrades.map(|upgrade| upgrade.branch_id().map(u32::from));
            assert_eq!(branches[1..], [Some(0x7719_0ad9); 2]);
            let spacing = upgrades.map(|upgrade| upgrade.target_spacing().num_seconds());
            assert_eq!(spacing, [75, 25, 25]);
            let windows = heights.map(|height| NetworkUpgrade::averaging_window_for_height(&network, height));
            assert_eq!(windows, [17, 102, 102]);
            assert_eq!(
                height_for_halving(3, &network),
                Some(Height(parameters.adjusted_third_halving))
            );
            assert_eq!(
                network.nsm_reissuance_height(),
                Some(Height(parameters.reissuance))
            );
            assert_eq!(
                u64::from(network.initial_nsm_value_balance()),
                parameters.seed
            );
            let earlier = chrono::DateTime::UNIX_EPOCH;
            let gaps = [449, 450, 451];
            let minimum_difficulty = gaps.map(|gap| NetworkUpgrade::is_testnet_min_difficulty_block(
                &network, activation, earlier + chrono::Duration::seconds(gap), earlier,
            ));
            assert_eq!(minimum_difficulty, [false, false, target == ParameterNetwork::Testnet]);

            assert_eq!(
                independently_derived_reissuance(parameters),
                parameters.reissuance
            );
            assert!(!independently_crosses_reissuance_at(
                parameters,
                parameters.reissuance - 1
            ));
            assert!(independently_crosses_reissuance_at(
                parameters,
                parameters.reissuance
            ));
            println!("{}", serde_json::json!({
                "scope": "public parameter and supplied timestamp-gap tests; no public ancestry",
                "network": if target == ParameterNetwork::Mainnet { "mainnet" } else { "testnet" },
                "heights": heights.map(|height| height.0),
                "upgrades": upgrades.map(|upgrade| format!("{upgrade:?}")),
                "branchIds": branches,
                "spacingSeconds": spacing,
                "averagingWindow": windows,
                "activationGapsSeconds": gaps,
                "testnetMinimumDifficulty": minimum_difficulty,
            }));
        }
    }

    #[test]
    fn mainnet_nu7_funding_rotation_uses_actual_direct_p2pkh_recipients() {
        let profile = mainnet_nu7_profile();
        profile.validate().expect("opted-in Mainnet profile is valid");
        validate_mainnet(&profile).expect("opted-in Mainnet profile admits the actual network");
        let network =
            parameter_observation_network(ParameterNetwork::Mainnet).expect("Mainnet parameters");

        for (height, expected_index, expected_address, expected_script) in [
            (
                3_612_389,
                11,
                "t3cFfPt1Bcvgez9ZbMBFWeZsskxTkPzGCow",
                "a914c20cd5bdf7964ca61764db66bc2531b1792a084d87",
            ),
            (
                3_612_390,
                12,
                "t1MkHnkxVjNpNbCrSs3AJ8J7ZSp6NTYiUcG",
                "76a9142a7e627ed7e826b72168ab98740e563d0c52987a88ac",
            ),
            (
                3_612_391,
                12,
                "t1MkHnkxVjNpNbCrSs3AJ8J7ZSp6NTYiUcG",
                "76a9142a7e627ed7e826b72168ab98740e563d0c52987a88ac",
            ),
        ] {
            let height = Height(height);
            let streams = network
                .funding_streams(height)
                .expect("Mainnet funding streams apply");
            let index = usize::try_from(
                1 + funding_stream_address_period(height, &network)
                    - funding_stream_address_period(streams.height_range().start, &network),
            )
            .expect("funding period index is non-negative")
                - 1;
            let address = funding_stream_address(height, &network, FundingStreamReceiver::MajorGrants)
                .expect("Major Grants has a transparent recipient");

            assert_eq!(index, expected_index);
            assert_eq!(address.to_string(), expected_address);
            assert_eq!(hex::encode(address.script().as_raw_bytes()), expected_script);
        }

        let final_height = Height(6_132_389);
        assert_eq!(
            network
                .funding_streams(final_height)
                .expect("final funding block is included")
                .height_range()
                .end,
            Height(6_132_390)
        );
        let final_address =
            funding_stream_address(final_height, &network, FundingStreamReceiver::MajorGrants)
                .expect("final funding block has a Major Grants recipient");
        assert_eq!(
            final_address.to_string(),
            "t1MkHnkxVjNpNbCrSs3AJ8J7ZSp6NTYiUcG"
        );
        assert_eq!(
            hex::encode(final_address.script().as_raw_bytes()),
            "76a9142a7e627ed7e826b72168ab98740e563d0c52987a88ac"
        );
        assert!(network.funding_streams(Height(6_132_390)).is_none());
        assert!(
            funding_stream_address(
                Height(6_132_390),
                &network,
                FundingStreamReceiver::MajorGrants
            )
            .is_none()
        );
    }

    #[test]
    fn configured_nu7_is_testnet_not_regtest_and_rejects_invalid_nsm_inputs() {
        let configured = profile(include_str!(
            "../../../../profiles/configured-regtest-nu7.json"
        ));
        configured
            .validate()
            .expect("configured NU7 profile has valid core fields");
        let network = configured_nu7_network(&configured);
        assert!(!network.is_regtest());
        assert!(!network.disable_pow());
        assert_eq!(
            NetworkUpgrade::Nu7.activation_height(&network),
            Some(Height(480))
        );
        assert_eq!(u64::from(network.initial_nsm_value_balance()), 20_001);
        assert_eq!(network.nsm_reissuance_height(), Some(Height(600)));

        let regtest =
            parameter_observation_network(ParameterNetwork::Regtest).expect("Regtest parameters");
        assert!(regtest.is_regtest());
        assert!(regtest.disable_pow());
        assert_eq!(NetworkUpgrade::Nu7.activation_height(&regtest), None);
        assert_eq!(u64::from(regtest.initial_nsm_value_balance()), 0);
        assert_eq!(regtest.nsm_reissuance_height(), None);

        let checkpoints = configured_nu7_checkpoints(&configured);
        let mut invalid_reissuance = configured.clone();
        invalid_reissuance
            .consensus
            .nu7
            .as_mut()
            .expect("configured NU7 parameters")
            .nsm_reissuance_height = 479;
        let error = build_configured_testnet(&invalid_reissuance, &checkpoints)
            .expect_err("pre-activation NSM reissuance must not reach Zebra construction");
        assert!(error.to_string().contains("reissuance"));

        let mut zero_coefficient = configured;
        zero_coefficient.consensus.subsidy.pre_blossom_halving_interval = 1_500_000_000;
        zero_coefficient
            .consensus
            .subsidy
            .post_blossom_halving_interval = 3_000_000_000;
        let error = build_configured_testnet(&zero_coefficient, &checkpoints)
            .expect_err("zero NSM coefficient must not reach Zebra construction");
        assert!(error.to_string().contains("fraction numerator"));
    }


    fn shorten_final_epoch(profile: &mut HistoricalProfile, end: u32) {
        let mut changed = 0;
        for stream in &mut profile.consensus.subsidy.funding_streams {
            if stream.start_height == FINAL_EPOCH {
                stream.end_height = end;
                changed += 1;
            }
        }
        assert_eq!(changed, 2);
    }

    fn substitute_final_recipient(profile: &mut HistoricalProfile, index: usize) {
        let streams = &mut profile.consensus.subsidy.funding_streams;
        let replacement = streams.iter().find(|stream| stream.id == 0)
            .expect("Canopy receiver 0").recipients[0].clone();
        let FundingRecipient::Transparent { encoded, script_pub_key } = &replacement else {
            panic!("the replacement must be a real Mainnet address");
        };
        require_address_script(encoded, script_pub_key, Network::Mainnet.t_addr_kind())
            .expect("replacement is a valid Mainnet address/script pair");
        let stream = streams.iter_mut().find(|stream| stream.start_height == FINAL_EPOCH && stream.id == 2)
            .expect("NU6.1 receiver 2");
        assert_ne!(stream.recipients[index], replacement);
        stream.recipients[index] = replacement;
    }

    #[test]
    fn mainnet_funding_rejects_shortened_supported_epochs() {
        for end in [
            MAINNET_NU62,
            MAINNET_NU63,
            MAINNET_NU63_INTERIOR,
            MAINNET_NU7 - 1,
        ] {
            let mut profile = mainnet_profile();
            shorten_final_epoch(&mut profile, end);
            profile.validate().expect("shortening preserves the generic profile shape");
            let error = validate_mainnet(&profile).expect_err("must cover every supported height");
            assert_eq!(error.0, "profile funding group has the wrong receiver multiplicity", "end {end}");
        }
    }

    #[test]
    fn mainnet_funding_rejects_each_post_nu7_recipient() {
        let profile = mainnet_nu7_profile();
        let selected = selected_funding_recipient_count(
            Height(FINAL_EPOCH),
            Height(MAINNET_ADJUSTED_THIRD_HALVING),
            &Network::Mainnet,
        ).expect("Mainnet selected recipient count is representable");
        assert_eq!(selected, 36, "the adjusted epoch needs all public recipients");

        for index in 12..selected {
            let mut profile = profile.clone();
            substitute_final_recipient(&mut profile, index);
            profile.validate().expect("substitution preserves the generic profile shape");
            let error = validate_mainnet(&profile).expect_err("must compare the selected recipient");
            assert_eq!(error.0, "profile funding address differs from Zebra's selected recipient", "index {index}");
        }
    }

    #[test]
    fn configured_profiles_preserve_scheduled_and_unscheduled_nu7_boundaries() {
        let unscheduled = profile(include_str!("../../../../profiles/configured-regtest-nu62.json"));
        unscheduled.validate().expect("NU6.2 profile permits an unscheduled future boundary");
        assert_eq!(unscheduled.consensus.activations.nu6_3, Some(420));
        assert_eq!(unscheduled.consensus.activations.nu7, None);

        let scheduled = profile(include_str!("../../../../profiles/configured-regtest-nu63.json"));
        scheduled.validate().expect("NU6.3 profile schedules the configured NU7 boundary");
        assert_eq!(scheduled.consensus.activations.nu6_3, Some(420));
        assert_eq!(scheduled.consensus.activations.nu7, Some(480));
        assert!(!supports_upgrade(&scheduled, NetworkUpgrade::Nu7));
    }

    #[test]
    fn mainnet_rejects_an_unscheduled_nu7_boundary() {
        let mut profile = mainnet_profile();
        profile.consensus.activations.nu7 = None;
        let error = validate_mainnet(&profile).expect_err("Mainnet must retain its published NU7 schedule");
        assert_eq!(error.0, "profile NU7 activation is not representable by Zebra");
    }

    #[test]
    fn historical_capability_is_profile_controlled_at_nu7() {
        let legacy_mainnet = mainnet_profile();
        legacy_mainnet
            .validate()
            .expect("checked-in legacy Mainnet profile validates");
        assert!(!supports_upgrade(&legacy_mainnet, NetworkUpgrade::Nu7));

        let mainnet = mainnet_nu7_profile();
        mainnet.validate().expect("checked-in NU7 Mainnet profile validates");
        assert!(supports_upgrade(&mainnet, NetworkUpgrade::Nu7));
        let legacy = profile(include_str!("../../../../profiles/configured-regtest-nu63.json"));
        assert!(supports_upgrade(&legacy, NetworkUpgrade::Nu6_3));
        assert!(!supports_upgrade(&legacy, NetworkUpgrade::Nu7));

        assert_eq!(
            NetworkUpgrade::Nu7
                .activation_height(&parameter_observation_network(ParameterNetwork::Testnet)
                    .expect("public Testnet parameters"))
                .map(|height| height.0),
            Some(4_465_026),
        );
        assert!(
            parameter_observation_network(ParameterNetwork::Regtest)
                .expect("Regtest parameters")
                .is_regtest()
        );
    }
}
