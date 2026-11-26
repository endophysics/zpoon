use std::{fmt, path::Path, str::FromStr};

use validation_core::historical::{
    AddressNetwork, FundingRecipient, HistoricalProfile, LoadedProfile, NetworkKind,
};
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::{Hash, Height},
    parameters::{
        subsidy::{funding_stream_address_period, FundingStreamReceiver, ParameterSubsidy},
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

/// The first upgrade outside both historical validation and profile equivalence.
pub(super) const FIRST_UNSUPPORTED_UPGRADE: NetworkUpgrade = NetworkUpgrade::Nu7;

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
    let builder = match orchard_restriction_start {
        Some(height) => builder.with_temporary_orchard_disabling_soft_fork_height(height),
        None => builder.disable_temporary_orchard_disabling_soft_fork(),
    };
    let network = builder.to_network().map_err(parameter_error)?;

    require(!network.disable_pow(), "configured network unexpectedly disables proof of work")?;
    validate_activations(profile, &network)?;
    validate_orchard_restriction(profile, &network)?;
    validate_rewards(profile, &network, lockbox_total)?;
    Ok(network)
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

    // Public schedules can differ beyond the adapter's supported heights.
    let capability_end = (profile.network.kind == NetworkKind::Mainnet)
        .then(|| FIRST_UNSUPPORTED_UPGRADE.activation_height(network))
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
    use std::sync::Arc;

    const MAINNET_NU62: u32 = 3_364_600;
    const MAINNET_NU63: u32 = 3_428_143;
    const MAINNET_NU63_INTERIOR: u32 = 3_461_400;
    const MAINNET_NU7: u32 = 3_543_405;
    const FINAL_EPOCH: u32 = 3_146_400;

    fn profile(document: &str) -> HistoricalProfile {
        serde_json::from_str(document).expect("checked-in profile decodes")
    }

    fn mainnet_profile() -> HistoricalProfile {
        profile(include_str!("../../../../profiles/zcash-historical-mainnet-v2.json"))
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
        for end in [MAINNET_NU62, MAINNET_NU63, MAINNET_NU63_INTERIOR, MAINNET_NU7 - 1] {
            let mut profile = mainnet_profile();
            shorten_final_epoch(&mut profile, end);
            profile.validate().expect("shortening preserves the generic profile shape");
            let error = validate_mainnet(&profile).expect_err("must cover every supported height");
            assert_eq!(error.0, "profile funding group has the wrong receiver multiplicity", "end {end}");
        }
    }

    #[test]
    fn mainnet_funding_rejects_each_newly_selected_recipient() {
        let profile = mainnet_profile();
        let selected = selected_funding_recipient_count(
            Height(FINAL_EPOCH),
            Height(MAINNET_NU7),
            &Network::Mainnet,
        ).expect("Mainnet selected recipient count is representable");
        assert_eq!(selected, 12, "NU7 starts after Mainnet recipient index 11");

        for index in 7..selected {
            let mut profile = profile.clone();
            substitute_final_recipient(&mut profile, index);
            profile.validate().expect("substitution preserves the generic profile shape");
            let error = validate_mainnet(&profile).expect_err("must compare the selected recipient");
            assert_eq!(error.0, "profile funding address differs from Zebra's selected recipient", "index {index}");
        }
    }

    #[test]
    fn mainnet_funding_accepts_future_only_differences() {
        let profile = mainnet_profile();
        profile.validate().expect("checked-in Mainnet profile validates");
        validate_mainnet(&profile).expect("checked-in profile agrees throughout the supported interval");

        let mut future_recipient = profile.clone();
        substitute_final_recipient(&mut future_recipient, 12);
        future_recipient.validate().expect("future recipient is well-formed");
        validate_mainnet(&future_recipient).expect("recipient 12 first applies at or after NU7");

        let mut future_end = profile;
        shorten_final_epoch(&mut future_end, MAINNET_NU7);
        future_end.validate().expect("NU7-ending ranges are well-formed");
        validate_mainnet(&future_end).expect("ranges ending at NU7 retain the entire supported interval");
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

        let testnet = Network::Testnet(Arc::new(Parameters::default()));
        assert_eq!(NetworkUpgrade::current(&testnet, Height(4_465_025)), NetworkUpgrade::Nu6_3);
        assert_eq!(NetworkUpgrade::current(&testnet, Height(4_465_026)), NetworkUpgrade::Nu7);
    }

    #[test]
    fn mainnet_rejects_an_unscheduled_nu7_boundary() {
        let mut profile = mainnet_profile();
        profile.consensus.activations.nu7 = None;
        let error = validate_mainnet(&profile).expect_err("Mainnet must retain its published NU7 schedule");
        assert_eq!(error.0, "profile NU7 activation is not representable by Zebra");
    }

    #[test]
    fn historical_capability_ends_at_the_published_nu7_heights() {
        let mainnet = FIRST_UNSUPPORTED_UPGRADE
            .activation_height(&Network::Mainnet)
            .map(|height| height.0);
        let testnet = FIRST_UNSUPPORTED_UPGRADE
            .activation_height(&Network::Testnet(Arc::new(Parameters::default())))
            .map(|height| height.0);
        assert_eq!(mainnet, Some(MAINNET_NU7));
        assert_eq!(testnet, Some(4_465_026));
    }
}
