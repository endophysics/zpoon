//! Checked historical profile protocol shared by replay harnesses and native references.
//!
//! This module owns schema-2 historical configuration parsing, bounded loading, identity,
//! activation selection, and corpus-path checks. It is deliberately below both native providers
//! and replay harnesses; it does not make a consensus decision for a candidate block.

use anyhow::{bail, ensure, Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Component, Path, PathBuf},
};

pub const LEGACY_PIN: &str = "0512e9eb00f97172346e0fac854625d59771e4f7";
pub const ERA_PIN: &str = "6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d";
pub const ZEBRA_PIN: &str = "534549fe6b4c851b4785515fd03380cbea9e1a23";
pub const HISTORICAL_PROFILE_SCHEMA_VERSION: u32 = 2;
pub const MAX_PROFILE_BYTES: u64 = 4 * 1024 * 1024;
pub const MAX_BLOCK_BYTES: usize = 2_000_000;
/// Enough retained headers for the largest NU7 difficulty window and MTP context.
pub const HISTORICAL_HEADER_CAPACITY: usize = 102 + 11;
pub const MAINNET_NU6_3_HEIGHT: u32 = 3_428_143;
pub const MAINNET_NU7_HEIGHT: u32 = 3_543_405;
pub const MAINNET_INITIAL_NSM_VALUE_BALANCE: i64 = 36_858_445_520;
pub const MAINNET_NSM_REISSUANCE_HEIGHT: u32 = 8_939_664;

#[derive(Clone, Copy, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum NetworkKind {
    Mainnet,
    ConfiguredRegtest,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum AddressNetwork {
    Mainnet,
    Testnet,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct HistoricalNetwork {
    pub kind: NetworkKind,
    pub address_network: AddressNetwork,
    pub name: String,
    pub magic: String,
    pub zebra_compatible: bool,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Genesis {
    pub block_hash: String,
    pub raw_sha256: String,
    pub raw_hex: String,
    pub empty_sprout_root: String,
    pub empty_sprout_frontier: String,
    pub empty_sapling_root: String,
    pub empty_sapling_frontier: String,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ActivationHeights {
    pub overwinter: Option<u32>,
    pub sapling: Option<u32>,
    pub blossom: Option<u32>,
    pub heartwood: Option<u32>,
    pub canopy: Option<u32>,
    pub nu5: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nu6: Option<u32>,
    #[serde(rename = "nu6_1", default, skip_serializing_if = "Option::is_none")]
    pub nu6_1: Option<u32>,
    #[serde(rename = "nu6_2", default, skip_serializing_if = "Option::is_none")]
    pub nu6_2: Option<u32>,
    #[serde(rename = "nu6_3", default, skip_serializing_if = "Option::is_none")]
    pub nu6_3: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nu7: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nu8: Option<u32>,
}

impl ActivationHeights {
    pub fn ordered(&self) -> [(&'static str, Option<u32>); 12] {
        [
            ("overwinter", self.overwinter),
            ("sapling", self.sapling),
            ("blossom", self.blossom),
            ("heartwood", self.heartwood),
            ("canopy", self.canopy),
            ("nu5", self.nu5),
            ("nu6", self.nu6),
            ("nu6_1", self.nu6_1),
            ("nu6_2", self.nu6_2),
            ("nu6_3", self.nu6_3),
            ("nu7", self.nu7),
            ("nu8", self.nu8),
        ]
    }

    /// NU8 is recognized as deployment metadata but is not implemented by native consensus.
    pub fn unsupported_nu8_at(&self, height: u32) -> bool {
        self.nu8.is_some_and(|activation| height >= activation)
    }

    pub fn era_at(&self, height: u32) -> &'static str {
        let mut era = "sprout";
        for (name, activation) in self.ordered() {
            if activation.is_some_and(|activation| height >= activation) {
                era = name;
            }
        }
        era
    }

    pub fn branch_at(&self, height: u32) -> u32 {
        let mut branch = 0;
        for ((_, activation), id) in self.ordered().into_iter().zip([
            0x5ba8_1b19,
            0x76b8_09bb,
            0x2bb4_0e60,
            0xf5b9_230b,
            0xe9ff_75a6,
            0xc2d6_d0b4,
            0xc8e7_1055,
            0x4dec_4df0,
            0x5437_f330,
            0x37a5_165b,
            0x7719_0ad9,
            0x42e1_3092,
        ]) {
            if activation.is_some_and(|activation| height >= activation) {
                branch = id;
            }
        }
        branch
    }

    pub fn boundary_heights(&self, last_height: u32) -> Vec<u32> {
        let mut heights = vec![0, last_height];
        for (_, activation) in self.ordered() {
            if let Some(height) = activation {
                for adjacent in [height.checked_sub(1), Some(height), height.checked_add(1)]
                    .into_iter()
                    .flatten()
                {
                    if adjacent <= last_height {
                        heights.push(adjacent);
                    }
                }
            }
        }
        heights.sort_unstable();
        heights.dedup();
        heights
    }
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PowParameters {
    pub equihash_n: u32,
    pub equihash_k: u32,
    pub pow_limit: String,
    pub averaging_window: u32,
    pub max_adjust_up: u32,
    pub max_adjust_down: u32,
    pub pre_blossom_spacing: u32,
    pub post_blossom_spacing: u32,
    pub no_retargeting: bool,
    pub min_difficulty_after_parent_height: Option<u32>,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Nu7Parameters {
    pub initial_nsm_value_balance: i64,
    pub nsm_reissuance_height: u32,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Founder {
    pub address: String,
    pub script_pub_key: String,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FundingRecipient {
    Transparent {
        encoded: String,
        #[serde(rename = "scriptPubKey")]
        script_pub_key: String,
    },
    Sapling {
        encoded: String,
        #[serde(rename = "scriptPubKey")]
        script_pub_key: String,
    },
    Deferred,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct FundingStream {
    pub id: u32,
    pub start_height: u32,
    pub end_height: u32,
    pub numerator: u32,
    pub denominator: u32,
    pub recipients: Vec<FundingRecipient>,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct LockboxDisbursement {
    pub address: String,
    pub script_pub_key: String,
    pub value: i64,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SubsidyParameters {
    pub max_money: i64,
    pub max_subsidy: i64,
    pub slow_start_interval: u32,
    pub pre_blossom_halving_interval: u32,
    pub post_blossom_halving_interval: u32,
    pub coinbase_maturity: u32,
    pub coinbase_must_be_shielded: bool,
    pub founders: Vec<Founder>,
    pub funding_period_length: u32,
    pub funding_streams: Vec<FundingStream>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lockbox_disbursements: Vec<LockboxDisbursement>,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct SproutBalanceCheckpoint {
    pub height: u32,
    pub block_hash: String,
    pub value: i64,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct HistoricalExceptions {
    pub local_future_seconds: u32,
    pub mtp_future_first_height: Option<u32>,
    pub mtp_future_seconds: u32,
    pub zip209_enabled: bool,
    pub sprout_balance_checkpoint: Option<SproutBalanceCheckpoint>,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Consensus {
    pub genesis: Genesis,
    pub activations: ActivationHeights,
    pub pow: PowParameters,
    pub subsidy: SubsidyParameters,
    pub exceptions: HistoricalExceptions,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub orchard_restriction_start: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub nu7: Option<Nu7Parameters>,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct HistoricalSource {
    pub role: String,
    pub revision: String,
    pub archive_sha256: String,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ParameterFile {
    pub name: String,
    pub sha256: String,
    pub bytes: u64,
    pub role: String,
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct HistoricalProfile {
    pub schema_version: u32,
    pub profile_id: String,
    pub network: HistoricalNetwork,
    pub consensus: Consensus,
    pub sources: Vec<HistoricalSource>,
    pub parameters: Vec<ParameterFile>,
}

pub struct LoadedProfile {
    pub document: HistoricalProfile,
    pub sha256: String,
    pub raw: Vec<u8>,
    pub genesis_raw: Vec<u8>,
}

impl LoadedProfile {
    pub fn load(path: &Path) -> Result<Self> {
        ensure!(fs::metadata(path)?.len() <= MAX_PROFILE_BYTES, "historical profile exceeds operational size limit");
        let raw = fs::read(path).with_context(|| format!("reading profile {}", path.display()))?;
        ensure!(raw.len() as u64 <= MAX_PROFILE_BYTES, "historical profile grew beyond operational size limit");
        let document: HistoricalProfile = serde_json::from_slice(&raw).context("decoding historical profile")?;
        document.validate()?;
        let genesis_raw = hex::decode(&document.consensus.genesis.raw_hex).context("decoding genesis bytes")?;
        ensure!(hex::encode(Sha256::digest(&genesis_raw)) == document.consensus.genesis.raw_sha256,
            "configured raw genesis SHA-256 does not match original bytes");
        Ok(Self { document, sha256: hex::encode(Sha256::digest(&raw)), raw, genesis_raw })
    }
}

impl HistoricalProfile {
    /// Transport/configuration checks, not candidate block acceptance.
    pub fn validate(&self) -> Result<()> {
        ensure!(self.schema_version == HISTORICAL_PROFILE_SCHEMA_VERSION, "unsupported historical profile schema");
        ensure!(!self.profile_id.is_empty() && self.profile_id.len() <= 128
            && self.profile_id.bytes().all(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit() || matches!(byte, b'-' | b'_')),
            "invalid historical profile identity");
        ensure!(!self.network.name.is_empty(), "network name is empty");
        validate_hex(&self.network.magic, Some(4), "network magic")?;
        let genesis = &self.consensus.genesis;
        for (name, value) in [
            ("genesis hash", &genesis.block_hash), ("genesis raw SHA-256", &genesis.raw_sha256),
            ("empty Sprout root", &genesis.empty_sprout_root), ("empty Sapling root", &genesis.empty_sapling_root),
        ] { validate_hex(value, Some(32), name)?; }
        validate_hex(&genesis.raw_hex, None, "genesis bytes")?;
        ensure!(!genesis.raw_hex.is_empty() && genesis.raw_hex.len() / 2 <= MAX_BLOCK_BYTES, "genesis size outside block domain");
        for (name, frontier) in [("empty Sprout frontier", &genesis.empty_sprout_frontier),
            ("empty Sapling frontier", &genesis.empty_sapling_frontier)] {
            validate_hex(frontier, None, name)?;
            ensure!(frontier == "000000", "{name} must be the canonical empty CDataStream tree");
        }
        let mut previous = 0;
        let mut disabled = false;
        for (name, height) in self.consensus.activations.ordered() {
            match height {
                None => disabled = true,
                Some(height) => {
                    ensure!(!disabled && height > previous, "{name} activation is out of order or simultaneous");
                    previous = height;
                }
            }
        }
        ensure!(self.consensus.activations.canopy.is_some(), "historical deployment omits a required pre-NU5 activation");
        ensure!(self.consensus.activations.nu5.is_some() == self.consensus.activations.nu6.is_some(),
            "historical NU5 deployment requires an explicit later NU6 boundary");
        if self.network.kind == NetworkKind::Mainnet {
            ensure!(self.consensus.activations.nu6_1.is_some()
                && self.consensus.activations.nu6_2.is_some()
                && self.consensus.activations.nu6_3.is_some()
                && self.consensus.activations.nu7.is_some(),
                "Mainnet profile must explicitly schedule published later activations");
            ensure!(self.consensus.activations.nu6_3 == Some(MAINNET_NU6_3_HEIGHT),
                "Mainnet profile NU6.3 activation differs from published height");
            ensure!(self.consensus.activations.nu7 == Some(MAINNET_NU7_HEIGHT),
                "Mainnet profile NU7 activation differs from published height");
        }
        if let Some(start) = self.consensus.orchard_restriction_start {
            let nu6_1 = self.consensus.activations.nu6_1
                .context("Orchard restriction requires a scheduled NU6.1 activation")?;
            ensure!(start >= nu6_1, "Orchard restriction starts before NU6.1");
            ensure!(self.consensus.activations.nu6_2.is_none_or(|nu6_2| start < nu6_2),
                "Orchard restriction is not below NU6.2");
        }
        let pow = &self.consensus.pow;
        ensure!(matches!((pow.equihash_n, pow.equihash_k), (48, 5) | (200, 9)), "unsupported Equihash parameter domain");
        ensure!(pow.averaging_window == 17, "historical backend requires the source averaging window17");
        ensure!(pow.pre_blossom_spacing == 150 && pow.post_blossom_spacing == 75,
            "historical backends require source150/75-second spacing");
        ensure!(pow.max_adjust_up < 100 && pow.max_adjust_down <= 1000, "invalid difficulty adjustment bounds");
        validate_hex(&pow.pow_limit, Some(32), "PoW limit")?;
        let mut limit = [0u8; 32];
        hex::decode_to_slice(&pow.pow_limit, &mut limit)?;
        ensure!(limit.iter().any(|byte| *byte != 0), "zero PoW limit");
        let mut carry = 0u64;
        for byte in limit.into_iter().rev() {
            let product = u64::from(byte) * u64::from(pow.averaging_window) + carry;
            carry = product >> 8;
        }
        ensure!(carry == 0, "PoW averaging sum can overflow the source uint256 domain");
        let subsidy = &self.consensus.subsidy;
        ensure!(subsidy.max_money == 2_100_000_000_000_000 && subsidy.max_subsidy == 1_250_000_000,
            "unsupported source monetary constants");
        if let Some(parameters) = &self.consensus.nu7 {
            let activation = self
                .consensus
                .activations
                .nu7
                .context("NU7 NSM parameters require a scheduled activation")?;
            ensure!(activation > 1 && activation % 3 == 0, "NU7 activation height is outside the supported domain");
            ensure!(
                self.consensus.activations.blossom.is_some_and(|blossom| blossom < activation),
                "NU7 activation must follow Blossom"
            );
            ensure!(
                (0..=subsidy.max_money).contains(&parameters.initial_nsm_value_balance),
                "NU7 initial NSM value balance is outside the monetary domain"
            );
            ensure!(
                parameters.nsm_reissuance_height >= activation
                    && parameters.nsm_reissuance_height < 500_000_000,
                "NU7 NSM reissuance height is outside the supported domain"
            );
            let post_nu7_halving_interval = i64::from(subsidy.post_blossom_halving_interval)
                .checked_mul(3)
                .context("NU7 post-Blossom halving interval overflows")?;
            ensure!(post_nu7_halving_interval > 0, "zero NU7 post-Blossom halving interval");
            let fraction_numerator = 6_931_680_000i64 / post_nu7_halving_interval;
            ensure!(
                (1..=10_000_000_000).contains(&fraction_numerator),
                "NU7 NSM fraction numerator is outside the positive bounded domain"
            );
        }
        ensure!(subsidy.lockbox_disbursements.is_empty() || self.consensus.activations.nu6_1.is_some(),
            "lockbox disbursements require a scheduled NU6.1 activation");
        let lockbox_total = subsidy.lockbox_disbursements.iter().try_fold(0i64, |total, disbursement| {
            ensure!(!disbursement.address.is_empty(), "lockbox disbursement address missing");
            validate_hex(&disbursement.script_pub_key, None, "lockbox disbursement script")?;
            ensure!(!disbursement.script_pub_key.is_empty(), "lockbox disbursement script is empty");
            ensure!(disbursement.value >= 0, "lockbox disbursement value is negative");
            total.checked_add(disbursement.value).context("lockbox disbursement total overflows")
        })?;
        ensure!((0..=subsidy.max_money).contains(&lockbox_total),
            "lockbox disbursement total is outside the monetary domain");
        ensure!(subsidy.coinbase_maturity == 100, "unsupported source coinbase maturity");
        ensure!(subsidy.slow_start_interval == 0 || subsidy.slow_start_interval >= 2,
            "invalid slow-start interval");
        ensure!(subsidy.pre_blossom_halving_interval > 0 && subsidy.post_blossom_halving_interval > 0,
            "zero halving interval");
        ensure!(subsidy.founders.len() <= 256 && subsidy.funding_streams.len() <= 32, "oversized reward tables");
        for founder in &subsidy.founders {
            ensure!(!founder.address.is_empty(), "founders address missing");
            validate_hex(&founder.script_pub_key, None, "founders script")?;
            ensure!(!founder.script_pub_key.is_empty(), "founders script is empty");
        }
        let mut groups = BTreeMap::<(u32, u32), Vec<&FundingStream>>::new();
        for stream in &subsidy.funding_streams {
            ensure!(stream.id <= 3, "unsupported funding stream ID");
            ensure!(stream.start_height < stream.end_height && stream.denominator == 100,
                "invalid funding stream range or denominator");
            ensure!(self.consensus.activations.canopy.is_some_and(|height| stream.start_height >= height),
                "funding stream starts before Canopy");
            groups.entry((stream.start_height, stream.end_height)).or_default().push(stream);
        }
        if !groups.is_empty() {
            ensure!(subsidy.funding_period_length > 0, "empty funding schedule");
        }
        let unscaled_first_halving = i64::from(subsidy.pre_blossom_halving_interval)
            + i64::from(subsidy.slow_start_interval / 2);
        let blossom_height = i64::from(self.consensus.activations.blossom
            .expect("ordered Canopy activation requires Blossom"));
        let first_halving_before_nu7 = if unscaled_first_halving > blossom_height {
            (unscaled_first_halving - blossom_height) * 2 + blossom_height
        } else {
            unscaled_first_halving
        };
        let nu7_activation = self.consensus.activations.nu7;
        let first_halving = match nu7_activation.filter(|nu7| first_halving_before_nu7 > i64::from(*nu7)) {
            Some(nu7) => {
                let nu7 = i64::from(nu7);
                (first_halving_before_nu7 - nu7) * 3 + nu7
            }
            None => first_halving_before_nu7,
        };
        let funding_address_period = |height: u32| {
            let height = i64::from(height);
            let post_blossom_interval = i64::from(subsidy.post_blossom_halving_interval);
            let period_length = i64::from(subsidy.funding_period_length);
            if let Some(nu7) = nu7_activation.filter(|nu7| height >= i64::from(*nu7)) {
                let nu7 = i64::from(nu7);
                (3 * (nu7 - first_halving + post_blossom_interval) + height - nu7)
                    .div_euclid(3 * period_length)
            } else {
                (height - first_halving + post_blossom_interval).div_euclid(period_length)
            }
        };
        let nu6 = self.consensus.activations.nu6;
        let nu6_1 = self.consensus.activations.nu6_1;
        let mut previous_end = None;
        for ((start, end), streams) in groups {
            if let Some(previous_end) = previous_end {
                ensure!(previous_end <= start, "funding stream groups overlap");
            }
            previous_end = Some(end);
            // Zebra selects configured funding by range, which need not end at an upgrade.
            let old_group = nu6.is_none_or(|height| start < height);
            ensure!(old_group || nu6 == Some(start) || nu6_1 == Some(start),
                "post-Canopy funding group must begin at NU6 or NU6.1");
            let expected: &[(u32, u32)] = if old_group {
                &[(0, 7), (1, 5), (2, 8)]
            } else {
                &[(2, 8), (3, 12)]
            };
            ensure!(streams.len() == expected.len(), "incomplete funding stream group");
            let mut ids = [false; 4];
            for stream in streams {
                ensure!(!ids[stream.id as usize], "duplicate funding stream ID in group");
                ids[stream.id as usize] = true;
                let expected_numerator = expected.iter().find_map(|(id, numerator)|
                    (*id == stream.id).then_some(*numerator));
                ensure!(expected_numerator == Some(stream.numerator),
                    "unsupported funding stream rate");
                if stream.id == 3 {
                    ensure!(!old_group && stream.recipients.len() == 1
                        && matches!(stream.recipients.first(), Some(FundingRecipient::Deferred)),
                        "deferred funding stream must be its singleton NU6 or NU6.1 destination");
                    continue;
                }
                let periods = funding_address_period(end - 1) - funding_address_period(start) + 1;
                ensure!(periods > 0 && stream.recipients.len() >= periods as usize,
                    "funding recipient table does not cover its stream range");
                for recipient in &stream.recipients {
                    match recipient {
                        FundingRecipient::Transparent { encoded, script_pub_key } => {
                            ensure!(!encoded.is_empty(), "funding recipient address missing");
                            validate_hex(script_pub_key, None, "funding recipient")?;
                            ensure!(!script_pub_key.is_empty(), "empty funding recipient");
                        }
                        FundingRecipient::Sapling { encoded, script_pub_key } => {
                            ensure!(!encoded.is_empty(), "funding recipient address missing");
                            validate_hex(script_pub_key, Some(43), "funding recipient")?;
                        }
                        FundingRecipient::Deferred => bail!("deferred recipient belongs only in its singleton stream"),
                    }
                }
            }
            for (id, _) in expected {
                ensure!(ids[*id as usize], "funding stream group lacks required receiver");
            }
        }
        let exceptions = &self.consensus.exceptions;
        ensure!(exceptions.local_future_seconds == 7200 && exceptions.mtp_future_seconds == 5400,
            "unsupported source future-time constants");
        if let Some(checkpoint) = &exceptions.sprout_balance_checkpoint {
            validate_hex(&checkpoint.block_hash, Some(32), "Sprout balance checkpoint hash")?;
            ensure!((0..=subsidy.max_money).contains(&checkpoint.value), "Sprout balance checkpoint out of range");
        }
        if self.network.kind == NetworkKind::Mainnet {
            ensure!(self.network.address_network == AddressNetwork::Mainnet && self.network.zebra_compatible,
                "Mainnet identity must retain Mainnet address and full-PoW reference routing");
            ensure!((pow.equihash_n, pow.equihash_k) == (200, 9), "Mainnet Equihash parameters changed");
            if let Some(nu7) = self.consensus.nu7.as_ref() {
                ensure!(
                    nu7.initial_nsm_value_balance == MAINNET_INITIAL_NSM_VALUE_BALANCE
                        && nu7.nsm_reissuance_height == MAINNET_NSM_REISSUANCE_HEIGHT,
                    "Mainnet NU7 NSM parameters differ from Zebra"
                );
            }
        }
        let mut roles = std::collections::BTreeSet::new();
        for source in &self.sources {
            ensure!(roles.insert(source.role.as_str()), "duplicate source role");
            validate_hex(&source.revision, Some(20), "source revision")?;
            validate_hex(&source.archive_sha256, Some(32), "source archive SHA-256")?;
        }
        ensure!(self.sources.len() == 3, "historical profile must bind exactly its three source archives");
        for (role, pin, archive) in [
            ("phgr", LEGACY_PIN, "715b82587097c760fb0d491bfe3e1f4717215ceadabe7598807d44fc9081119f"),
            ("historical", ERA_PIN, "f821bdd35612b030c977798cbd13038cc6972eca925d9a66b979f0eb6993ca54"),
            ("canopy", ZEBRA_PIN, "2735cb6ea8c1118cfb96ae29498aa22872f0a04f80bf8dfcc8abc403ec8b93a3"),
        ] {
            ensure!(self.sources.iter().any(|source| source.role == role && source.revision == pin && source.archive_sha256 == archive),
                "missing original pinned {role} source archive");
        }
        let mut names = std::collections::BTreeSet::new();
        for parameter in &self.parameters {
            ensure!(names.insert(parameter.name.as_str()) && !parameter.name.is_empty()
                && Path::new(&parameter.name).components().count() == 1
                && matches!(Path::new(&parameter.name).components().next(), Some(Component::Normal(_))),
                "invalid or duplicate parameter file name");
            validate_hex(&parameter.sha256, Some(32), "parameter SHA-256")?;
            ensure!(parameter.bytes > 0 && !parameter.role.is_empty(), "parameter declaration incomplete");
        }
        ensure!(self.parameters.len() == 5, "historical profile must bind exactly the five original public parameter files");
        for (name, hash, bytes) in [
            ("sprout-verifying.key", "4bd498dae0aacfd8e98dc306338d017d9c08dd0918ead18172bd0aec2fc5df82", 1449_u64),
            ("sprout-proving.key", "8bc20a7f013b2b58970cddd2e7ea028975c88ae7ceb9259a5344a16bc2c0eef7", 910173851),
            ("sapling-spend.params", "8e48ffd23abb3a5fd9c5589204f32d9c31285a04b78096ba40a79b75677efc13", 47958396),
            ("sapling-output.params", "2f0ebbcbb9bb0bcffe95a397e7eba89c29eb4dde6191c339db88570e3f3fb0e4", 3592860),
            ("sprout-groth16.params", "b685d700c60328498fbde589c8c7c484c722b788b265b72af448a5bf0ee55b50", 725523612),
        ] {
            ensure!(self.parameters.iter().any(|parameter| parameter.name == name && parameter.sha256 == hash && parameter.bytes == bytes),
                "parameter {name} does not bind its original public bytes");
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Deserialize, Serialize, Eq, PartialEq)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PrefixEntry {
    pub height: u32,
    pub block_hash: String,
    pub raw_sha256: String,
    pub path: String,
}

pub fn resolve_corpus_path(root: &Path, relative: &str) -> Result<PathBuf> {
    ensure!(!relative.is_empty() && Path::new(relative).components().all(|part| matches!(part, Component::Normal(_))),
        "historical input path escapes corpus");
    let root = root.canonicalize().context("resolving corpus root")?;
    let path = root.join(relative).canonicalize().with_context(|| format!("resolving corpus input {relative}"))?;
    ensure!(path.starts_with(&root) && path.is_file(), "historical input path escapes corpus or is not a regular file");
    Ok(path)
}

pub fn validate_hex(value: &str, bytes: Option<usize>, name: &str) -> Result<()> {
    ensure!(value.len() % 2 == 0 && bytes.is_none_or(|bytes| value.len() == bytes * 2)
        && value.bytes().all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)),
        "{name} must have canonical lowercase hexadecimal encoding");
    Ok(())
}

#[cfg(test)]
mod deployment_tests {
    use super::*;

    #[test]
    fn nu8_is_optional_ordered_metadata_and_an_unsupported_boundary() {
        let source = include_str!("../../../profiles/zcash-historical-mainnet-v2.json");
        let profile: HistoricalProfile = serde_json::from_str(source).unwrap();
        let serialized = serde_json::to_value(&profile).unwrap();
        assert!(serialized["consensus"]["activations"].get("nu8").is_none());
        let mut null = serialized.clone();
        null["consensus"]["activations"]["nu8"] = serde_json::Value::Null;
        let mut profile: HistoricalProfile = serde_json::from_value(null).unwrap();
        assert_eq!(serde_json::to_value(&profile).unwrap(), serialized);
        assert!(!profile.consensus.activations.unsupported_nu8_at(u32::MAX));

        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("profile.json");
        let nu7 = profile.consensus.activations.nu7.unwrap();
        profile.consensus.activations.nu8 = Some(nu7 + 2);
        std::fs::write(&path, serde_json::to_vec(&profile).unwrap()).unwrap();
        let loaded = LoadedProfile::load(&path).unwrap();
        let activations = &loaded.document.consensus.activations;
        assert_eq!(activations.era_at(nu7 + 1), "nu7");
        assert!(!activations.unsupported_nu8_at(nu7 + 1));
        assert_eq!(activations.era_at(nu7 + 2), "nu8");
        assert_eq!(activations.branch_at(nu7 + 2), 0x42e1_3092);
        assert!(activations.unsupported_nu8_at(nu7 + 2));
        for predecessor in [None, Some(nu7 + 2), Some(nu7 + 3)] {
            profile.consensus.activations.nu7 = predecessor;
            std::fs::write(&path, serde_json::to_vec(&profile).unwrap()).unwrap();
            let error = LoadedProfile::load(&path).err().unwrap().to_string();
            assert!(error.contains("nu8 activation is out of order"), "{error}");
        }
    }

    #[test]
    fn a_supported_network_rejects_simultaneous_or_missing_activation() {
        let mut profile: HistoricalProfile =
            serde_json::from_str(include_str!("../../../profiles/zcash-historical-mainnet-v2.json"))
                .expect("checked-in Mainnet deployment");
        profile.validate().expect("ordered Mainnet deployment");
        assert!(
            profile.consensus.nu7.is_none(),
            "the original Mainnet profile deliberately ends at its scheduled NU7 boundary"
        );

        let original = profile.consensus.activations.sapling;
        profile.consensus.activations.sapling = profile.consensus.activations.overwinter;
        let error = profile.validate().expect_err("simultaneous Sapling and Overwinter");
        assert!(error.to_string().contains("simultaneous"));

        profile.consensus.activations.sapling = original;
        profile.consensus.activations.canopy = None;
        profile.consensus.activations.nu5 = None;
        profile.consensus.activations.nu6 = None;
        profile.consensus.activations.nu6_1 = None;
        profile.consensus.activations.nu6_2 = None;
        profile.consensus.activations.nu6_3 = None;
        profile.consensus.activations.nu7 = None;
        let error = profile.validate().expect_err("missing Canopy");
        assert!(error.to_string().contains("omits a required pre-NU5 activation"));

        let mut profile: HistoricalProfile =
            serde_json::from_str(include_str!("../../../profiles/zcash-historical-mainnet-v2.json"))
                .expect("checked-in Mainnet deployment");
        assert_eq!(profile.consensus.activations.era_at(MAINNET_NU6_3_HEIGHT), "nu6_3");
        assert_eq!(profile.consensus.activations.branch_at(MAINNET_NU6_3_HEIGHT), 0x37a5_165b);
        assert_eq!(profile.consensus.activations.era_at(MAINNET_NU7_HEIGHT), "nu7");
        assert_eq!(profile.consensus.activations.branch_at(MAINNET_NU7_HEIGHT), 0x7719_0ad9);
        profile.consensus.activations.nu6_3 = Some(MAINNET_NU6_3_HEIGHT - 1);
        let error = profile.validate().expect_err("wrong Mainnet NU6.3 height");
        assert!(error.to_string().contains("NU6.3 activation differs"));

        let mut profile: HistoricalProfile =
            serde_json::from_str(include_str!("../../../profiles/zcash-historical-mainnet-v2.json"))
                .expect("checked-in Mainnet deployment");
        profile.consensus.activations.nu7 = Some(MAINNET_NU7_HEIGHT - 1);
        let error = profile.validate().expect_err("wrong Mainnet NU7 height");
        assert!(error.to_string().contains("NU7 activation differs"));

        let mut profile: HistoricalProfile =
            serde_json::from_str(include_str!("../../../profiles/zcash-historical-mainnet-v2.json"))
                .expect("checked-in Mainnet deployment");
        profile.network.kind = NetworkKind::ConfiguredRegtest;
        profile.consensus.activations.nu6_3 = None;
        profile.consensus.activations.nu7 = None;
        profile.consensus.nu7 = None;
        profile.validate().expect("custom omitted NU6.3 and NU7 are unscheduled");
        let mut encoded = serde_json::to_value(&profile).expect("configured profile encodes");
        encoded["consensus"]["activations"]["nu6_3"] = serde_json::Value::Null;
        encoded["consensus"]["activations"]["nu7"] = serde_json::Value::Null;
        let mut profile: HistoricalProfile =
            serde_json::from_value(encoded).expect("custom null NU6.3 and NU7 decode");
        profile.validate().expect("custom null NU6.3 and NU7 are unscheduled");

        profile.consensus.activations.nu6_3 = Some(MAINNET_NU6_3_HEIGHT);
        profile.consensus.activations.nu7 = Some(MAINNET_NU7_HEIGHT);
        profile.validate().expect("configured NU7 schedule follows NU6.3");
        profile.consensus.activations.nu7 = Some(MAINNET_NU6_3_HEIGHT);
        let error = profile.validate().expect_err("NU7 cannot precede or equal NU6.3");
        assert!(error.to_string().contains("nu7 activation is out of order"));

        let mut profile: HistoricalProfile =
            serde_json::from_str(include_str!("../../../profiles/zcash-historical-mainnet-nu7.json"))
                .expect("checked-in Mainnet deployment");
        profile.consensus.nu7.as_mut().expect("Mainnet NU7 parameters").initial_nsm_value_balance = -1;
        let error = profile.validate().expect_err("negative NU7 reserve");
        assert!(error.to_string().contains("NSM value balance"));

        let mut profile: HistoricalProfile =
            serde_json::from_str(include_str!("../../../profiles/zcash-historical-mainnet-nu7.json"))
                .expect("checked-in Mainnet deployment");
        let activation = profile.consensus.activations.nu7.expect("Mainnet NU7 activation");
        profile.consensus.nu7.as_mut().expect("Mainnet NU7 parameters").nsm_reissuance_height = activation - 1;
        let error = profile.validate().expect_err("early NU7 reissuance");
        assert!(error.to_string().contains("reissuance"));

        let mut profile: HistoricalProfile =
            serde_json::from_str(include_str!("../../../profiles/zcash-historical-mainnet-nu7.json"))
                .expect("checked-in Mainnet deployment");
        profile.consensus.subsidy.post_blossom_halving_interval = 3_000_000_000;
        let error = profile.validate().expect_err("zero NU7 fraction numerator");
        assert!(error.to_string().contains("fraction numerator"));
    }
}
