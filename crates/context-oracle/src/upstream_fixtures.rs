//! Genuine contextual accounting-fixture generation through Zebra's public RPC builder.
//!
//! These fixtures retain the original factory bytes and lossless accounting
//! projection. They demonstrate real builder/prover output, but this exporter
//! deliberately does not label parsing or an isolated accounting helper call as
//! full-consensus authentication.

use std::{
    io::Cursor as IoCursor,
    path::Path,
    sync::{Arc, LazyLock},
};

use anyhow::{anyhow, bail, Context, Result};
use serde::Serialize;
use sha2::{Digest, Sha256};
use zebra_chain::{
    amount::{Amount, NonNegative},
    block::{Block, Header, Height},
    parameters::{
        subsidy::{block_subsidy, miner_fees_are_valid, subsidy_is_valid},
        Network, NetworkUpgrade,
    },
    serialization::ZcashDeserialize,
    transaction::Transaction,
};
use zebra_rpc::{
    client::TransactionTemplate,
    config::mining::{default_miner_address, MinerAddressType},
    MinerParams,
};

const UPSTREAM_REVISION: &str = "534549fe6b4c851b4785515fd03380cbea9e1a23";

#[derive(Serialize)]
struct FixtureDocument {
    schema_version: u32,
    generator: Generator,
    fixtures: Vec<Fixture>,
}

#[derive(Serialize)]
struct Generator {
    entry_point: &'static str,
    upstream_repository: &'static str,
    upstream_revision: &'static str,
    source_root: String,
    proof_material: &'static str,
    full_consensus_authenticated: bool,
}

#[derive(Serialize)]
struct Fixture {
    id: &'static str,
    network: u8,
    height: u32,
    fees: i64,
    subsidy: i64,
    deferred: i64,
    transaction_hex: String,
    transaction_sha256: String,
    version: u8,
    transparent_outputs: Vec<i64>,
    sapling_balance: i64,
    orchard_balance: i64,
    ironwood_balance: i64,
    accounting_payload_hex: String,
    builder_inputs: BuilderInputs,
    zebra_transaction_id: String,
    proof_material: &'static str,
    full_consensus_authenticated: bool,
}

#[derive(Serialize)]
struct BuilderInputs {
    factory: &'static str,
    address_type: &'static str,
    gross_fees: i64,
    parent_nsm_value_balance: Option<i64>,
    network: &'static str,
    height: u32,
}

#[derive(Clone, Copy)]
enum AddressKind {
    Sapling,
    Unified,
    Transparent,
}

impl AddressKind {
    fn miner_type(self) -> MinerAddressType {
        match self {
            Self::Sapling => MinerAddressType::Sapling,
            Self::Unified => MinerAddressType::Unified,
            Self::Transparent => MinerAddressType::Transparent,
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Sapling => "sapling",
            Self::Unified => "unified",
            Self::Transparent => "transparent",
        }
    }
}

struct FixtureSpec {
    id: &'static str,
    height: Height,
    address: AddressKind,
    fees: i64,
}

/// Generate the independent fixtures and serialize the exact agreed schema.
pub(super) fn export(root: &Path) -> Result<Vec<u8>> {
    if !root.is_dir() {
        bail!(
            "fixture resource root {} is not a directory",
            root.display()
        );
    }

    let network = Network::Mainnet;
    let specs = [
        FixtureSpec {
            id: "mainnet-canopy-sapling",
            height: activation_height(&network, NetworkUpgrade::Canopy)?,
            address: AddressKind::Sapling,
            fees: 0,
        },
        FixtureSpec {
            id: "mainnet-nu5-orchard",
            height: activation_height(&network, NetworkUpgrade::Nu5)?,
            address: AddressKind::Unified,
            fees: 0,
        },
        FixtureSpec {
            id: "mainnet-nu6_1-deferred-disbursement",
            height: activation_height(&network, NetworkUpgrade::Nu6_1)?,
            address: AddressKind::Transparent,
            fees: 0,
        },
        FixtureSpec {
            id: "mainnet-nu6_3-ironwood",
            height: activation_height(&network, NetworkUpgrade::Nu6_3)?,
            address: AddressKind::Unified,
            fees: 0,
        },
        FixtureSpec {
            id: "mainnet-nu6_3-absent-ironwood",
            height: activation_height(&network, NetworkUpgrade::Nu6_3)?,
            address: AddressKind::Transparent,
            fees: 0,
        },
        FixtureSpec {
            id: "mainnet-nu7-aggregate-fee-contribution",
            height: activation_height(&network, NetworkUpgrade::Nu7)?,
            address: AddressKind::Transparent,
            fees: 1_001,
        },
    ];
    let fixtures = specs
        .iter()
        .map(|spec| generate_fixture(&network, spec))
        .collect::<Result<Vec<_>>>()?;
    let document = FixtureDocument {
        schema_version: 1,
        generator: Generator {
            entry_point: "zebra_rpc::client::TransactionTemplate::<NegativeOrZero>::new_coinbase",
            upstream_repository: "https://github.com/ZcashFoundation/zebra",
            upstream_revision: UPSTREAM_REVISION,
            source_root: root.display().to_string(),
            proof_material: "real Zebra RPC coinbase builder and bundled provers",
            full_consensus_authenticated: false,
        },
        fixtures,
    };
    serde_json::to_vec_pretty(&document).context("serializing contextual genuine fixture export")
}

fn activation_height(network: &Network, upgrade: NetworkUpgrade) -> Result<Height> {
    upgrade
        .activation_height(network)
        .ok_or_else(|| anyhow!("{upgrade:?} is not configured on the fixture network"))
}

fn generate_fixture(network: &Network, spec: &FixtureSpec) -> Result<Fixture> {
    let miner_params = miner_params(network, spec.address)?;
    let fees = Amount::<NonNegative>::try_from(spec.fees)
        .map_err(|error| anyhow!("invalid fixture gross fees: {error}"))?;
    let template = TransactionTemplate::new_coinbase(network, spec.height, &miner_params, fees)
        .with_context(|| format!("building {} through Zebra RPC", spec.id))?;
    let serialized: &[u8] = template.data().as_ref();
    let bytes = serialized.to_vec();
    let transaction = parse_complete_transaction(&bytes)
        .with_context(|| format!("parsing original factory transaction for {}", spec.id))?;
    if transaction.hash() != template.hash() {
        bail!(
            "factory transaction hash changed during parsing for {}",
            spec.id
        );
    }
    if transaction.version() < 4 {
        bail!(
            "factory produced pre-contextual transaction version for {}",
            spec.id
        );
    }

    let subsidy = block_subsidy(spec.height, network)
        .with_context(|| format!("deriving subsidy for {}", spec.id))?;
    let block = Block {
        header: fixture_header()?,
        transactions: vec![Arc::new(transaction)],
    };
    if block.coinbase_height() != Some(spec.height) {
        bail!("factory coinbase height changed for {}", spec.id);
    }
    let deferred = subsidy_is_valid(&block, network, subsidy)
        .with_context(|| format!("deriving deferred change for {}", spec.id))?;
    let transaction = block
        .transactions
        .first()
        .ok_or_else(|| anyhow!("constructed fixture block has no coinbase"))?;
    let transparent_outputs = transaction
        .outputs()
        .into_iter()
        .map(|output| output.value().zatoshis())
        .collect::<Vec<_>>();
    let sapling_balance = transaction
        .sapling_value_balance()
        .sapling_amount()
        .zatoshis();
    let orchard_balance = transaction
        .orchard_value_balance()
        .orchard_amount()
        .zatoshis();
    let ironwood_balance = transaction
        .ironwood_value_balance()
        .ironwood_amount()
        .zatoshis();

    miner_fees_are_valid(transaction, spec.height, fees, subsidy, deferred, network)
        .with_context(|| format!("checking original factory accounting for {}", spec.id))?;
    let payload = accounting_payload(
        0,
        spec.height.0,
        fees.zatoshis(),
        subsidy.zatoshis(),
        deferred.value().zatoshis(),
        &transparent_outputs,
        sapling_balance,
        orchard_balance,
        ironwood_balance,
    )?;

    Ok(Fixture {
        id: spec.id,
        network: 0,
        height: spec.height.0,
        fees: fees.zatoshis(),
        subsidy: subsidy.zatoshis(),
        deferred: deferred.value().zatoshis(),
        transaction_hex: hex::encode(&bytes),
        transaction_sha256: hex::encode(Sha256::digest(&bytes)),
        version: u8::try_from(transaction.version())
            .map_err(|_| anyhow!("factory transaction version does not fit u8"))?,
        transparent_outputs,
        sapling_balance,
        orchard_balance,
        ironwood_balance,
        accounting_payload_hex: hex::encode(payload),
        builder_inputs: BuilderInputs {
            factory: "TransactionTemplate::new_coinbase",
            address_type: spec.address.label(),
            gross_fees: fees.zatoshis(),
            parent_nsm_value_balance: None,
            network: "mainnet",
            height: spec.height.0,
        },
        zebra_transaction_id: hex::encode(transaction.hash().0),
        proof_material: "real Zebra RPC coinbase builder and bundled provers",
        full_consensus_authenticated: false,
    })
}

fn miner_params(network: &Network, address_kind: AddressKind) -> Result<MinerParams> {
    let address_type = address_kind.miner_type();
    let encoded = default_miner_address(network.kind(), &address_type);
    let address = zcash_keys::address::Address::decode(network, encoded).ok_or_else(|| {
        anyhow!(
            "default {} miner address did not decode",
            address_kind.label()
        )
    })?;
    Ok(MinerParams::from(address))
}

fn parse_complete_transaction(bytes: &[u8]) -> Result<Transaction> {
    let mut cursor = IoCursor::new(bytes);
    let transaction =
        Transaction::zcash_deserialize(&mut cursor).context("Zebra transaction deserialization")?;
    if usize::try_from(cursor.position()).ok() != Some(bytes.len()) {
        bail!("Zebra transaction parser left trailing factory bytes");
    }
    Ok(transaction)
}

fn fixture_header() -> Result<Arc<Header>> {
    static HEADER: LazyLock<std::result::Result<Arc<Header>, String>> = LazyLock::new(|| {
        let source = include_str!("../../../fixtures/upstream/mainnet-000000.hex");
        let bytes = hex::decode(source.split_whitespace().collect::<String>())
            .map_err(|error| format!("decoding fixture header block: {error}"))?;
        let block = Block::zcash_deserialize(&bytes[..])
            .map_err(|error| format!("parsing fixture header block: {error}"))?;
        Ok(block.header)
    });
    HEADER
        .as_ref()
        .map(Arc::clone)
        .map_err(|error| anyhow!("{error}"))
}

#[allow(clippy::too_many_arguments)]
fn accounting_payload(
    network: u8,
    height: u32,
    fees: i64,
    subsidy: i64,
    deferred: i64,
    transparent_outputs: &[i64],
    sapling: i64,
    orchard: i64,
    ironwood: i64,
) -> Result<Vec<u8>> {
    let count = u32::try_from(transparent_outputs.len())
        .map_err(|_| anyhow!("too many transparent outputs for contextual accounting payload"))?;
    let capacity = 1usize
        .checked_add(4)
        .and_then(|value| value.checked_add(8 * 3))
        .and_then(|value| value.checked_add(4))
        .and_then(|value| value.checked_add(transparent_outputs.len().checked_mul(8)?))
        .and_then(|value| value.checked_add(8 * 3))
        .ok_or_else(|| anyhow!("contextual accounting payload length overflow"))?;
    let mut payload = Vec::with_capacity(capacity);
    payload.push(network);
    payload.extend_from_slice(&height.to_le_bytes());
    payload.extend_from_slice(&fees.to_le_bytes());
    payload.extend_from_slice(&subsidy.to_le_bytes());
    payload.extend_from_slice(&deferred.to_le_bytes());
    payload.extend_from_slice(&count.to_le_bytes());
    for output in transparent_outputs {
        payload.extend_from_slice(&output.to_le_bytes());
    }
    payload.extend_from_slice(&sapling.to_le_bytes());
    payload.extend_from_slice(&orchard.to_le_bytes());
    payload.extend_from_slice(&ironwood.to_le_bytes());
    Ok(payload)
}
