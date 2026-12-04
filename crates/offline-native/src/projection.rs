//! Pinned-SDK projection of canonical offline wire data into serializable DTOs.
//!
//! This module is deliberately a parsing boundary. Its receipt says only that Zebra parsed the
//! exact raw bytes and serialized the same bytes again; Lean remains responsible for consensus.

use std::{error::Error, fmt};

use sha2::{Digest, Sha256};
use serde_json::{json, Value};

use validation_core::offline::types::{
    Hash32, OfflineActionBundleDto, OfflineActionDto, OfflineBlockDto, OfflineHeaderDto, OfflineOutPointDto,
    OfflineProfileBinding, OfflineProjectionReceipt, OfflineSaplingBundleDto, OfflineSaplingOutputDto,
    OfflineSaplingSpendDto, OfflineStateDto, OfflineTransactionDto, OfflineTransparentBundleDto, OfflineTransparentInputDto,
    OfflineTransparentOutputDto,
};
use zebra_chain::{
    block::Block,
    serialization::{BytesInDisplayOrder, ZcashSerialize},
    transaction::{Transaction, TxVersion},
    transparent,
};

#[derive(Debug)]
pub enum ProjectionError {
    Profile,
    Parse(String),
    Serialize(String),
    NonCanonical {
        raw_len: usize,
        canonical_len: usize,
    },
    MalformedHeader,
    CoinbaseScript,
    NegativeTransparentValue,
}

impl fmt::Display for ProjectionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Profile => write!(formatter, "offline projection received the wrong profile"),
            Self::Parse(detail) => write!(formatter, "offline projection parse failed: {detail}"),
            Self::Serialize(detail) => write!(formatter, "offline projection serialization failed: {detail}"),
            Self::NonCanonical {
                raw_len,
                canonical_len,
            } => write!(
                formatter,
                "offline projection canonical roundtrip differs (raw {raw_len} bytes, canonical {canonical_len} bytes)"
            ),
            Self::MalformedHeader => write!(formatter, "offline header does not use the fixed NU7 wire layout"),
            Self::CoinbaseScript => write!(formatter, "offline coinbase script could not be recovered"),
            Self::NegativeTransparentValue => write!(formatter, "offline transparent output was negative"),
        }
    }
}

impl Error for ProjectionError {}

pub fn sha256(bytes: &[u8]) -> Hash32 {
    Sha256::digest(bytes).into()
}
fn check_profile(profile: &OfflineProfileBinding) -> Result<(), ProjectionError> {
    if *profile == crate::profile::profile_binding() {
        Ok(())
    } else {
        Err(ProjectionError::Profile)
    }
}

/// Parse an exact canonical raw block through the pinned Zebra SDK and project every field that
/// either authorizes value movement or is required by the offline model.
pub fn project_block(
    raw_block: &[u8],
    profile: OfflineProfileBinding,
) -> Result<OfflineBlockDto, ProjectionError> {
    let block =
        crate::parse_block(raw_block).map_err(|error| ProjectionError::Parse(error.to_string()))?;
    project_parsed_block(raw_block, block.as_ref(), profile)
}

/// Project a previously parsed block, still requiring that the caller supplies its original bytes.
pub fn project_parsed_block(
    raw_block: &[u8],
    block: &Block,
    profile: OfflineProfileBinding,
) -> Result<OfflineBlockDto, ProjectionError> {
    check_profile(&profile)?;

    let canonical_block = serialize(block)?;
    let projection = receipt(raw_block, &canonical_block, profile.clone())?;
    let header_raw = serialize(block.header.as_ref())?;
    let transactions = block
        .transactions
        .iter()
        .map(|transaction| {
            let canonical_transaction = serialize(transaction.as_ref())?;
            project_canonical_transaction(
                &canonical_transaction,
                transaction.as_ref(),
                &canonical_transaction,
                profile.clone(),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;

    Ok(OfflineBlockDto {
        projection,
        raw_block: raw_block.to_vec(),
        block_hash: block.hash().bytes_in_serialized_order(),
        header: project_header(&header_raw, block)?,
        transactions,
    })
}

/// Project a single canonical transaction from the caller's original bytes.
pub fn project_transaction(
    raw_transaction: &[u8],
    transaction: &Transaction,
    profile: OfflineProfileBinding,
) -> Result<OfflineTransactionDto, ProjectionError> {
    check_profile(&profile)?;

    let canonical_transaction = serialize(transaction)?;
    project_canonical_transaction(
        raw_transaction,
        transaction,
        &canonical_transaction,
        profile,
    )
}

/// Project a transaction after the caller has obtained canonical bytes from the same parsed
/// transaction. The public boundary above still serializes independently before entering here.
fn project_canonical_transaction(
    raw_transaction: &[u8],
    transaction: &Transaction,
    canonical_transaction: &[u8],
    profile: OfflineProfileBinding,
) -> Result<OfflineTransactionDto, ProjectionError> {
    let projection = receipt(raw_transaction, canonical_transaction, profile)?;
    let transparent = OfflineTransparentBundleDto {
        inputs: transaction
            .inputs()
            .iter()
            .map(project_transparent_input)
            .collect::<Result<Vec<_>, _>>()?,
        outputs: transaction
            .outputs()
            .iter()
            .map(project_transparent_output)
            .collect::<Result<Vec<_>, _>>()?,
    };

    let version = transaction.version();
    let (consensus_branch_id, sapling, orchard, ironwood) = match transaction.tx_version() {
        TxVersion::V5 | TxVersion::V6 => (
            Some(u32::from(transaction.consensus_branch_id())),
            transaction.sapling_bundle().map(project_sapling_bundle),
            transaction.orchard_bundle().map(project_action_bundle),
            transaction.ironwood_bundle().map(project_action_bundle),
        ),
        TxVersion::Sprout(_) | TxVersion::V3 | TxVersion::V4 => (None, None, None, None),
        #[allow(unreachable_patterns)]
        _ => (None, None, None, None),
    };

    Ok(OfflineTransactionDto {
        projection,
        raw_transaction: raw_transaction.to_vec(),
        txid: transaction.hash().bytes_in_serialized_order(),
        auth_digest: transaction.auth_digest().map(Into::into),
        version,
        version_group_id: transaction.version_group_id(),
        consensus_branch_id,
        lock_time: transaction.raw_lock_time(),
        expiry_height: transaction.expiry_height().map(u32::from),
        transparent,
        sapling,
        orchard,
        ironwood,
    })
}

fn project_header(raw_header: &[u8], block: &Block) -> Result<OfflineHeaderDto, ProjectionError> {
    // The configured network uses a nonce followed by a canonical u16 CompactSize
    // prefix. The checked bytes are the bytes supplied to the candidate.
    const SOLUTION_OFFSET: usize = 143;
    const SOLUTION_BYTES: usize = crate::profile::EQUIHASH_SOLUTION_BYTES;
    if raw_header.len() != SOLUTION_OFFSET + SOLUTION_BYTES
        || raw_header[140] != 0xfd
        || usize::from(u16::from_le_bytes([raw_header[141], raw_header[142]])) != SOLUTION_BYTES
    {
        return Err(ProjectionError::MalformedHeader);
    }

    let time = u32::from_le_bytes(
        raw_header[100..104]
            .try_into()
            .map_err(|_| ProjectionError::MalformedHeader)?,
    );
    let difficulty_bits = u32::from_le_bytes(
        raw_header[104..108]
            .try_into()
            .map_err(|_| ProjectionError::MalformedHeader)?,
    );
    let header = block.header.as_ref();
    Ok(OfflineHeaderDto {
        raw_header: raw_header.to_vec(),
        version: header.version,
        previous_block_hash: header.previous_block_hash.bytes_in_serialized_order(),
        merkle_root: header.merkle_root.into(),
        commitment_bytes: header.commitment_bytes.0,
        time,
        difficulty_bits,
        nonce: raw_header[108..140].to_vec(),
        equihash_solution: raw_header[SOLUTION_OFFSET..].to_vec(),
    })
}

fn project_transparent_input(
    input: &transparent::Input,
) -> Result<OfflineTransparentInputDto, ProjectionError> {
    match input {
        transparent::Input::PrevOut {
            outpoint,
            unlock_script,
            sequence,
        } => Ok(OfflineTransparentInputDto {
            previous_output: Some(OfflineOutPointDto {
                txid: outpoint.hash.bytes_in_serialized_order(),
                index: outpoint.index,
            }),
            script_sig: unlock_script.as_raw_bytes().to_vec(),
            sequence: *sequence,
            coinbase_height: None,
            coinbase_data: None,
        }),
        transparent::Input::Coinbase {
            height,
            data,
            sequence,
        } => Ok(OfflineTransparentInputDto {
            previous_output: None,
            script_sig: input
                .coinbase_script()
                .ok_or(ProjectionError::CoinbaseScript)?,
            sequence: *sequence,
            coinbase_height: Some(u32::from(*height)),
            coinbase_data: Some(data.clone()),
        }),
    }
}

fn project_transparent_output(
    output: &transparent::Output,
) -> Result<OfflineTransparentOutputDto, ProjectionError> {
    let value_zat = u64::try_from(output.value.zatoshis())
        .map_err(|_| ProjectionError::NegativeTransparentValue)?;
    Ok(OfflineTransparentOutputDto {
        value_zat,
        script_pubkey: output.lock_script.as_raw_bytes().to_vec(),
    })
}

fn project_sapling_bundle(
    bundle: &sapling_crypto::Bundle<
        sapling_crypto::bundle::Authorized,
        zcash_protocol::value::ZatBalance,
    >,
) -> OfflineSaplingBundleDto {
    let spends = bundle
        .shielded_spends()
        .iter()
        .map(|spend| OfflineSaplingSpendDto {
            cv: spend.cv().to_bytes(),
            anchor: spend.anchor().to_bytes(),
            nullifier: spend.nullifier().0,
            rk: (*spend.rk()).into(),
            proof: spend.zkproof().to_vec(),
            spend_auth_signature: <[u8; 64]>::from(*spend.spend_auth_sig()).to_vec(),
        })
        .collect();
    let outputs = bundle
        .shielded_outputs()
        .iter()
        .map(|output| OfflineSaplingOutputDto {
            cv: output.cv().to_bytes(),
            cmu: output.cmu().to_bytes(),
            ephemeral_key: output.ephemeral_key().0,
            enc_ciphertext: output.enc_ciphertext().to_vec(),
            out_ciphertext: output.out_ciphertext().to_vec(),
            proof: output.zkproof().to_vec(),
        })
        .collect();

    OfflineSaplingBundleDto {
        value_balance_zat: i64::from(*bundle.value_balance()),
        spends,
        outputs,
        binding_signature: <[u8; 64]>::from(bundle.authorization().binding_sig).to_vec(),
    }
}

fn project_action_bundle(
    bundle: &orchard::Bundle<orchard::bundle::Authorized, zcash_protocol::value::ZatBalance>,
) -> OfflineActionBundleDto {
    let actions = bundle
        .actions()
        .iter()
        .map(|action| OfflineActionDto {
            cv: action.cv_net().to_bytes(),
            nullifier: action.nullifier().to_bytes(),
            rk: <[u8; 32]>::from(action.rk()),
            cmx: action.cmx().to_bytes(),
            ephemeral_key: action.encrypted_note().epk_bytes,
            enc_ciphertext: action.encrypted_note().enc_ciphertext.0.to_vec(),
            out_ciphertext: action.encrypted_note().out_ciphertext.to_vec(),
            spend_auth_signature: <[u8; 64]>::from(action.authorization()).to_vec(),
        })
        .collect();

    OfflineActionBundleDto {
        flags: bundle.flag_byte(),
        value_balance_zat: i64::from(*bundle.value_balance()),
        anchor: bundle.anchor().to_bytes(),
        actions,
        proof: bundle.authorization().proof().as_ref().to_vec(),
        binding_signature: <[u8; 64]>::from(bundle.authorization().binding_signature()).to_vec(),
    }
}

fn receipt(
    raw: &[u8],
    canonical: &[u8],
    profile: OfflineProfileBinding,
) -> Result<OfflineProjectionReceipt, ProjectionError> {
    let exact = raw == canonical;
    let receipt = OfflineProjectionReceipt {
        profile,
        raw_sha256: sha256(raw),
        canonical_sha256: sha256(canonical),
        raw_len: u32::try_from(raw.len()).map_err(|_| ProjectionError::NonCanonical {
            raw_len: raw.len(),
            canonical_len: canonical.len(),
        })?,
        canonical_len: u32::try_from(canonical.len()).map_err(|_| {
            ProjectionError::NonCanonical {
                raw_len: raw.len(),
                canonical_len: canonical.len(),
            }
        })?,
        canonical_roundtrip: exact,
    };
    if exact {
        Ok(receipt)
    } else {
        Err(ProjectionError::NonCanonical {
            raw_len: raw.len(),
            canonical_len: canonical.len(),
        })
    }
}

fn serialize<T: ZcashSerialize>(value: &T) -> Result<Vec<u8>, ProjectionError> {
    value
        .zcash_serialize_to_vec()
        .map_err(|error| ProjectionError::Serialize(error.to_string()))
}

/// Canonical diagnostic ordering of logical state sets, not a consensus check.
/// No member, value, origin, frontier byte, or header-order information is changed.
pub fn canonicalize_state(state: &mut OfflineStateDto) {
    state.utxos.sort_unstable_by(|left, right| {
        left.outpoint
            .txid
            .cmp(&right.outpoint.txid)
            .then_with(|| left.outpoint.index.cmp(&right.outpoint.index))
    });
    for pool in [&mut state.sapling, &mut state.orchard, &mut state.ironwood] {
        pool.anchors.sort_unstable();
        pool.nullifiers.sort_unstable();
    }
}

/// Projects an already source-bound Zebra block into the historical protocol DTO.
///
/// Callers must establish parsing and exact source round-trip before invoking this
/// function. This projection does not perform consensus, deployment, or ancestry checks.
pub fn project_historical_block(raw_block: &[u8], block: &Block) -> Result<Value, String> {
    let header = block.header.as_ref();
    let transactions = block
        .transactions
        .iter()
        .map(|transaction| project_historical_transaction(transaction))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(json!({
        "rawSha256": hex::encode(Sha256::digest(raw_block)),
        "hash": historical_display_hash(block.hash().0),
        "parentHash": historical_display_hash(header.previous_block_hash.0),
        "version": header.version,
        "time": header.time.timestamp(),
        "nBits": u32::from_be_bytes(header.difficulty_threshold.bytes_in_display_order()),
        "merkleRoot": historical_display_hash(header.merkle_root.0),
        "commitment": historical_display_hash(header.commitment_bytes.0),
        "rawSize": raw_block.len(),
        "transactions": transactions,
    }))
}

fn project_historical_transaction(transaction: &Transaction) -> Result<Value, String> {
    let inputs = transaction
        .inputs()
        .into_iter()
        .map(|input| match input {
            transparent::Input::PrevOut {
                outpoint,
                unlock_script,
                sequence,
            } => Ok(json!({
                "prevHash": historical_display_hash(outpoint.hash.0),
                "index": outpoint.index,
                "sequence": sequence,
                "scriptSig": hex::encode(unlock_script.as_raw_bytes()),
            })),
            transparent::Input::Coinbase { sequence, .. } => Ok(json!({
                "prevHash": "0000000000000000000000000000000000000000000000000000000000000000",
                "index": u32::MAX,
                "sequence": sequence,
                "scriptSig": hex::encode(input.coinbase_script().ok_or_else(|| "coinbase script is not canonical".to_owned())?),
            })),
        })
        .collect::<Result<Vec<_>, String>>()?;
    let outputs = transaction
        .outputs()
        .iter()
        .map(|output| {
            let value = i64::try_from(output.value.zatoshis())
                .map_err(|_| "transparent output value exceeds i64".to_owned())?;
            Ok(json!({
                "value": value,
                "scriptPubKey": hex::encode(output.lock_script.as_raw_bytes()),
            }))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let joinsplits = transaction
        .sprout_joinsplit_descriptions()
        .map(|joinsplit| {
            json!({
                "vpubOld": i64::from(joinsplit.vpub_old()),
                "vpubNew": i64::from(joinsplit.vpub_new()),
                "anchor": historical_display_hash(*joinsplit.anchor()),
                "nullifiers": joinsplit.nullifiers().iter().map(|value| historical_display_hash(*value)).collect::<Vec<_>>(),
                "commitments": joinsplit.commitments().iter().map(|value| historical_display_hash(*value)).collect::<Vec<_>>(),
            })
        })
        .collect::<Vec<_>>();
    let sapling_spends = transaction
        .sapling_spends()
        .map(|spend| {
            json!({
                "anchor": historical_display_hash(spend.anchor().to_bytes()),
                "nullifier": historical_display_hash(spend.nullifier().0),
            })
        })
        .collect::<Vec<_>>();
    let sapling_commitments = transaction
        .sapling_note_commitments()
        .map(|commitment| historical_display_hash(commitment.to_bytes()))
        .collect::<Vec<_>>();
    let project_bundle = |bundle: &orchard::Bundle<
        orchard::bundle::Authorized,
        zcash_protocol::value::ZatBalance,
    >| {
        let proof_length = u32::try_from(bundle.authorization().proof().as_ref().len())
            .map_err(|_| "serialized Action proof field exceeds u32".to_owned())?;
        Ok::<_, String>(json!({
            "enableSpends": bundle.flags().spends_enabled(),
            "enableOutputs": bundle.flags().outputs_enabled(),
            "enableCrossAddress": bundle.flag_byte() & 4 != 0,
            "valueBalance": i64::from(*bundle.value_balance()),
            "anchor": historical_display_hash(bundle.anchor().to_bytes()),
            "actions": bundle.actions().iter().map(|action| json!({
                "nullifier": historical_display_hash(action.nullifier().to_bytes()),
                "commitment": historical_orchard_commitment_display(action.cmx().to_bytes()),
            })).collect::<Vec<_>>(),
            "proofLength": proof_length,
        }))
    };
    let orchard = transaction.orchard_bundle().map(project_bundle).transpose()?;
    let ironwood = transaction.ironwood_bundle().map(project_bundle).transpose()?;
    let consensus_branch_id = match transaction.tx_version() {
        TxVersion::V5 | TxVersion::V6 => Some(u32::from(transaction.consensus_branch_id())),
        _ => None,
    };
    let auth_digest = transaction
        .auth_digest()
        .map(|digest| historical_display_hash(digest.0));
    Ok(json!({
        "hash": historical_display_hash(transaction.hash().0),
        "version": transaction.version(),
        "overwintered": transaction.is_overwintered(),
        "versionGroupId": transaction.version_group_id(),
        "expiryHeight": transaction.expiry_height().map(u32::from).unwrap_or(0),
        "saplingBalance": i64::from(transaction.sapling_value_balance().sapling_amount()),
        "rawSize": transaction.zcash_serialized_size(),
        "lockTime": transaction.raw_lock_time(),
        "inputs": inputs,
        "outputs": outputs,
        "joinSplits": joinsplits,
        "saplingSpends": sapling_spends,
        "saplingCommitments": sapling_commitments,
        "consensusBranchId": consensus_branch_id,
        "authDigest": auth_digest,
        "orchard": orchard,
        "ironwood": ironwood,
    }))
}

fn historical_display_hash(mut bytes: [u8; 32]) -> String {
    bytes.reverse();
    hex::encode(bytes)
}

fn historical_orchard_commitment_display(mut bytes: [u8; 32]) -> String {
    bytes.reverse();
    hex::encode(bytes)
}
