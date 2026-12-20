//! Source-to-SDK Sapling adapter for V5/V6. The block parser has already
//! round-tripped the entire transaction against the original occurrence. This
//! additionally compares every Sapling field and ordinal with the actual bundle
//! passed to BatchValidator; it does not search for repeated byte strings.
//!
//! The SDK's private verifier vectors are reconstructed from the same public
//! typed accessors and the pinned verifier.rs formulas, not instrumented private
//! observations. The SDK queues the cloned bundle and common message, and its
//! batch result is not an individual proof or signature verdict. Key identities
//! are SHA-256 of groth16::VerifyingKey::write, whose bytes are the prefix of
//! the BLAKE2b-verified bundled parameter files loaded by LocalTxProver.
use super::*;
#[cfg(test)]
#[path = "nu5_sapling_tests.rs"]
mod tests;

use sapling_crypto::{bundle::Authorized as SaplingAuthorized, value::CommitmentSum, Bundle};

type SaplingBundle = Bundle<SaplingAuthorized, ZatBalance>;
const SPEND_KEY: &str = "e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869";
const OUTPUT_KEY: &str = "d7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c";

fn action_width(bundle: Option<&AuthorizedActionBundle>) -> usize {
    bundle.map_or(1, action_component_width)
}

/// Returns the transaction-relative start of the checked output effects.
pub(super) fn check_source(raw: &[u8], tx: &Transaction, bundle: &SaplingBundle) -> Result<usize, String> {
    let spends = bundle.shielded_spends();
    let outputs = bundle.shielded_outputs();
    let trailing = action_width(tx.orchard_bundle())
        + if tx.tx_version() == TxVersion::V6 { action_width(tx.ironwood_bundle()) } else { 0 };
    let width = compact_size_width(spends.len()) + spends.len() * 96
        + compact_size_width(outputs.len()) + outputs.len() * (96 + 580 + 80)
        + 8 + if spends.is_empty() { 0 } else { 32 }
        + spends.len() * (192 + 64) + outputs.len() * 192 + 64;
    let end = raw.len().checked_sub(trailing).ok_or("Sapling trailing components outside transaction")?;
    let start = end.checked_sub(width).ok_or("Sapling component outside transaction")?;
    let mut source = &raw[start..end];
    match_action_compact_size(&mut source, spends.len(), "Sapling spend count")?;
    for spend in spends {
        match_action_bytes(&mut source, &spend.cv().to_bytes(), "Sapling spend cv")?;
        match_action_bytes(&mut source, &spend.nullifier().0, "Sapling nullifier")?;
        match_action_bytes(&mut source, &<[u8; 32]>::from(*spend.rk()), "Sapling rk")?;
    }
    match_action_compact_size(&mut source, outputs.len(), "Sapling output count")?;
    let outputs_start = end - source.len();
    for output in outputs {
        match_action_bytes(&mut source, &output.cv().to_bytes(), "Sapling output cv")?;
        match_action_bytes(&mut source, &output.cmu().to_bytes(), "Sapling cmu")?;
        match_action_bytes(&mut source, &output.ephemeral_key().0, "Sapling ephemeral key")?;
        match_action_bytes(&mut source, output.enc_ciphertext(), "Sapling ciphertext")?;
        match_action_bytes(&mut source, output.out_ciphertext(), "Sapling output ciphertext")?;
    }
    let balance: i64 = (*bundle.value_balance()).into();
    match_action_bytes(&mut source, &balance.to_le_bytes(), "Sapling balance")?;
    if let Some(first) = spends.first() {
        let anchor = first.anchor().to_repr();
        match_action_bytes(&mut source, &anchor, "Sapling anchor")?;
        if spends.iter().any(|spend| spend.anchor().to_repr() != anchor) {
            return Err("Sapling spend anchors differ from shared source anchor".into());
        }
    }
    for spend in spends { match_action_bytes(&mut source, spend.zkproof(), "Sapling spend proof")?; }
    for spend in spends { match_action_bytes(&mut source, &<[u8; 64]>::from(*spend.spend_auth_sig()), "Sapling spend signature")?; }
    for output in outputs { match_action_bytes(&mut source, output.zkproof(), "Sapling output proof")?; }
    match_action_bytes(&mut source, &<[u8; 64]>::from(bundle.authorization().binding_sig), "Sapling binding signature")?;
    if !source.is_empty() { return Err("unconsumed Sapling source bytes".into()); }
    Ok(outputs_start)
}

pub(super) fn observation(format: u32, bundle: &SaplingBundle, sighash: [u8; 32]) -> Result<Value, String> {
    let mut sum = CommitmentSum::zero();
    let mut spends = Vec::with_capacity(bundle.shielded_spends().len());
    for spend in bundle.shielded_spends() {
        sum += spend.cv();
        let rk_bytes = <[u8; 32]>::from(*spend.rk());
        let rk = Option::<jubjub::AffinePoint>::from(jubjub::AffinePoint::from_bytes(rk_bytes))
            .ok_or("queued Sapling rk failed decoding")?;
        let cv = spend.cv().as_inner().to_affine();
        let limbs = bellman::gadgets::multipack::compute_multipacking(&bellman::gadgets::multipack::bytes_to_bits_le(&spend.nullifier().0));
        let inputs = [rk.get_u(), rk.get_v(), cv.get_u(), cv.get_v(), *spend.anchor(), limbs[0], limbs[1]];
        spends.push(json!({
            "cv": hex::encode(spend.cv().to_bytes()), "rk": hex::encode(rk_bytes),
            "nullifier": hex::encode(spend.nullifier().0), "proof": hex::encode(spend.zkproof()),
            "signature": hex::encode(<[u8; 64]>::from(*spend.spend_auth_sig())),
            "inputs": inputs.iter().map(|x| hex::encode(x.to_repr())).collect::<Vec<_>>(),
        }));
    }
    let mut outputs = Vec::with_capacity(bundle.shielded_outputs().len());
    for output in bundle.shielded_outputs() {
        sum -= output.cv();
        let cv = output.cv().as_inner().to_affine();
        let epk = Option::<jubjub::ExtendedPoint>::from(jubjub::ExtendedPoint::from_bytes(&output.ephemeral_key().0))
            .ok_or("queued Sapling ephemeral key failed decoding")?.to_affine();
        let cmu = Option::from(jubjub::Base::from_repr(output.cmu().to_bytes()))
            .ok_or("queued Sapling cmu failed decoding")?;
        let inputs = [cv.get_u(), cv.get_v(), epk.get_u(), epk.get_v(), cmu];
        outputs.push(json!({
            "cv": hex::encode(output.cv().to_bytes()), "cmu": hex::encode(output.cmu().to_bytes()),
            "ephemeralKey": hex::encode(output.ephemeral_key().0), "proof": hex::encode(output.zkproof()),
            "inputs": inputs.iter().map(|x| hex::encode(x.to_repr())).collect::<Vec<_>>(),
        }));
    }
    let balance: i64 = (*bundle.value_balance()).into();
    Ok(json!({
        "source": "sapling-batch-validator", "format": format, "balance": balance,
        "anchor": bundle.shielded_spends().first().map(|s| hex::encode(s.anchor().to_repr())),
        "sighash": hex::encode(sighash), "bindingKey": hex::encode(<[u8; 32]>::from(sum.into_bvk(balance))),
        "bindingSignature": hex::encode(<[u8; 64]>::from(bundle.authorization().binding_sig)),
        "spends": spends, "outputs": outputs, "spendKeySha256": SPEND_KEY, "outputKeySha256": OUTPUT_KEY,
        "queued": true, "validated": true,
    }))
}
