//! Source-to-SDK Sapling verification for V4, V5 and V6. The block parser has
//! already round-tripped the entire transaction against its original occurrence.
//! Here we bind its Sapling bytes to the very bundle given to BatchValidator,
//! then construct the public view of the queued inputs before batch validation.
//!
//! sapling-crypto 0.9.0's verifier.rs and verifier/batch.rs give the exact
//! correspondence: the ordered rows below are the seven and five scalars
//! passed to their respective Groth16 queues. The separate IC[0] coefficient
//! represents Groth16's implicit one; it is not another queued input. The
//! batch result is not an individual proof or signature verdict. No private
//! SDK state is read or claimed to have been instrumented.
use super::*;
#[cfg(test)]
#[path = "nu5_sapling_tests.rs"]
mod tests;

use sapling_crypto::{bundle::Authorized as SaplingAuthorized, value::CommitmentSum, Bundle};

type SaplingBundle = Bundle<SaplingAuthorized, ZatBalance>;
const SPEND_KEY: &str = "e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869";
const OUTPUT_KEY: &str = "d7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c";

#[derive(Clone, Copy)]
enum Format {
    V4(u32),
    V5,
    V6,
}

pub(super) enum BatchOutcome {
    QueueRejected,
    BatchRejected,
    Validated { field: &'static str, observation: Value },
}

pub(super) fn verify(
    raw: &[u8],
    tx: &Transaction,
    bundle: &SaplingBundle,
    upgrade: NetworkUpgrade,
    previous: Arc<Vec<transparent::Output>>,
) -> Result<BatchOutcome, String> {
    let format = match tx.tx_version() {
        TxVersion::V4 => {
            if !(NetworkUpgrade::Sapling..NetworkUpgrade::Nu7).contains(&upgrade) {
                return Err("V4 Sapling is outside the bound upgrade's format domain".into());
            }
            check_v4_source(raw, tx, bundle)?;
            check_v4_signature_encoding_domain(upgrade, bundle)?;
            Format::V4(u32::from(upgrade.branch_id().ok_or("missing Sapling branch id")?))
        }
        TxVersion::V5 | TxVersion::V6 => {
            check_source(raw, tx, bundle)?;
            if tx.tx_version() == TxVersion::V5 { Format::V5 } else { Format::V6 }
        }
        _ => return Err("Sapling primitive supports only V4, V5, or V6 transactions".into()),
    };
    // V4 uses the original version/group and ZIP 243 Shielded (SIGHASH_ALL).
    // Zebra's sighash adapter rebinds the V4 branch from `upgrade` and preserves
    // all parsed effects, including JoinSplits and the original V4 proofs.
    let sighash = tx.sighash(upgrade, HashType::ALL, previous, None)
        .map_err(|error| format!("computing Sapling sighash: {error}"))?.0;

    let mut batch = sapling_crypto::BatchValidator::new();
    if !batch.check_bundle(bundle.clone(), sighash) {
        return Ok(BatchOutcome::QueueRejected);
    }
    // A successful check_bundle queues all these exact typed arguments,
    // including the binding signature even at zero balance. Build the view
    // here (not from a second parse or an independently supplied bundle).
    let observation = observation(format, bundle, sighash)?;
    // The pinned Zebra loader calls LocalTxProver::bundled, which checks
    // both whole parameter files' BLAKE2b digests and derives the typed keys
    // from their Groth16 VK prefixes. The receipt IDs are SHA-256 of those
    // prefixes. Neither key can be selected by the job.
    let (spend_key, output_key) = zebra_consensus::sapling_prover().verifying_keys();
    if !batch.validate(&spend_key, &output_key, rand::rng()) {
        return Ok(BatchOutcome::BatchRejected);
    }
    let field = match format {
        Format::V4(_) => "saplingV4Authorization",
        Format::V5 | Format::V6 => "saplingAuthorization",
    };
    Ok(BatchOutcome::Validated { field, observation })
}

fn check_v4_signature_encoding_domain(
    upgrade: NetworkUpgrade,
    bundle: &SaplingBundle,
) -> Result<(), String> {
    if upgrade >= NetworkUpgrade::Nu5 {
        return Ok(());
    }

    // Before NU5 the old Jubjub decoder also accepted sign=1 when u=0,
    // i.e. at v=1 and v=-1. Canonical and jointly invalid encodings use
    // the same equation and original R bytes in either SDK. Only the two
    // legacy-only encodings fall outside this strict batch verifier's domain.
    let legacy_r = |v: jubjub::Base| {
        let mut r = v.to_repr();
        r[31] |= 0x80;
        r
    };
    let one = jubjub::Base::from(1);
    let identity = legacy_r(one);
    let order_two = legacy_r(-one);
    let outside = |sig: [u8; 64]| sig[..32] == identity || sig[..32] == order_two;
    if outside(bundle.authorization().binding_sig.into())
        || bundle.shielded_spends().iter().any(|spend| outside((*spend.spend_auth_sig()).into()))
    {
        return Err("pre-ZIP-216 Sapling signature encoding unsupported by this verifier".into());
    }
    Ok(())
}

fn check_v4_source(raw: &[u8], tx: &Transaction, bundle: &SaplingBundle) -> Result<(), String> {
    // The discriminator includes the overwintered bit and Sapling group ID.
    let mut header = raw;
    match_action_bytes(&mut header, &TxVersion::V4.header().to_le_bytes(), "V4 version")?;
    match_action_bytes(&mut header, &TxVersion::V4.version_group_id().to_le_bytes(), "V4 group")?;

    // End-relative addresses avoid re-parsing transparent scripts and never
    // search for repeated content. V4 interposes its JoinSplits (Groth16)
    // between the Output descriptions and the nonempty bundle's binding sig.
    let spends = bundle.shielded_spends();
    let outputs = bundle.shielded_outputs();
    let joinsplits = tx.sprout_bundle().map_or(0, |b| b.joinsplits.len());
    const JOINSPLIT_WIDTH: usize = 2 * 8 + 9 * 32 + 192 + 2 * 601;
    let sprout_width = compact_size_width(joinsplits) + joinsplits * JOINSPLIT_WIDTH
        + if joinsplits == 0 { 0 } else { 32 + 64 };
    let binding_start = raw.len().checked_sub(64).ok_or("missing V4 binding signature")?;
    let end = binding_start.checked_sub(sprout_width).ok_or("V4 JoinSplits outside transaction")?;
    let width = 8 + compact_size_width(spends.len()) + spends.len() * 384
        + compact_size_width(outputs.len()) + outputs.len() * 948;
    let start = end.checked_sub(width).ok_or("V4 Sapling component outside transaction")?;

    let mut source = &raw[start..end];
    let balance: i64 = (*bundle.value_balance()).into();
    match_action_bytes(&mut source, &balance.to_le_bytes(), "V4 Sapling balance")?;
    match_action_compact_size(&mut source, spends.len(), "V4 Sapling spend count")?;
    for spend in spends {
        match_action_bytes(&mut source, &spend.cv().to_bytes(), "V4 Sapling spend cv")?;
        match_action_bytes(&mut source, &spend.anchor().to_repr(), "V4 Sapling spend anchor")?;
        match_action_bytes(&mut source, &spend.nullifier().0, "V4 Sapling nullifier")?;
        match_action_bytes(&mut source, &<[u8; 32]>::from(*spend.rk()), "V4 Sapling rk")?;
        match_action_bytes(&mut source, spend.zkproof(), "V4 Sapling spend proof")?;
        match_action_bytes(&mut source, &<[u8; 64]>::from(*spend.spend_auth_sig()), "V4 Sapling spend signature")?;
    }
    match_action_compact_size(&mut source, outputs.len(), "V4 Sapling output count")?;
    for output in outputs {
        check_output_effects(&mut source, output)?;
        match_action_bytes(&mut source, output.zkproof(), "V4 Sapling output proof")?;
    }
    if !source.is_empty() { return Err("unconsumed V4 Sapling source bytes".into()); }
    let mut sprout = &raw[end..binding_start];
    match_action_compact_size(&mut sprout, joinsplits, "V4 JoinSplit count")?;
    let mut binding = &raw[binding_start..];
    match_action_bytes(&mut binding,
        &<[u8; 64]>::from(bundle.authorization().binding_sig), "V4 Sapling binding signature")
}

fn check_output_effects(
    source: &mut &[u8],
    output: &sapling_crypto::bundle::OutputDescription<sapling_crypto::bundle::GrothProofBytes>,
) -> Result<(), String> {
    match_action_bytes(source, &output.cv().to_bytes(), "Sapling output cv")?;
    match_action_bytes(source, &output.cmu().to_bytes(), "Sapling cmu")?;
    match_action_bytes(source, &output.ephemeral_key().0, "Sapling ephemeral key")?;
    match_action_bytes(source, output.enc_ciphertext(), "Sapling ciphertext")?;
    match_action_bytes(source, output.out_ciphertext(), "Sapling output ciphertext")
}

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
        check_output_effects(&mut source, output)?;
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

fn observation(format: Format, bundle: &SaplingBundle, sighash: [u8; 32]) -> Result<Value, String> {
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
        let mut row = json!({
            "cv": hex::encode(spend.cv().to_bytes()), "rk": hex::encode(rk_bytes),
            "nullifier": hex::encode(spend.nullifier().0), "proof": hex::encode(spend.zkproof()),
            "signature": hex::encode(<[u8; 64]>::from(*spend.spend_auth_sig())),
            "inputs": inputs.iter().map(|x| hex::encode(x.to_repr())).collect::<Vec<_>>(),
        });
        if matches!(format, Format::V4(_)) {
            row["anchor"] = json!(hex::encode(spend.anchor().to_repr()));
        }
        spends.push(row);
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
    let mut result = json!({
        "balance": balance, "sighash": hex::encode(sighash),
        "bindingKey": hex::encode(<[u8; 32]>::from(sum.into_bvk(balance))),
        "bindingSignature": hex::encode(<[u8; 64]>::from(bundle.authorization().binding_sig)),
        "spends": spends, "outputs": outputs, "spendKeySha256": SPEND_KEY, "outputKeySha256": OUTPUT_KEY,
        "queued": true, "validated": true,
    });
    match format {
        Format::V4(branch_id) => {
            result["source"] = json!("sapling-v4-batch-validator-v1");
            result["format"] = json!(4);
            result["branchId"] = json!(branch_id);
        }
        Format::V5 | Format::V6 => {
            result["source"] = json!("sapling-batch-validator");
            result["format"] = json!(if matches!(format, Format::V5) { 5 } else { 6 });
            result["anchor"] = json!(bundle.shielded_spends().first().map(|s| hex::encode(s.anchor().to_repr())));
        }
    }
    Ok(result)
}
