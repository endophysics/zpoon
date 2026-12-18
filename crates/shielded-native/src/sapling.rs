use std::sync::LazyLock;

use bellman::gadgets::multipack;
use bls12_381::{Bls12, Scalar};
use ff::PrimeField;
use groth16::{prepare_verifying_key, verify_proof, PreparedVerifyingKey, Proof, VerifyingKey};
use group::{Curve, GroupEncoding};
use sapling_crypto::constants::VALUE_COMMITMENT_VALUE_GENERATOR;

use crate::types::{bytes, Arguments, Receipt, Result, Sapling, Signature};

// The bundled prover package is itself pinned. Its bytes are also checked by
// zcash_proofs against the canonical Sapling parameter lengths and BLAKE2b
// identities before we extract the very same Groth16 verifying keys.
fn keys() -> Result<&'static (PreparedVerifyingKey<Bls12>, PreparedVerifyingKey<Bls12>)> {
    static KEYS: LazyLock<
        std::result::Result<(PreparedVerifyingKey<Bls12>, PreparedVerifyingKey<Bls12>), String>,
    > = LazyLock::new(|| {
        let (spend, output) = wagyu_zcash_parameters::load_sapling_parameters();
        std::panic::catch_unwind(|| {
            let _checked = zcash_proofs::parse_parameters(&spend[..], &output[..], None);
            let svk = VerifyingKey::<Bls12>::read(&spend[..]).map_err(|e| e.to_string())?;
            let ovk = VerifyingKey::<Bls12>::read(&output[..]).map_err(|e| e.to_string())?;
            Ok((prepare_verifying_key(&svk), prepare_verifying_key(&ovk)))
        })
        .map_err(|_| {
            "operational: bundled Sapling parameters failed identity verification".to_string()
        })?
    });
    KEYS.as_ref().map_err(Clone::clone)
}

fn scalar(s: &str) -> Result<Scalar> {
    Option::from(Scalar::from_repr(bytes(s)?))
        .ok_or_else(|| "noncanonical Sapling field element".into())
}

fn point(s: &str) -> Result<jubjub::ExtendedPoint> {
    Option::from(jubjub::ExtendedPoint::from_bytes(&bytes(s)?))
        .ok_or_else(|| "invalid Jubjub point".into())
}

fn proof(s: &str) -> Result<Proof<Bls12>> {
    let raw: [u8; 192] = bytes(s)?;
    Proof::read(&raw[..]).map_err(|_| "invalid Sapling proof encoding".to_string())
}

fn proof_receipt(
    role: &'static str,
    index: usize,
    input: &[Scalar],
    raw: &str,
    accepted: bool,
) -> Receipt {
    Receipt {
        role,
        index: Some(index),
        args: Arguments::Proof {
            instances: vec![input.iter().map(|x| hex::encode(x.to_repr())).collect()],
            proof: raw.to_ascii_lowercase(),
        },
        accepted,
    }
}

fn signature_receipt<T: redjubjub::SigType>(
    role: &'static str,
    index: Option<usize>,
    key: redjubjub::VerificationKey<T>,
    sig: &Signature,
) -> Result<Receipt> {
    let message: [u8; 32] = bytes(&sig.message)?;
    let signature: [u8; 64] = bytes(&sig.signature)?;
    let accepted = key.verify(&message, &signature.into()).is_ok();
    Ok(Receipt {
        role,
        index,
        args: Arguments::Signature {
            key: hex::encode(<[u8; 32]>::from(key)),
            message: hex::encode(message),
            signature: hex::encode(signature),
        },
        accepted,
    })
}

pub fn verify(bundle: &Sapling) -> Result<([u8; 32], Vec<Receipt>)> {
    if bundle.spends.is_empty() && bundle.outputs.is_empty() {
        return Err("empty Sapling bundle".into());
    }
    if bundle.spends.len() > u16::MAX as usize || bundle.outputs.len() > u16::MAX as usize {
        return Err("Sapling count exceeds supported domain".into());
    }
    let anchor = match (&bundle.anchor, bundle.spends.is_empty()) {
        (None, true) => None,
        (Some(a), false) => Some(scalar(a)?),
        _ => return Err("Sapling anchor presence does not match spends".into()),
    };
    let (svk, ovk) = keys()?;
    let mut sum = jubjub::ExtendedPoint::identity();
    let mut receipts = Vec::with_capacity(bundle.spends.len() * 2 + bundle.outputs.len() + 1);
    for (i, spend) in bundle.spends.iter().enumerate() {
        let cv = point(&spend.cv)?;
        let rk_bytes = bytes::<32>(&spend.rk)?;
        let rk_point = point(&spend.rk)?;
        let rk = redjubjub::VerificationKey::<redjubjub::SpendAuth>::try_from(rk_bytes)
            .map_err(|_| "invalid Sapling spend key".to_string())?;
        let nf = bytes::<32>(&spend.nf)?;
        let rk_affine = rk_point.to_affine();
        let cv_affine = cv.to_affine();
        let packed = multipack::compute_multipacking::<Scalar>(&multipack::bytes_to_bits_le(&nf));
        let input = [
            rk_affine.get_u(),
            rk_affine.get_v(),
            cv_affine.get_u(),
            cv_affine.get_v(),
            anchor.expect("anchor checked"),
            packed[0],
            packed[1],
        ];
        if bool::from(rk_point.is_small_order()) || bool::from(cv.is_small_order()) {
            return Err("small-order Sapling spend point".into());
        }
        let parsed = proof(&spend.proof)?;
        let accepted = verify_proof(svk, &parsed, &input).is_ok();
        receipts.push(proof_receipt(
            "spendProof",
            i,
            &input,
            &spend.proof,
            accepted,
        ));
        receipts.push(signature_receipt(
            "spendSignature",
            Some(i),
            rk,
            &spend.auth,
        )?);
        sum += cv;
    }
    for (i, output) in bundle.outputs.iter().enumerate() {
        let cv = point(&output.cv)?;
        let cmu = scalar(&output.cmu)?;
        let epk = point(&output.epk)?;
        let cv_affine = cv.to_affine();
        let epk_affine = epk.to_affine();
        let input = [
            cv_affine.get_u(),
            cv_affine.get_v(),
            epk_affine.get_u(),
            epk_affine.get_v(),
            cmu,
        ];
        if bool::from(cv.is_small_order()) || bool::from(epk.is_small_order()) {
            return Err("small-order Sapling output point".into());
        }
        let parsed = proof(&output.proof)?;
        let accepted = verify_proof(ovk, &parsed, &input).is_ok();
        receipts.push(proof_receipt(
            "outputProof",
            i,
            &input,
            &output.proof,
            accepted,
        ));
        sum -= cv;
    }
    // Same signed-balance conversion and commitment equation as
    // sapling_crypto::value::CommitmentSum::into_bvk.
    let magnitude = jubjub::Scalar::from(bundle.balance.unsigned_abs());
    let balance = if bundle.balance.is_negative() {
        -magnitude
    } else {
        magnitude
    };
    let binding_point = sum - VALUE_COMMITMENT_VALUE_GENERATOR * balance;
    let binding_key =
        redjubjub::VerificationKey::<redjubjub::Binding>::try_from(binding_point.to_bytes())
            .map_err(|_| "invalid Sapling binding key".to_string())?;
    receipts.push(signature_receipt(
        "binding",
        None,
        binding_key,
        &bundle.binding,
    )?);
    Ok((binding_point.to_bytes(), receipts))
}
