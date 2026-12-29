use std::sync::LazyLock;

use ff::PrimeField;
use group::{Curve, Group, GroupEncoding};
use orchard::{
    bundle::{BundleVersion, Flags},
    circuit::{Instance, OrchardCircuitVersion, VerifyingKey},
    note::{ExtractedNoteCommitment, Nullifier},
    primitives::redpallas::{Binding, Signature as RedSignature, SpendAuth, VerificationKey},
    value::ValueCommitment,
    Anchor, Proof,
};
use pasta_curves::{
    arithmetic::{CurveAffine, CurveExt},
    pallas,
};

use crate::types::{bytes, invalid, Arguments, InvalidCode, Protocol, Receipt, VerifyError, VerifyResult};

static VK: LazyLock<VerifyingKey> =
    LazyLock::new(|| VerifyingKey::build(OrchardCircuitVersion::PostNu6_3));
static VALUE_BASE: LazyLock<pallas::Point> =
    LazyLock::new(|| pallas::Point::hash_to_curve("z.cash:Orchard-cv")(b"v"));

#[cfg(all(test, feature = "fixture-factory"))]
thread_local! {
    pub(super) static SPEND_AUTH_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn point(raw: [u8; 32], site: &'static str, index: usize) -> VerifyResult<pallas::Point> {
    Option::from(pallas::Point::from_bytes(&raw))
        .ok_or_else(|| invalid(InvalidCode::PointEncoding, site, Some(index)))
}

fn coordinates(p: pallas::Point) -> (pallas::Base, pallas::Base) {
    let affine = p.to_affine();
    match Option::from(affine.coordinates()) {
        Some(c) => {
            let c: pasta_curves::arithmetic::Coordinates<pallas::Affine> = c;
            (*c.x(), *c.y())
        }
        None => (pallas::Base::zero(), pallas::Base::zero()),
    }
}

type SpendKey = (VerificationKey<SpendAuth>, [u8; 32]);

fn check_proof(
    bundle: &Protocol,
    ironwood: bool,
    mut keys: Option<&mut Vec<SpendKey>>,
) -> VerifyResult<(pallas::Point, Receipt)> {
    if bundle.actions.is_empty() {
        return Err("empty Action bundle".into());
    }
    if bundle.actions.len() > u16::MAX as usize {
        return Err(VerifyError::Unsupported("Action count"));
    }
    let version = if ironwood {
        BundleVersion::ironwood_v3()
    } else {
        BundleVersion::orchard_v3()
    };
    let flags = Flags::from_byte(bundle.flags, version)
        .ok_or_else(|| invalid(InvalidCode::Flags, "flags", None))?;
    let anchor_bytes = bytes::<32>(&bundle.anchor)?;
    let anchor = Option::from(Anchor::from_bytes(anchor_bytes))
        .ok_or_else(|| invalid(InvalidCode::FieldEncoding, "anchor", None))?;
    let mut instances = Vec::with_capacity(bundle.actions.len());
    let mut rows = Vec::with_capacity(bundle.actions.len());
    if let Some(keys) = keys.as_deref_mut() {
        keys.reserve(bundle.actions.len());
    }
    let mut sum = pallas::Point::identity();
    for (i, action) in bundle.actions.iter().enumerate() {
        let cv_raw = bytes::<32>(&action.cv)?;
        let nf_raw = bytes::<32>(&action.nf)?;
        let rk_raw = bytes::<32>(&action.rk)?;
        let cmx_raw = bytes::<32>(&action.cmx)?;
        let epk_raw = bytes::<32>(&action.epk)?;
        let cv_point = point(cv_raw, "actions.cv", i)?;
        let rk_point = point(rk_raw, "actions.rk", i)?;
        let epk = point(epk_raw, "actions.epk", i)?;
        if bool::from(rk_point.is_identity()) {
            return Err(invalid(InvalidCode::Identity, "actions.rk", Some(i)));
        }
        if bool::from(epk.is_identity()) {
            return Err(invalid(InvalidCode::Identity, "actions.epk", Some(i)));
        }
        let cv = Option::from(ValueCommitment::from_bytes(&cv_raw))
            .ok_or_else(|| invalid(InvalidCode::PointEncoding, "actions.cv", Some(i)))?;
        let nf = Option::from(Nullifier::from_bytes(&nf_raw))
            .ok_or_else(|| invalid(InvalidCode::FieldEncoding, "actions.nf", Some(i)))?;
        let cmx = Option::from(ExtractedNoteCommitment::from_bytes(&cmx_raw))
            .ok_or_else(|| invalid(InvalidCode::FieldEncoding, "actions.cmx", Some(i)))?;
        let rk = VerificationKey::<SpendAuth>::try_from(rk_raw)
            .map_err(|_| invalid(InvalidCode::PointEncoding, "actions.rk", Some(i)))?;
        if let Some(keys) = keys.as_deref_mut() {
            keys.push((rk.clone(), rk_raw));
        }
        instances.push(
            Instance::from_parts(anchor, cv, nf, rk, cmx, flags)
                .ok_or_else(|| invalid(InvalidCode::Identity, "actions.rk", Some(i)))?,
        );
        let (cx, cy) = coordinates(cv_point);
        let (rx, ry) = coordinates(rk_point);
        let fields = [
            pallas::Base::from_repr(anchor_bytes).unwrap(),
            cx,
            cy,
            pallas::Base::from_repr(nf_raw).unwrap(),
            rx,
            ry,
            pallas::Base::from_repr(cmx_raw).unwrap(),
            pallas::Base::from(u64::from(flags.spends_enabled())),
            pallas::Base::from(u64::from(flags.outputs_enabled())),
            pallas::Base::from(u64::from(!flags.cross_address_enabled())),
        ];
        rows.push(
            fields
                .into_iter()
                .map(|x| hex::encode(x.to_repr()))
                .collect(),
        );
        sum += cv_point;
    }
    let proof = hex::decode(&bundle.proof).map_err(|_| "invalid proof hex")?;
    if proof.len() != Proof::expected_proof_size(bundle.actions.len()) {
        return Err(invalid(InvalidCode::ProofLength, "proof", None));
    }
    let proof = Proof::new(proof);
    let accepted = proof.verify(&VK, &instances).is_ok();
    Ok((
        sum,
        Receipt {
            role: "aggregateProof",
            index: None,
            args: Arguments::Proof {
                instances: rows,
                proof: hex::encode(proof.as_ref()),
            },
            accepted,
        },
    ))
}

fn check_binding(bundle: &Protocol, sum: pallas::Point) -> VerifyResult<([u8; 32], Receipt)> {
    let magnitude = pallas::Scalar::from(bundle.balance.unsigned_abs());
    let value = if bundle.balance < 0 {
        -magnitude
    } else {
        magnitude
    };
    let key_bytes = (sum - *VALUE_BASE * value).to_bytes();
    let key = VerificationKey::<Binding>::try_from(key_bytes).map_err(|_| "invalid binding key")?;
    let message = bytes::<32>(&bundle.binding.message)?;
    let signature = bytes::<64>(&bundle.binding.signature)?;
    let accepted = key
        .verify(&message, &RedSignature::<Binding>::from(signature))
        .is_ok();
    Ok((
        key_bytes,
        Receipt {
            role: "binding",
            index: None,
            args: Arguments::Signature {
                key: hex::encode(key_bytes),
                message: hex::encode(message),
                signature: hex::encode(signature),
            },
            accepted,
        },
    ))
}

pub fn verify(bundle: &Protocol, ironwood: bool) -> VerifyResult<([u8; 32], Vec<Receipt>)> {
    let mut keys = Vec::new();
    let (sum, proof) = check_proof(bundle, ironwood, Some(&mut keys))?;
    let mut receipts = Vec::with_capacity(keys.len() + 2);
    receipts.push(proof);
    for (index, ((rk, rk_raw), action)) in keys.into_iter().zip(&bundle.actions).enumerate() {
        let message = bytes::<32>(&action.auth.message)?;
        let signature = bytes::<64>(&action.auth.signature)?;
        #[cfg(all(test, feature = "fixture-factory"))]
        SPEND_AUTH_CHECKS.with(|count| count.set(count.get() + 1));
        let accepted = rk
            .verify(&message, &RedSignature::<SpendAuth>::from(signature))
            .is_ok();
        receipts.push(Receipt {
            role: "actionSignature",
            index: Some(index),
            args: Arguments::Signature {
                key: hex::encode(rk_raw),
                message: hex::encode(message),
                signature: hex::encode(signature),
            },
            accepted,
        });
    }
    let (derived, binding) = check_binding(bundle, sum)?;
    receipts.push(binding);
    Ok((derived, receipts))
}

/// Native observations only: there is no SpendAuth decision in this type.
pub(super) struct ProofAndBinding {
    pub(super) derived: [u8; 32],
    pub(super) calls: [Receipt; 2],
}

pub(super) fn verify_ironwood_residual(bundle: &Protocol) -> VerifyResult<ProofAndBinding> {
    let (sum, proof) = check_proof(bundle, true, None)?;
    // Preserve wire admission, not signature validity; the prepared caller
    // checks the actual SpendAuth records and binds them to the same job.
    for action in &bundle.actions {
        bytes::<32>(&action.auth.message)?;
        bytes::<64>(&action.auth.signature)?;
    }
    let (derived, binding) = check_binding(bundle, sum)?;
    Ok(ProofAndBinding {
        derived,
        calls: [proof, binding],
    })
}
