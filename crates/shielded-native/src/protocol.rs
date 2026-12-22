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

pub fn verify(bundle: &Protocol, ironwood: bool) -> VerifyResult<([u8; 32], Vec<Receipt>)> {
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
    let mut keys = Vec::with_capacity(bundle.actions.len());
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
        instances.push(
            Instance::from_parts(anchor, cv, nf, rk.clone(), cmx, flags)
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
        keys.push((rk, rk_raw));
    }
    let proof = hex::decode(&bundle.proof).map_err(|_| "invalid proof hex")?;
    if proof.len() != Proof::expected_proof_size(bundle.actions.len()) {
        return Err(invalid(InvalidCode::ProofLength, "proof", None));
    }
    let proof = Proof::new(proof);
    let accepted = proof.verify(&VK, &instances).is_ok();
    let mut receipts = Vec::with_capacity(keys.len() + 2);
    receipts.push(Receipt {
        role: "aggregateProof",
        index: None,
        args: Arguments::Proof {
            instances: rows,
            proof: hex::encode(proof.as_ref()),
        },
        accepted,
    });
    for (index, (rk, rk_raw)) in keys.into_iter().enumerate() {
        let action = &bundle.actions[index];
        let message = bytes::<32>(&action.auth.message)?;
        let signature = bytes::<64>(&action.auth.signature)?;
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
    receipts.push(Receipt {
        role: "binding",
        index: None,
        args: Arguments::Signature {
            key: hex::encode(key_bytes),
            message: hex::encode(message),
            signature: hex::encode(signature),
        },
        accepted,
    });
    Ok((key_bytes, receipts))
}
