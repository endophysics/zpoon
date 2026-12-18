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

use crate::types::{bytes, Arguments, Protocol, Receipt, Result};

static VK: LazyLock<VerifyingKey> =
    LazyLock::new(|| VerifyingKey::build(OrchardCircuitVersion::PostNu6_3));
static VALUE_BASE: LazyLock<pallas::Point> =
    LazyLock::new(|| pallas::Point::hash_to_curve("z.cash:Orchard-cv")(b"v"));

fn point(raw: [u8; 32], name: &str) -> Result<pallas::Point> {
    Option::from(pallas::Point::from_bytes(&raw)).ok_or_else(|| format!("invalid {name} point"))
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

pub fn verify(bundle: &Protocol, ironwood: bool) -> Result<([u8; 32], Vec<Receipt>)> {
    if bundle.actions.is_empty() || bundle.actions.len() > u16::MAX as usize {
        return Err("invalid Action count".into());
    }
    let version = if ironwood {
        BundleVersion::ironwood_v3()
    } else {
        BundleVersion::orchard_v3()
    };
    let flags = Flags::from_byte(bundle.flags, version).ok_or("invalid protocol flags")?;
    let anchor_bytes = bytes::<32>(&bundle.anchor)?;
    let anchor = Option::from(Anchor::from_bytes(anchor_bytes)).ok_or("invalid anchor")?;
    let mut instances = Vec::with_capacity(bundle.actions.len());
    let mut rows = Vec::with_capacity(bundle.actions.len());
    let mut keys = Vec::with_capacity(bundle.actions.len());
    let mut sum = pallas::Point::identity();
    for action in &bundle.actions {
        let cv_raw = bytes::<32>(&action.cv)?;
        let nf_raw = bytes::<32>(&action.nf)?;
        let rk_raw = bytes::<32>(&action.rk)?;
        let cmx_raw = bytes::<32>(&action.cmx)?;
        let epk_raw = bytes::<32>(&action.epk)?;
        let cv_point = point(cv_raw, "cv")?;
        let rk_point = point(rk_raw, "rk")?;
        let epk = point(epk_raw, "epk")?;
        if bool::from(rk_point.is_identity()) || bool::from(epk.is_identity()) {
            return Err("identity Action rk or epk".into());
        }
        let cv = Option::from(ValueCommitment::from_bytes(&cv_raw)).ok_or("invalid cv")?;
        let nf = Option::from(Nullifier::from_bytes(&nf_raw)).ok_or("invalid nullifier")?;
        let cmx =
            Option::from(ExtractedNoteCommitment::from_bytes(&cmx_raw)).ok_or("invalid cmx")?;
        let rk = VerificationKey::<SpendAuth>::try_from(rk_raw).map_err(|_| "invalid rk")?;
        instances.push(
            Instance::from_parts(anchor, cv, nf, rk.clone(), cmx, flags).ok_or("identity rk")?,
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
        return Err("invalid aggregate proof length".into());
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
