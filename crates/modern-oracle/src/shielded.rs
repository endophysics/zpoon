//! Experimental V7 shielded primitive verification. Adapted from the local
//! shielded-native verifier; projections and digests are supplied by the caller,
//! not recomputed or validated as a complete transaction by this API.
mod types {
    use serde::{Deserialize, Serialize};

    pub type Result<T, E = String> = std::result::Result<T, E>;

    pub fn bytes<const N: usize>(hex: &str) -> Result<[u8; N]> {
        let mut out = [0; N];
        hex::decode_to_slice(hex, &mut out).map_err(|_| format!("expected {N} bytes"))?;
        Ok(out)
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub struct Signature {
        pub message: String,
        pub signature: String,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub struct Spend {
        pub cv: String,
        pub nf: String,
        pub rk: String,
        pub proof: String,
        pub auth: Signature,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub struct Output {
        pub cv: String,
        pub cmu: String,
        pub epk: String,
        pub proof: String,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub struct Sapling {
        pub balance: i64,
        pub anchor: Option<String>,
        pub spends: Vec<Spend>,
        pub outputs: Vec<Output>,
        pub binding: Signature,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub struct Action {
        pub cv: String,
        pub nf: String,
        pub rk: String,
        pub cmx: String,
        pub epk: String,
        pub auth: Signature,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub struct Protocol {
        pub balance: i64,
        pub anchor: String,
        pub flags: u8,
        pub actions: Vec<Action>,
        pub proof: String,
        pub binding: Signature,
    }

    #[derive(Serialize)]
    #[serde(tag = "kind", rename_all = "camelCase")]
    pub enum Arguments {
        Proof {
            instances: Vec<Vec<String>>,
            proof: String,
        },
        Signature {
            key: String,
            message: String,
            signature: String,
        },
    }

    #[derive(Serialize)]
    pub struct Receipt {
        pub role: &'static str,
        pub index: Option<usize>,
        pub args: Arguments,
        pub accepted: bool,
    }
}
mod sapling {
    use std::sync::LazyLock;

    use bellman::gadgets::multipack;
    use bls12_381::{Bls12, Scalar};
    use ff::PrimeField;
    use groth16::{prepare_verifying_key, verify_proof, PreparedVerifyingKey, Proof, VerifyingKey};
    use group::{Curve, GroupEncoding};
    use sapling_crypto::constants::VALUE_COMMITMENT_VALUE_GENERATOR;

    use super::types::{bytes, Arguments, Receipt, Result, Sapling, Signature};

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
            let packed =
                multipack::compute_multipacking::<Scalar>(&multipack::bytes_to_bits_le(&nf));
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
}
mod protocol {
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

    use super::types::{bytes, Arguments, Protocol, Receipt, Result};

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
                Instance::from_parts(anchor, cv, nf, rk.clone(), cmx, flags)
                    .ok_or("identity rk")?,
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
        let key =
            VerificationKey::<Binding>::try_from(key_bytes).map_err(|_| "invalid binding key")?;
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
}

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct SourceContext {
    bytes: String,
    start: String,
    limit: String,
    epoch: String,
    spent_coins: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    pool: Pool,
    revision: String,
    bundle: Value,
    source_context: SourceContext,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Pool {
    Sapling,
    Orchard,
    Ironwood,
}

pub(super) fn observe(input: Value) -> anyhow::Result<Value> {
    let input: Input = serde_json::from_value(input)?;
    let (pool, result) = match input.pool {
        Pool::Sapling => {
            let bundle: types::Sapling = serde_json::from_value(input.bundle.clone())?;
            if input.revision != "Sapling" {
                return Ok(json!({"status":"unsupported", "stage":"revision"}));
            }
            ("sapling", sapling::verify(&bundle))
        }
        Pool::Orchard | Pool::Ironwood => {
            let bundle: types::Protocol = serde_json::from_value(input.bundle.clone())?;
            if input.revision != "PostNu6_3" {
                return Ok(json!({"status":"unsupported", "stage":"revision"}));
            }
            let ironwood = matches!(input.pool, Pool::Ironwood);
            (
                if ironwood { "ironwood" } else { "orchard" },
                protocol::verify(&bundle, ironwood),
            )
        }
    };
    let (derived, calls) = result.map_err(|e| anyhow::anyhow!("shielded verifier: {e}"))?;
    Ok(
        json!({"status":"ok", "pool":pool, "revision":input.revision,
        "source_context":input.source_context, "bundle":input.bundle,
        "derived":hex::encode(derived), "calls":calls}),
    )
}
