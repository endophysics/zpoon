//! Proof-only conformance pilot, not a transaction verifier or batch actor.
//! stdin: one JSON request per proof occurrence; stdout: keys, then one
//! individual Groth16 result and one same-proof wrong-input result per request.
use bellman::{gadgets::multipack, VerificationError};
use bls12_381::{Bls12, Scalar};
use group::Curve;
use groth16::{prepare_verifying_key, verify_proof, PreparedVerifyingKey, Proof, VerifyingKey};
use sapling_crypto::{note::ExtractedNoteCommitment, value::ValueCommitment};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{self, BufRead, Read},
    path::Path,
};

type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;

struct KeySpec {
    role: &'static str,
    ic: usize,
    size: u64,
    parameter_sha256: &'static str,
    parameter_blake2b: &'static str,
    vk_sha256: &'static str,
}

const SPEND: KeySpec = KeySpec {
    role: "spend",
    ic: 8,
    size: 47_958_396,
    parameter_sha256: "8e48ffd23abb3a5fd9c5589204f32d9c31285a04b78096ba40a79b75677efc13",
    parameter_blake2b: "8270785a1a0d0bc77196f000ee6d221c9c9894f55307bd9357c3f0105d31ca63991ab91324160d8f53e2bbd3c2633a6eb8bdf5205d822e7f3f73edac51b2b70c",
    vk_sha256: "e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869",
};
const OUTPUT: KeySpec = KeySpec {
    role: "output",
    ic: 6,
    size: 3_592_860,
    parameter_sha256: "2f0ebbcbb9bb0bcffe95a397e7eba89c29eb4dde6191c339db88570e3f3fb0e4",
    parameter_blake2b: "657e3d38dbb5cb5e7dd2970e8b03d69b4787dd907285b5a7f0790dcc8072f60bf593b32cc2d1c030e00ff5ae64bf84c5c3beb84ddc841d48264b4a171744d028",
    vk_sha256: "d7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c",
};

fn sha256(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn load_key(dir: &Path, spec: &KeySpec) -> Result<(PreparedVerifyingKey<Bls12>, Value)> {
    const COUNT: usize = 3 * 96 + 3 * 192;
    let mut prefix = vec![0; COUNT + 4 + 96 * spec.ic];
    let mut file = fs::File::open(dir.join(format!("sapling-{}.params", spec.role)))?;
    if file.metadata()?.len() != spec.size {
        return Err(format!("{} parameter size differs", spec.role).into());
    }
    file.read_exact(&mut prefix)?;
    let mut sha = Sha256::new();
    let mut blake = blake2b_simd::State::new();
    sha.update(&prefix);
    blake.update(&prefix);
    let mut buf = [0; 64 * 1024];
    let mut size = prefix.len() as u64;
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        size += n as u64;
        sha.update(&buf[..n]);
        blake.update(&buf[..n]);
    }
    let parameter_sha256 = hex::encode(sha.finalize());
    let parameter_blake2b = blake.finalize().to_hex();
    let vk_sha256 = sha256(&prefix);
    if size != spec.size
        || parameter_sha256 != spec.parameter_sha256
        || parameter_blake2b.as_str() != spec.parameter_blake2b
        || vk_sha256 != spec.vk_sha256
        || u32::from_be_bytes(prefix[COUNT..COUNT + 4].try_into()?) as usize != spec.ic
    {
        return Err(format!("{} parameter/VK pin differs", spec.role).into());
    }
    let mut bytes = &prefix[..];
    let vk = VerifyingKey::<Bls12>::read(&mut bytes)?;
    if !bytes.is_empty() || vk.ic.len() != spec.ic {
        return Err("SDK did not consume the exact expected VK".into());
    }
    Ok((prepare_verifying_key(&vk), json!({
        "role":spec.role, "parameterSize":size,
        "parameterSha256":parameter_sha256, "parameterBlake2b":parameter_blake2b.as_str(),
        "vkSha256":vk_sha256, "vkSize":prefix.len(), "icCount":vk.ic.len(),
    })))
}

#[derive(Deserialize)]
#[serde(tag = "role", rename_all = "lowercase")]
enum Statement {
    Spend { cv: String, rk: String, anchor: String, nullifier: String },
    Output { cv: String, cmu: String, epk: String },
}

#[derive(Deserialize)]
struct Request {
    id: String,
    proof: String,
    inputs: Vec<String>,
    #[serde(flatten)]
    statement: Statement,
}

fn word(hex: &str) -> Result<[u8; 32]> {
    let mut out = [0; 32];
    hex::decode_to_slice(hex, &mut out)?;
    Ok(out)
}

fn scalar(bytes: &[u8; 32]) -> Result<Scalar> {
    Option::from(Scalar::from_bytes(bytes)).ok_or_else(|| "noncanonical Fr scalar".into())
}

fn point(hex: &str) -> Result<jubjub::AffinePoint> {
    let p = Option::<jubjub::AffinePoint>::from(jubjub::AffinePoint::from_bytes(word(hex)?))
        .ok_or("invalid Jubjub encoding")?;
    if p.is_small_order().into() {
        return Err("small-order Jubjub point".into());
    }
    Ok(p)
}

fn commitment(hex: &str) -> Result<jubjub::AffinePoint> {
    let cv = Option::<ValueCommitment>::from(ValueCommitment::from_bytes_not_small_order(&word(hex)?))
        .ok_or("invalid value commitment")?;
    Ok(cv.as_inner().to_affine())
}

impl Statement {
    // Same typed field operations and order as sapling-crypto 0.9.0 verifier.rs.
    fn inputs(&self) -> Result<Vec<Scalar>> {
        match self {
            Self::Spend { cv, rk, anchor, nullifier } => {
                let rk = point(rk)?;
                let cv = commitment(cv)?;
                let anchor = scalar(&word(anchor)?)?;
                let nf = multipack::compute_multipacking::<Scalar>(&multipack::bytes_to_bits_le(&word(nullifier)?));
                Ok(vec![rk.get_u(), rk.get_v(), cv.get_u(), cv.get_v(), anchor, nf[0], nf[1]])
            }
            Self::Output { cv, cmu, epk } => {
                let cv = commitment(cv)?;
                let epk = point(epk)?;
                let cmu = Option::<ExtractedNoteCommitment>::from(ExtractedNoteCommitment::from_bytes(&word(cmu)?))
                    .ok_or("invalid extracted note commitment")?;
                Ok(vec![cv.get_u(), cv.get_v(), epk.get_u(), epk.get_v(), scalar(&cmu.to_bytes())?])
            }
        }
    }
}

fn observe(request: Request, spend: &PreparedVerifyingKey<Bls12>, output: &PreparedVerifyingKey<Bls12>) -> Result<Value> {
    let (role, key) = match &request.statement {
        Statement::Spend { .. } => ("spend", spend),
        Statement::Output { .. } => ("output", output),
    };
    let rows = request.inputs.iter().map(|x| scalar(&word(x)?)).collect::<Result<Vec<_>>>()?;
    if rows != request.statement.inputs()? {
        return Err("supplied rows differ from SDK field derivation".into());
    }
    let mut proof = [0; 192];
    hex::decode_to_slice(&request.proof, &mut proof)?;
    let parsed = Proof::<Bls12>::read(&proof[..])?;
    verify_proof(key, &parsed, &rows)?;
    let mut changed = rows;
    changed[0] += Scalar::from(1u64);
    if !matches!(verify_proof(key, &parsed, &changed), Err(VerificationError::InvalidProof)) {
        return Err("wrong-input control did not reach InvalidProof".into());
    }
    Ok(json!({
        "id":request.id, "role":role, "proofSha256":sha256(&proof),
        "inputs":request.inputs, "decoded":true, "verification":"valid",
        "wrongInput":{"index":0,"value":hex::encode(changed[0].to_bytes()),"verification":"InvalidProof"},
    }))
}

fn main() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let dir = args.next().ok_or("usage: sapling-groth16-observe PARAMETER_DIR < requests.jsonl")?;
    if args.next().is_some() {
        return Err("expected only the parameter directory".into());
    }
    let (spend, spend_id) = load_key(Path::new(&dir), &SPEND)?;
    let (output, output_id) = load_key(Path::new(&dir), &OUTPUT)?;
    println!("{}", json!({"schemaVersion":1,"method":"groth16::verify_proof","keys":[spend_id,output_id]}));
    for line in io::stdin().lock().lines() {
        let request = serde_json::from_str(&line?)?;
        println!("{}", observe(request, &spend, &output)?);
    }
    Ok(())
}
