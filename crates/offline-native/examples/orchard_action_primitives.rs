//! Request-indexed, out-of-circuit primitive interpretation for Action qualification.
//! This program never consumes an Action witness or evaluates an Action clause.

use std::{collections::HashSet, io, process::ExitCode};

use halo2_poseidon::{ConstantLength, Hash, P128Pow5T3};
use pasta_curves::{
    arithmetic::CurveExt,
    group::{ff::PrimeField, GroupEncoding},
    pallas,
};
use serde::Serialize;
use sinsemilla::{CommitDomain, HashDomain};

// The Pasta XMD domain suffix has 22 + len("pallas") bytes, and the complete
// domain must fit in one byte. CommitDomain appends "-r" for its blind base.
const GROUP_HASH_DOMAIN_MAX: usize = 255 - 22 - "pallas".len();

type Result<T, E = &'static str> = std::result::Result<T, E>;

fn field<F: PrimeField<Repr = [u8; 32]>>(encoded: &str) -> Result<F> {
    if encoded.len() != 64 || !encoded.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err("noncanonical LE32 encoding");
    }
    let mut repr = [0; 32];
    hex::decode_to_slice(encoded, &mut repr).map_err(|_| "noncanonical LE32 encoding")?;
    Option::from(F::from_repr(repr)).ok_or("noncanonical field element")
}

fn bits<'a>(encoded: &'a str, lengths: &[usize]) -> Result<impl Iterator<Item = bool> + 'a> {
    if !lengths.contains(&encoded.len()) || !encoded.bytes().all(|b| matches!(b, b'0' | b'1')) {
        return Err("invalid bit message");
    }
    Ok(encoded.bytes().map(|b| b == b'1'))
}

fn point(point: pallas::Point) -> String {
    hex::encode(point.to_bytes())
}

fn evaluate(key: &[String]) -> Result<Option<String>> {
    let (op, args) = key.split_first().ok_or("empty key")?;
    // protocol.tex concretegrouphashpallasandvesta, concretesinsemillacommit,
    // orchardmerklecrh, and the two-input Orchard PRF in concreteprfs.
    match (op.as_str(), args) {
        ("groupHash", [domain, message]) if domain.len() <= GROUP_HASH_DOMAIN_MAX => {
            Ok(Some(point(pallas::Point::hash_to_curve(domain)(message.as_bytes()))))
        }
        ("sinsemillaCommit", [domain, randomness, message])
            if domain.len() + 2 <= GROUP_HASH_DOMAIN_MAX =>
        {
            let randomness = field::<pallas::Scalar>(randomness)?;
            let message = bits(message, &[510, 1086])?;
            let result = Option::from(CommitDomain::new(domain).commit(message, &randomness));
            Ok(result.map(point))
        }
        ("sinsemillaHashToPoint", [domain, message]) => {
            let message = bits(message, &[520])?;
            let result = Option::from(HashDomain::new(domain).hash_to_point(message));
            Ok(result.map(point))
        }
        ("poseidon", [nk, rho]) => {
            let input = [field::<pallas::Base>(nk)?, field::<pallas::Base>(rho)?];
            let result = Hash::<_, P128Pow5T3, ConstantLength<2>, 3, 2>::init().hash(input);
            Ok(Some(hex::encode(result.to_repr())))
        }
        _ => Err("invalid primitive key"),
    }
}

#[derive(Serialize)]
struct Row<'a> {
    key: &'a [String],
    result: Option<String>,
}

fn run() -> Result<()> {
    let requests: Vec<Vec<String>> =
        serde_json::from_reader(io::stdin().lock()).map_err(|_| "invalid request JSON")?;
    let mut seen = HashSet::with_capacity(requests.len());
    let results = requests
        .iter()
        .map(|key| {
            if !seen.insert(key) {
                return Err("duplicate primitive key");
            }
            Ok(Row { key, result: evaluate(key)? })
        })
        .collect::<Result<Vec<_>>>()?;
    serde_json::to_writer(io::stdout().lock(), &results).map_err(|_| "could not write results")
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("Action primitives: {reason}");
            ExitCode::FAILURE
        }
    }
}
