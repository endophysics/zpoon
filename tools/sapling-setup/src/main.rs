mod check;
mod wire;

#[cfg(test)]
mod tests;

use std::{env, fs::File, io::{self, Read, Write}, path::Path, process::ExitCode};

use anyhow::{bail, ensure, Context, Result};
use bls12_381::{G2Affine, G2Projective};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use crate::wire::Shape;

const USAGE: &str = "usage: sapling-setup verify <spend|output|sprout> <packet-dir> <basis-dir>\n       sapling-setup transcript <spend|output|sprout> <packet-dir>\n       sapling-setup matrix <spend|output|sprout> <packet-dir> <historical-capture-dir>";

#[derive(Clone, Copy)]
struct Pin {
    bytes: usize,
    sha256: &'static str,
}

const SMALL_BASIS: Pin = Pin { bytes: 1440, sha256: "0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0" };

struct Role {
    name: &'static str,
    params_file: &'static str,
    shape: Shape,
    matrix: Pin,
    params: Pin,
    vk: Pin,
    basis: Pin,
}

const SPEND: Role = Role {
    name: "spend",
    params_file: "sapling-spend.params",
    shape: Shape { tag: 0, primary: 8, aux: 98638, rows: 98785, a: 85390, b: 61300, contributions: 97 },
    matrix: Pin { bytes: 24295049, sha256: "40df6ee9d33970dd05acdeb817715e910c806c751a4110dbad45f26c33938c6b" },
    params: Pin { bytes: 47958396, sha256: "8e48ffd23abb3a5fd9c5589204f32d9c31285a04b78096ba40a79b75677efc13" },
    vk: Pin { bytes: 1636, sha256: "e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869" },
    basis: Pin { bytes: 75497760, sha256: "1bb2de121836af52ab572d16a4310f2d6ef7bf1015398266786dd123ef1ca1e2" },
};

const OUTPUT: Role = Role {
    name: "output",
    params_file: "sapling-output.params",
    shape: Shape { tag: 1, primary: 6, aux: 7821, rows: 7833, a: 6298, b: 4850, contributions: 97 },
    matrix: Pin { bytes: 1480629, sha256: "007721a9218fbe9fc4108a9bcc1838cdeab1fbd75e03168fd1d54c1523f267a4" },
    params: Pin { bytes: 3592860, sha256: "2f0ebbcbb9bb0bcffe95a397e7eba89c29eb4dde6191c339db88570e3f3fb0e4" },
    vk: Pin { bytes: 1444, sha256: "d7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c" },
    basis: Pin { bytes: 4718880, sha256: "a20e6c6a9934dc43f7d77121ee6214c7ee564789d1b9736174d881091da11387" },
};

const SPROUT: Role = Role {
    name: "sprout",
    params_file: "sprout-groth16.params",
    shape: Shape { tag: 2, primary: 10, aux: 1_956_940, rows: 1_989_095, a: 1_956_950, b: 515_309, contributions: 97 },
    matrix: Pin { bytes: 491_661_641, sha256: "0471baa2cd78a4fbc7c8b135f779e1b2e310b9a12d168ad693b38552b3154bd1" },
    params: Pin { bytes: 725_523_612, sha256: "b685d700c60328498fbde589c8c7c484c722b788b265b72af448a5bf0ee55b50" },
    vk: Pin { bytes: 1_828, sha256: "4f8894d5456596e912d8a55c138c155f338131ea4ec747847b5dd6dba5efabdc" },
    basis: Pin { bytes: 1_207_959_840, sha256: "90bf83253252120d8162c3c68687ef4c7da94127e2d67683c94a61ac4b471182" },
};

impl Role {
    fn parse(name: &str) -> Option<Self> {
        match name {
            "spend" => Some(SPEND),
            "output" => Some(OUTPUT),
            "sprout" => Some(SPROUT),
            _ => None,
        }
    }

    fn observation_format(&self) -> &'static str {
        if self.name == SPROUT.name { "zpoon-sprout-setup-origin-v1" }
        else { "zpoon-sapling-setup-origin-v1" }
    }
}

fn sha(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn read_input(path: &Path, bound: usize) -> Result<Vec<u8>> {
    let file = File::open(path).with_context(|| format!("opening {}", path.display()))?;
    let limit = bound as u64 + 1;
    let size = file.metadata().with_context(|| format!("measuring {}", path.display()))?.len();
    let mut bytes = Vec::with_capacity(size.min(limit) as usize);
    file.take(limit).read_to_end(&mut bytes)
        .with_context(|| format!("reading {}", path.display()))?;
    Ok(bytes)
}

fn read_pin(dir: &Path, name: &str, p: Pin) -> Result<Vec<u8>> {
    let bytes = read_input(&dir.join(name), p.bytes)?;
    ensure!(bytes.len() == p.bytes, "{name}: expected {} original bytes", p.bytes);
    ensure!(sha(&bytes) == p.sha256, "{name}: SHA256 does not match the selected original");
    Ok(bytes)
}

fn identity(pin: Pin) -> Value {
    json!({"bytes": pin.bytes, "sha256": pin.sha256})
}

fn verify(role: Role, packet: &Path, basis_dir: &Path) -> Result<Value> {
    let s = role.shape;
    let n = s.domain();
    let basis_name = format!("phase1radix2m{}", n.trailing_zeros());
    let b_raw = read_pin(basis_dir, &basis_name, role.basis)?;
    let b = wire::basis(&b_raw, n).context("role-sized phase-one basis admission")?;
    drop(b_raw);
    let aux_basis = read_pin(basis_dir, "phase1radix2m1", SMALL_BASIS)?;
    let m1 = wire::basis(&aux_basis, 2).context("radix-2 auxiliary basis admission")?;
    let tau = G2Affine::from(G2Projective::from(m1.v[0]) - m1.v[1]);
    ensure!((m1.alpha, m1.beta1, m1.beta2) == (b.alpha, b.beta1, b.beta2), "m1 fixed basis key mismatch");

    let matrix_raw = read_pin(packet, &format!("{}.r1cs", role.name), role.matrix)?;
    let terms = wire::matrix(&matrix_raw, s).context("selected matrix admission")?;
    drop(matrix_raw);
    let raw = read_pin(packet, role.params_file, role.params)?;
    let vk = read_pin(packet, &format!("{}.vk", role.name), role.vk)?;
    let p = wire::parameters(&raw, &vk, s).context("full parameter admission")?;
    let phase2 = check::transcript(&p.transcript, p.key.delta1, p.key.delta2)?;
    check::check_basis(&m1, 2, tau).context("radix-2 auxiliary basis consistency")?;
    check::check_basis(&b, n, tau).context("phase-one basis consistency")?;
    let ws = check::columns(&terms, &b, s.primary + s.aux);
    drop(terms);
    check::check_queries(&b, &p, &ws, s).context("ordered query consistency")?;
    ensure!(check::initial_root(&b, &p, &ws, s) == *p.transcript.root,
            "reconstructed initial parameter hash differs from original phase-two transcript root");

    Ok(json!({
        "format": role.observation_format(), "check": "full-native-association", "role": role.name,
        "matrix": identity(role.matrix), "parameters": identity(role.params), "key": identity(role.vk),
        "basis": {"file": basis_name, "identity": identity(role.basis), "auxiliary": identity(SMALL_BASIS),
                  "tauG2": hex::encode(tau.to_uncompressed()), "evaluationsPerBasis": n, "h": n-1},
        "matrixShape": {"primaryIncludingConstant": s.primary, "aux": s.aux, "rowsIncludingDensity": s.rows,
                        "densityRows": s.primary, "paddedRows": n-s.rows},
        "orderedCore": {"fixedKey": 6, "ic": s.primary, "h": p.h.len(), "l": p.l.len(),
                        "a": p.a.len(), "bG1": p.b1.len(), "bG2": p.b2.len()},
        "phase2": phase2
    }))
}

fn transcript(role: Role, packet: &Path) -> Result<Value> {
    let raw = read_pin(packet, role.params_file, role.params)?;
    let vk = read_pin(packet, &format!("{}.vk", role.name), role.vk)?;
    let (d1, d2, t) = wire::transcript_only(&raw, &vk, role.shape).context("transcript framing")?;
    Ok(json!({"format": role.observation_format(), "check": "phase2-transcript-only", "role": role.name,
        "parameters": identity(role.params), "key": identity(role.vk), "phase2": check::transcript(&t, d1, d2)?}))
}

fn matrix(role: Role, packet: &Path, historical: &Path) -> Result<Value> {
    let name = format!("{}.r1cs", role.name);
    let sdk = read_pin(packet, &name, role.matrix)?;
    let capture = read_input(&historical.join(&name), 2 * role.matrix.bytes)?;
    ensure!(capture.len() <= 2 * role.matrix.bytes, "historical capture exceeds supported size");
    let byte_identical = sdk == capture;
    ensure!(role.name != SPROUT.name || byte_identical,
            "historical Sprout capture is not byte-identical to the selected matrix");
    // Always check format, including indices and density, even if exact bytes agree.
    let selected = wire::matrix(&sdk, role.shape).context("selected matrix")?;
    if !byte_identical {
        let archived = wire::matrix(&capture, role.shape).context("historical capture matrix")?;
        let first = selected.iter().zip(&archived).position(|(a, b)| a != b);
        if let Some(i) = first {
            bail!("historical normalized term {i} differs: selected {:?}, archived {:?}", selected[i], archived[i]);
        }
        ensure!(selected.len() == archived.len(), "historical normalized term count differs");
    }
    Ok(json!({"format":role.observation_format(), "check":"historical-matrix-comparison", "role":role.name,
        "matrix":identity(role.matrix), "historicalCapture":{"sha256":sha(&capture),"bytes":capture.len()},
        "byteIdentical":byte_identical, "orderedNormalizedTerms":selected.len()}))
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let mode = args.first().and_then(|a| a.to_str());
    let role = args.get(1).and_then(|a| a.to_str()).and_then(Role::parse);
    let result = match (mode, role, args.len()) {
        (Some("verify"), Some(role), 4) => verify(role, Path::new(&args[2]), Path::new(&args[3])),
        (Some("matrix"), Some(role), 4) => matrix(role, Path::new(&args[2]), Path::new(&args[3])),
        (Some("transcript"), Some(role), 3) => transcript(role, Path::new(&args[2])),
        _ => { eprintln!("{USAGE}"); return ExitCode::from(2); }
    };
    match result {
        Ok(result) => {
            let mut out = io::stdout().lock();
            if let Err(e) = serde_json::to_writer_pretty(&mut out, &result).and_then(|()| {
                out.write_all(b"\n").and_then(|()| out.flush()).map_err(serde_json::Error::io)
            }) {
                eprintln!("writing observation: {e}");
                return ExitCode::from(2);
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            if e.downcast_ref::<io::Error>().is_some() {
                eprintln!("operational failure: {e:#}"); ExitCode::from(2)
            } else {
                eprintln!("invalid public setup input: {e:#}"); ExitCode::from(1)
            }
        }
    }
}
