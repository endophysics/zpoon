#!/usr/bin/env python3
"""Regenerate the pinned production key without a proof, then compare the Lean material."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess as sp
import tarfile
import tomllib

ROOT = Path(__file__).resolve().parents[3]
LOCK = ROOT / 'crates/offline-native/Cargo.lock'
PINS = Path(__file__).with_name('reuse.json')
LEAN = ROOT / 'tools/ironwood/clients/DeploymentCapture.lean'

# These values are consumed by the verifier but omitted from vk.pinned().
HALO2_EXPORT = r'''
impl<C: CurveAffine> VerifyingKey<C> {
    /// Export the verifier's implicit circuit geometry for the deployment audit.
    pub fn deployment_geometry(&self) -> [usize; 5] {
        let chunk = self.cs_degree - 2;
        let columns = self.cs.permutation.get_columns();
        [self.cs.blinding_factors(), chunk, self.get_domain().get_quotient_poly_degree(),
         columns.chunks(chunk).len(), columns.len()]
    }
}
'''

# Read-only export attached inside Orchard's circuit module to reach the two
# private fields of the actual SDK key. No changes to keygen or Vesta parameters.
EXPORT = r'''
/// Export the production verification key and public parameters for a deployment audit.
pub fn export_deployment(dir: &std::path::Path) -> std::io::Result<()> {
    use crate::bundle::BundleVersion;
    use group::ff::PrimeField;
    use halo2_proofs::transcript::{Challenge255, Transcript};
    use std::{fs, io};

    #[derive(Default)]
    struct KeyScalar(Option<pallas::Base>);
    impl Transcript<vesta::Affine, Challenge255<vesta::Affine>> for KeyScalar {
        fn squeeze_challenge(&mut self) -> Challenge255<vesta::Affine> {
            panic!("the key must absorb a scalar, not squeeze a challenge")
        }
        fn common_point(&mut self, _: vesta::Affine) -> io::Result<()> {
            Err(io::Error::other("the key must not absorb a point"))
        }
        fn common_scalar(&mut self, scalar: pallas::Base) -> io::Result<()> {
            if self.0.replace(scalar).is_some() {
                return Err(io::Error::other("the key absorbed more than one scalar"));
            }
            Ok(())
        }
    }

    let selected = OrchardCircuitVersion::PostNu6_3;
    assert_eq!(BundleVersion::orchard_v3().circuit_version(), selected);
    assert_eq!(BundleVersion::ironwood_v3().circuit_version(), selected);
    assert_eq!(BundleVersion::orchard_v2().circuit_version(), OrchardCircuitVersion::FixedPostNu6_2);
    let key = VerifyingKey::build(selected);
    key.params.write(&mut fs::File::create(dir.join("params.bin"))?)?;
    fs::write(dir.join("description.txt"), format!("{:?}", key.vk.pinned()))?;
    let [blind, chunk, quotient, sets, columns] = key.vk.deployment_geometry();
    fs::write(dir.join("geometry.txt"), format!("{blind} {chunk} {quotient} {sets} {columns}"))?;
    fs::write(dir.join("delta.bin"), pallas::Base::DELTA.to_repr().as_ref())?;
    let mut repr = KeyScalar::default();
    key.vk.hash_into(&mut repr)?;
    fs::write(dir.join("transcript.bin"), repr.0.ok_or_else(||
        io::Error::other("the key did not absorb its scalar"))?.to_repr().as_ref())
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def registry_entries(path):
    entries = tomllib.loads(path.read_text())['package']
    return {(p['name'], p['version']): p.get('checksum') for p in entries}


def tool(argv, cwd):
    sp.run(argv, cwd=cwd, check=True)


def capture(orchard_archive, halo2_archive, out):
    pins = json.loads(PINS.read_text())
    registry, selected = pins['registry'], pins['build']['selectedKey']
    crates = {'orchard': orchard_archive, 'halo2_proofs': halo2_archive}
    locked = registry_entries(LOCK)
    for name, archive in crates.items():
        pin = registry[name]
        require(digest(archive.read_bytes()) == pin['archiveSha256'], f'wrong {name} crate bytes')
        require(locked[name, pin['version']] == pin['archiveSha256'], f'{name} production lock changed')

    out.mkdir()
    native = out / 'native'
    native.mkdir()
    for archive in crates.values():
        with tarfile.open(archive) as src:
            src.extractall(out, filter='data')
    orchard_dir = f"orchard-{registry['orchard']['version']}"
    halo2_dir = f"halo2_proofs-{registry['halo2_proofs']['version']}"
    with (out / orchard_dir / 'src/circuit.rs').open('a') as f:
        f.write(EXPORT)
    with (out / halo2_dir / 'src/plonk.rs').open('a') as f:
        f.write(HALO2_EXPORT)
    (out / 'src').mkdir()
    (out / 'src/main.rs').write_text('''fn main() -> std::io::Result<()> {
    orchard::circuit::export_deployment(std::path::Path::new("native"))
}
''')
    (out / 'Cargo.toml').write_text(f'''[package]
name = "ironwood-deployment-capture"
version = "0.1.0"
edition = "2021"

[dependencies]
orchard = {{ path = "{orchard_dir}" }}

[patch.crates-io]
halo2_proofs = {{ path = "{halo2_dir}" }}
''')
    shutil.copyfile(LOCK, out / 'Cargo.lock')
    # Cargo prunes the production lock to this small driver. Check that the selected
    # registry objects are the exact production objects before executing it.
    tool(['cargo', '+1.100.0', 'build', '--offline', '--release', '--jobs', '2',
          '--target-dir', str(out / 'target')], out)
    captured = registry_entries(out / 'Cargo.lock')
    local = {(name, registry[name]['version']) for name in crates}
    local.add(('ironwood-deployment-capture', '0.1.0'))
    require({key for key, checksum in captured.items() if checksum is None} == local,
            'unexpected local dependency in capture')
    for key, checksum in captured.items():
        if key not in local:
            require(locked.get(key) == checksum, f'capture dependency differs from production: {key}')
    tool([out / 'target/release/ironwood-deployment-capture'], out)
    lean = out / 'lean'
    lean.mkdir()
    tool(['lake', '--offline', '--no-ansi', '--fail-fast', 'build',
          '+Zcash.Primitives.Ironwood.PostNu63'], ROOT / 'lean')
    tool(['lake', 'env', 'lean', '--run', str(LEAN), str(lean)], ROOT / 'lean')
    print(json.dumps(compare(out, selected), sort_keys=True))


def compare(out, selected):
    native, lean = out / 'native', out / 'lean'
    # Halo2 Params::write orders k, all g, all g_lagrange, w, u. Compare exactly
    # the material Lean consumes, not a digest of data Lean never reads.
    params = (native / 'params.bin').read_bytes()
    k = int.from_bytes(params[:4], 'little')
    require(k == selected['k'] and len(params) == selected['paramsBytes'] == 4 + 32 * (2 * (1 << k) + 2),
            'wrong native domain or parameter framing')
    fingerprint = hashlib.blake2b(params, digest_size=32).hexdigest()
    require(fingerprint == selected['paramsBlake2b256'], 'native public parameters differ from selected key record')
    monomial_end = 4 + 32 * (1 << k)
    require((lean / 'k-monomial.bin').read_bytes() == params[:monomial_end], 'Lean domain or monomial generators differ')
    require((lean / 'lagrange-prefix.bin').read_bytes() == params[monomial_end:monomial_end + 32 * 10],
            'Lean instance commitments use a different Lagrange prefix')
    require((lean / 'wu.bin').read_bytes() == params[-64:], 'Lean blinding or inner-product generator differs')
    description = (native / 'description.txt').read_bytes()
    require((lean / 'description.txt').read_bytes() == description, 'Lean pinned key description differs')
    geometry = (native / 'geometry.txt').read_bytes()
    require((lean / 'geometry.txt').read_bytes() == geometry, 'Lean implicit circuit geometry differs')
    delta = (native / 'delta.bin').read_bytes()
    require((lean / 'delta.bin').read_bytes() == delta, 'Lean permutation delta differs')
    transcript = (native / 'transcript.bin').read_bytes()
    require((lean / 'transcript.bin').read_bytes() == transcript == bytes.fromhex(selected['vkTranscript']),
            'Lean or native key transcript scalar differs from selected key record')
    return {'revision': selected['revision'], 'k': k, 'monomialGenerators': 1 << k, 'lagrangePrefix': 10,
            'descriptionSha256': digest(description), 'paramsSha256': digest(params),
            'geometry': list(map(int, geometry.split())), 'delta': delta.hex(),
            'paramsBlake2b256': fingerprint, 'vkTranscript': transcript.hex()}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('orchard_crate', type=Path, help='authenticated orchard-0.16.0.crate')
    p.add_argument('halo2_crate', type=Path, help='authenticated halo2_proofs-0.4.1.crate')
    p.add_argument('out', type=Path, help='fresh scratch directory')
    args = p.parse_args()
    capture(args.orchard_crate.resolve(), args.halo2_crate.resolve(), args.out.resolve())
