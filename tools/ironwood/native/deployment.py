#!/usr/bin/env python3
"""Regenerate the pinned production key without a proof, then compare the Lean material."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess as sp
import tarfile
import tomllib

ROOT = Path(__file__).resolve().parents[3]
LOCK = ROOT / 'crates/offline-native/Cargo.lock'
PINS = Path(__file__).with_name('reuse.json')
LEAN = ROOT / 'tools/ironwood/clients/DeploymentCapture.lean'
MATERIAL = ROOT / 'lean/Zcash/Primitives/Ironwood/Deployment/EarlierCapture.lean'
REVISIONS = ('InsecurePreNu6_2', 'FixedPostNu6_2', 'PostNu6_3')

# These values are consumed by the verifier but omitted from vk.pinned().
HALO2_EXPORT = r'''
impl<C: CurveAffine> VerifyingKey<C> {
    /// Export the verifier's implicit circuit geometry for the deployment audit.
    pub fn deployment_geometry(&self) -> [usize; 6] {
        use std::collections::{BTreeMap, BTreeSet};

        let blind = self.cs.blinding_factors();
        let chunk = self.cs_degree - 2;
        let columns = self.cs.permutation.get_columns();
        let sets = columns.chunks(chunk).len();

        // Classify the verifier's opening queries by each commitment's set of
        // rotations. Each additional Action repeats the same per-Action sets.
        fn collect<C: ColumnType>(
            queries: &[(Column<C>, crate::poly::Rotation)],
            point_sets: &mut BTreeSet<BTreeSet<i32>>,
        ) {
            let mut by_column = BTreeMap::<_, BTreeSet<_>>::new();
            for (column, rotation) in queries {
                by_column.entry(column.index()).or_default().insert(rotation.0);
            }
            point_sets.extend(by_column.into_values());
        }
        let mut point_sets = BTreeSet::from([BTreeSet::from([0])]);
        collect(&self.cs.instance_queries, &mut point_sets);
        collect(&self.cs.advice_queries, &mut point_sets);
        collect(&self.cs.fixed_queries, &mut point_sets);
        if sets > 0 || !self.cs.lookups.is_empty() {
            point_sets.insert(BTreeSet::from([0, 1]));
        }
        if sets > 1 {
            point_sets.insert(BTreeSet::from([0, 1, -(blind as i32 + 1)]));
        }
        if !self.cs.lookups.is_empty() {
            point_sets.insert(BTreeSet::from([-1, 0]));
        }

        [blind, chunk, self.get_domain().get_quotient_poly_degree(),
         sets, columns.len(), point_sets.len()]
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

    let revisions = [
        (BundleVersion::orchard_insecure_v1(), OrchardCircuitVersion::InsecurePreNu6_2, false),
        (BundleVersion::orchard_v2(), OrchardCircuitVersion::FixedPostNu6_2, true),
        (BundleVersion::orchard_v3(), OrchardCircuitVersion::PostNu6_3, true),
    ];
    assert_eq!(BundleVersion::ironwood_v3().circuit_version(), OrchardCircuitVersion::PostNu6_3);
    for (bundle, selected, exact) in revisions {
        assert_eq!(bundle.circuit_version(), selected);
        assert_eq!(bundle.enforces_canonical_proof_size(), exact);
        let dir = dir.join(format!("{selected:?}"));
        fs::create_dir(&dir)?;
        let key = VerifyingKey::build(selected);
        key.params.write(&mut fs::File::create(dir.join("params.bin"))?)?;
        fs::write(dir.join("description.txt"), format!("{:?}", key.vk.pinned()))?;
        fs::write(dir.join("geometry.txt"), key.vk.deployment_geometry()
            .map(|x| format!("{x}")).join(" "))?;
        fs::write(dir.join("delta.bin"), pallas::Base::DELTA.to_repr().as_ref())?;
        let mut repr = KeyScalar::default();
        key.vk.hash_into(&mut repr)?;
        fs::write(dir.join("transcript.bin"), repr.0.ok_or_else(||
            io::Error::other("the key did not absorb its scalar"))?.to_repr().as_ref())?;
    }
    Ok(())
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
    registry = json.loads(PINS.read_text())['registry']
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


def describe(native):
    selected = json.loads(PINS.read_text())['build']['selectedKey']
    historical = json.loads(PINS.read_text())['build']['historicalRevisions']
    modern = native / selected['revision']
    prefix = b', fixed_commitments: '
    modern_header, _ = (modern / 'description.txt').read_bytes().split(prefix, 1)
    text = [
        '-- Generated by tools/ironwood/native/deployment.py from proof-independent key generation.',
        'import Ironwood.Snark.Verifier.KeyDigest', '',
        'namespace Zcash.Primitives.Ironwood.Deployment.EarlierCapture', '',
        'open Zcash.Snark', '',
        f'def headerLength : Nat := {len(modern_header)}', '',
    ]
    for revision in REVISIONS[:-1]:
        earlier = native / revision
        desc = (earlier / 'description.txt').read_bytes()
        header, suffix = desc.split(prefix, 1)
        require(header == modern_header, f'{revision} circuit or query description differs from post-NU6.3')
        for file in ('params.bin', 'geometry.txt', 'delta.bin'):
            require((earlier / file).read_bytes() == (modern / file).read_bytes(),
                    f'{revision} verifier material differs: {file}')
        pin = historical[revision]
        require(digest(desc) == pin['descriptionSha256'], f'{revision} description differs from pin')
        require((earlier / 'transcript.bin').read_bytes().hex() == pin['vkTranscript'],
                f'{revision} transcript differs from pin')
        fixed, permutation = suffix.decode('ascii').split(', permutation: VerifyingKey { commitments: ', 1)
        require(permutation.endswith(' } }'), f'{revision} malformed commitment descriptor')
        name = revision[0].lower() + revision[1:]
        for label, sequence in [('Fixed', fixed), ('Permutation', permutation[:-4])]:
            points = sequence.removeprefix('[').removesuffix(']').split('), (')
            points = [p.removeprefix('(').removesuffix(')').split(', ') for p in points]
            require('[' + ', '.join(f'({x}, {y})' for x, y in points) + ']' == sequence,
                    'noncanonical commitment list')
            require(all(re.fullmatch(r'0x[0-9a-f]{64}', c) for pair in points for c in pair),
                    'noncanonical commitment coordinate')
            text += [f'def {name}{label} : List VestaG := [',
                     ',\n'.join(f'  ⟨{x}, {y}, .inl (by decide)⟩' for x, y in points), ']', '']
    return '\n'.join(text + ['end Zcash.Primitives.Ironwood.Deployment.EarlierCapture', ''])


def readback(out, build):
    pins = json.loads(PINS.read_text())['build']
    native = out / 'native'
    require(describe(native) == MATERIAL.read_text(), 'checked-in earlier material differs from capture')
    lean = out / 'lean'
    lean.mkdir(exist_ok=True)
    if build:
        tool(['lake', '--offline', '--no-ansi', '--fail-fast', 'build',
              '+Zcash.Primitives.Ironwood.Selected:olean'], ROOT / 'lean')
    tool(['lake', 'env', 'lean', '--run', str(LEAN), str(lean)], ROOT / 'lean')
    for revision in REVISIONS:
        selected = pins['selectedKey']
        pin = selected if revision == selected['revision'] else pins['historicalRevisions'][revision]
        result = compare(native / revision, lean / revision, selected, pin)
        print(json.dumps({'revision': revision, **result}, sort_keys=True))


def compare(native, lean, selected, pin):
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
    require(digest(description) == pin['descriptionSha256'], 'native key description differs from selection record')
    geometry = (native / 'geometry.txt').read_bytes()
    require((lean / 'geometry.txt').read_bytes() == geometry, 'Lean implicit circuit geometry differs')
    delta = (native / 'delta.bin').read_bytes()
    require((lean / 'delta.bin').read_bytes() == delta, 'Lean permutation delta differs')
    transcript = (native / 'transcript.bin').read_bytes()
    require((lean / 'transcript.bin').read_bytes() == transcript == bytes.fromhex(pin['vkTranscript']),
            'Lean or native key transcript scalar differs from selected key record')
    return {'k': k, 'monomialGenerators': 1 << k, 'lagrangePrefix': 10,
            'descriptionSha256': digest(description), 'paramsSha256': digest(params),
            'geometry': list(map(int, geometry.split())), 'delta': delta.hex(),
            'paramsBlake2b256': fingerprint, 'vkTranscript': transcript.hex()}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('paths', metavar='PATH', type=Path, nargs='+',
                   help='ORCHARD_CRATE HALO2_CRATE FRESH_OUT, or CAPTURE with --readback')
    p.add_argument('--capture-only', action='store_true', help='retain native material without Lean readback')
    p.add_argument('--readback', action='store_true', help='reuse a captured native/ directory')
    p.add_argument('--emit-lean', type=Path, help='write proof-independent Lean source instead of readback')
    p.add_argument('--reuse-lean-build', action='store_true', help='read back using an existing Selected build')
    args = p.parse_args()
    paths = [path.resolve() for path in args.paths]
    if args.readback and len(paths) == 1 and not args.capture_only:
        out, = paths
    elif not args.readback and len(paths) == 3:
        orchard, halo2, out = paths
        capture(orchard, halo2, out)
    else:
        p.error('supply the two authenticated archives and fresh output, or --readback CAPTURE')
    if args.emit_lean:
        args.emit_lean.write_text(describe(out / 'native'))
    elif not args.capture_only:
        readback(out, not args.reuse_lean_build)
