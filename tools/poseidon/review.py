#!/usr/bin/env python3
"""Issue or reconsume a scoped Poseidon evidence slice using the normal capsule transport."""

import argparse
import json
from pathlib import Path
import platform
import re
import subprocess
import tarfile
import tempfile
import tomllib

from lean_artifacts import module_files, selected_lake
from poseidon import controls, evidence
from review_transport import archive_files, digest, load, pack, regular, unpack

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = 'manifest.json'
LIMIT = 200_000_000
AUDITS = ('Poseidon', 'PoseidonBridge')
CHECKPOINT = 'b7f8a41ab8151148d80471ad226c82f89e0dc365'
MODULES = ('Zcash.Primitives.Poseidon', 'Zcash.Pools.Orchard.Nullifier', 'Zcash.Pools.Orchard.Statement.Ironwood.Poseidon',
           'Zcash.Chain.Historical.Ironwood.Poseidon', 'Tests.PoseidonProbe')
MEMBERS = (
    *(f'{h:010}.raw' for h in evidence.HEIGHTS),
    'lifecycle-slice.json', 'producer.json', 'proof-input.json', 'opening-input.json',
    'sdk-verified.json', 'sdk-openings.json', 'sdk-parameters.json', 'sdk-arithmetic.json',
    'arithmetic-input.json', 'lean-interpreted.json', 'lean-compiled.json', 'lean-rounds.json',
    'lean-rounds-compiled.json', 'controls.json', 'readback.json', 'public-client.log',
    'poseidonperm_x5_pallas_3.sage', 'pasta-hadeshash.LICENSE', 'sdk-fp.rs', 'Constants.lean',
    'controls-checked/controls.json', 'controls-checked/altered-arithmetic.json',
    *(f'controls-checked/{f}.diagnostics.json' for f in ('unchanged-arithmetic', 'unchanged-bridge', 'closed-client', 'poseidonCompatible')),
    *(f'controls-checked/{f}.lean' for f in ('Swapped', 'closed-client', 'poseidonCompatible')),
    *(f'audit/{name}.{suffix}' for name in AUDITS for suffix in ('log', 'sources.json', 'candidate.json')),
)
SOURCES = (
    *(f'lean/{m.replace(".", "/")}.lean' for m in MODULES),
    'lean/lean-toolchain', 'lean/lakefile.toml', 'lean/lake-manifest.json', 'toolchains.lock.toml',
    'lean/vendor/NOTICE', 'lean/vendor/Ironwood/LICENSE-MIT',
    'examples/public/PoseidonClient.lean',
    *(f'tools/ironwood/clients/{name}.lean' for name in AUDITS),
    *(f'tools/ironwood/locks/{name}.json' for name in AUDITS),
    'tools/ironwood/locks/first-party-axioms.json', 'tools/ironwood/locks/ironwood.json',
    'tools/poseidon/controls.py', 'tools/poseidon/evidence.py', 'tools/poseidon/reference.py',
    'tools/poseidon/MutationValues.lean',
    'tools/poseidon/review.py', 'tools/poseidon/native/Cargo.toml', 'tools/poseidon/native/Cargo.lock',
    'tools/poseidon/native/src/main.rs',
)


def identity(path):
    return {'sha256': digest(path), 'bytes': path.stat().st_size}


def audit_readback(root):
    reports = {}
    for name in AUDITS:
        lock = load(root / f'source/tools/ironwood/locks/{name}.json')
        evidence.need(load(root / f'audit/{name}.candidate.json') == lock, 'selected closure audit lock')
        sources = load(root / f'audit/{name}.sources.json')
        rows = [json.loads(line[len('IRONWOOD-AUDIT '):]) for line in (root / f'audit/{name}.log').read_text().splitlines()
                if line.startswith('IRONWOOD-AUDIT ')]
        endpoints = sorted(row[1:5] for row in rows if row[0] == 'endpoint')
        evidence.need(endpoints == lock['endpoints'] and rows[-1] == ['done', f'tools.ironwood.clients.{name}'],
                      'audit endpoint or owner inventory')
        native = sorted({axiom for row in endpoints for axiom in row[3] if 'native_decide' in axiom})
        ordinary = sorted({axiom for row in endpoints for axiom in row[3] if axiom not in native})
        evidence.need(set(ordinary) <= {'Classical.choice', 'Quot.sound', 'propext'}, 'unexpected logical root')
        if name == 'Poseidon':
            evidence.need(not native and not any(m.startswith(('Zcash.Primitives.Ironwood', 'Ironwood.Snark',
                          'Ironwood.Circuits.Action')) for m in sources), 'arithmetic isolated closure')
        for path in SOURCES:
            if path.startswith('lean/Zcash/') and path.endswith('.lean'):
                module = path.removeprefix('lean/').removesuffix('.lean').replace('/', '.')
                if module in sources:
                    evidence.need(sources[module] == digest(root / 'source' / path), 'consumed module bytes')
        reports[name] = {'endpoints': len(endpoints), 'nativeRoots': native, 'ownedSources': len(sources)}
    return reports


def verify(archive, sha, scratch):
    with tempfile.TemporaryDirectory(dir=scratch) as name:
        root = Path(name) / 'relocated'
        unpack(archive, root, MANIFEST, sha)
        manifest = load(root / MANIFEST)
        fixed = set(MEMBERS) | {f'source/{name}' for name in SOURCES}
        allowed_optional = {'consumer-observation.json'}
        found = set(manifest['members'])
        evidence.need(fixed <= found <= fixed | allowed_optional and archive_files(root) == found | {MANIFEST},
                      'review capsule member inventory')
        for key, expected in manifest['members'].items():
            member = root / key
            regular(member)
            evidence.need(identity(member) == expected, 'review capsule identity: ' + key)
        actual = evidence.check(root)
        evidence.need(actual == load(root / 'readback.json'), 'readback differs')
        adversarial = load(root / 'controls-checked/controls.json')
        control_dir = Path(name) / 'source-controls'
        control_dir.mkdir()
        contexts, _, openings = evidence.source_material(root)
        observed = load(root / 'sdk-openings.json')
        evidence.need(len(contexts) == 4 and len(openings) == len(observed) == 2, 'genuine source case families')
        evidence.need(controls.source_controls(root, control_dir) == adversarial['source'], 'source control reconsumption')
        manifest_compatibility = adversarial['proofs']['reintroduced-agreement-premise']
        messages = load(root / 'controls-checked/poseidonCompatible.diagnostics.json')
        error = next(msg for msg in messages if msg['severity'] == 'error')
        actual_rows = {r['case']: r['value'] for r in load(root / 'lean-compiled.json')}
        swap = adversarial['implementation']['swapped-key-input']
        variants = load(root / 'controls-checked/altered-arithmetic.json')
        countermodels = load(root / 'controls.json')
        evidence.need(len(variants) == 5 and all(v == countermodels[k]['observed'] and
                      adversarial['implementation'][k]['altered'] == v and
                      adversarial['implementation'][k]['original'] != v for k, v in variants.items()),
                      'altered executable profile evidence')
        evidence.need(manifest_compatibility['line'] == error['pos']['line'] and 'Type mismatch' in error['data']
                      and swap['original'] == actual_rows['key-first'] and swap['swapped'] == actual_rows['swapped']
                      and swap['original'] != swap['swapped'], 'control outcome evidence')
        return {'review': actual, 'proofAudit': audit_readback(root), 'revision': manifest['source']['revision'],
                'scope': 'reconsumed present data and proof audit records; did not rerun Lean or SDK'}


def toolchain(out, compiler_bin):
    def command(args, cwd=ROOT):
        return subprocess.check_output(args, cwd=cwd, text=True).strip()
    lock = tomllib.loads((ROOT / 'tools/poseidon/native/Cargo.lock').read_text())
    names = ('halo2_poseidon', 'halo2_proofs', 'orchard', 'pasta_curves', 'reddsa')
    crates = {}
    for entry in lock['package']:
        if entry['name'] not in names:
            continue
        name = f"{entry['name']}-{entry['version']}"
        archive = out / 'sdk-sources' / f'{name}.crate'
        crates[name] = identity(archive)
        evidence.need(crates[name]['sha256'] == entry['checksum'], f'locked SDK archive differs: {name}')
        if entry['name'] == 'halo2_poseidon':
            with tarfile.open(archive, 'r:gz') as package:
                evidence.need(package.extractfile(f'{name}/src/fp.rs').read() == (out / 'sdk-fp.rs').read_bytes(),
                              'compared SDK table bytes not from the locked archive')
    evidence.need(len(crates) == len(names), 'missing SDK dependency identities')
    return {'host': [platform.system(), platform.release(), platform.machine()],
            'lean': command([selected_lake(), 'env', 'lean', '--version'], ROOT / 'lean'),
            'rustc': command([compiler_bin / 'rustc', '-Vv']), 'cargo': command([compiler_bin / 'cargo', '-V']),
            'nativeCrates': crates,
            'protocol': {'revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf',
                         'texSha256': digest(ROOT / 'atlas/source/zcash-zips-source/protocol/protocol.tex'),
                         'labels': ['poseidonhash', 'concreteprfs', 'rhoandnullifiers', 'actionstatement',
                                    'concreteextractorpallas']},
            'sage': {'revision': '5959f2684a25b372fba347e62467efb00e7e2c3f', 'sha256': evidence.ref.SAGE_SHA256,
                     'path': 'code/poseidonperm_x5_pallas_3.sage'}}


def issue(out, archive, revision, compiler_bin):
    evidence.need(re.fullmatch(r'[0-9a-f]{40}', revision) is not None, 'immutable source revision')
    files = {name: out / name for name in MEMBERS} | {f'source/{name}': ROOT / name for name in SOURCES}
    for name in SOURCES:
        data = subprocess.check_output(['git', 'show', f'{revision}:{name}'], cwd=ROOT)
        evidence.need(data == (ROOT / name).read_bytes(), 'capsule source differs from revision: ' + name)
    observed = out / 'consumer-observation.json'
    if observed.is_file():
        files['consumer-observation.json'] = observed
    lean = ROOT / 'lean/.lake/build/lib/lean'
    deps = {m: {suffix: identity(path) for suffix, path in
                module_files(lean / (m.replace('.', '/') + '.olean')).items() if path.is_file()} for m in MODULES}
    manifest = {
        'schema': 'zpoon.poseidon.qualification.v1',
        'source': {'revision': revision, 'featureBase': CHECKPOINT, 'contractStatus': 'pre-contract P feature gate',
                   'inheritedContractDigest': load(ROOT / 'requirements/current-contract.json')['digest']},
        'toolchain': toolchain(out, compiler_bin),
        'executablesExcluded': {
            'arithmeticProbe': identity(ROOT / 'lean/.lake/build/bin/poseidon_probe'),
            'sdkObserver': identity(out / 'native-target/release/poseidon-qualification'),
        },
        'moduleArtifactsExcluded': deps,
        'execution': {
            'sdk': 'locked release observer: parameters, opening, arithmetic and verify; all inputs present',
            'lean': 'Lean 4.37.1 interpreter and separately linked poseidon_probe; both evaluate the exact input file',
            'insertion': 'unchanged selected observations reconsumed under original lifecycle producer identity',
            'controls': 'executed swapped-input and altered-profile implementations, checked boundary and source mutations; '
                        'ordinary-round variants are model counterexamples, not new security findings',
        },
        'retainedElsewhere': ['complete Lean companion groups and pinned dependency caches',
                              'locked registry crate archives, including license files and SDK definitions',
                              'full configured-regtest lifecycle source campaign, launch, receipts and binaries'],
        'notEstablished': ['proof extraction from the observed SDK proof bytes', 'unconditional provenance or prevention of double spend',
                           'successful current Recorded audit (original H424 formal fixture absent)',
                           'full integrated contract selection, historical chain authentication, general cryptographic security'],
        'members': {name: identity(path) for name, path in files.items()},
    }
    encoded = (json.dumps(manifest, sort_keys=True, indent=2) + '\n').encode()
    manifest_sha = pack(archive, files, MANIFEST, encoded)
    evidence.need(archive.stat().st_size <= LIMIT, 'review capsule exceeds compressed byte limit')
    return {'manifestSha256': manifest_sha, 'archive': archive.name, **identity(archive)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='mode', required=True)
    write = subs.add_parser('issue')
    write.add_argument('out', type=Path)
    write.add_argument('archive', type=Path)
    write.add_argument('--revision', required=True)
    write.add_argument('--rust-bin', type=Path, required=True)
    read = subs.add_parser('verify')
    read.add_argument('archive', type=Path)
    read.add_argument('--manifest-sha256', required=True)
    read.add_argument('--scratch', type=Path, required=True)
    args = parser.parse_args()
    if args.mode == 'issue':
        print(json.dumps(issue(args.out.resolve(), args.archive.resolve(), args.revision, args.rust_bin), sort_keys=True))
    else:
        print(json.dumps(verify(args.archive.resolve(), args.manifest_sha256, args.scratch.resolve()), sort_keys=True))


if __name__ == '__main__':
    main()
