#!/usr/bin/env python3
"""Bind the clean qualification revision to a fresh build, kernel audit and original campaign.

These are local observations, not authentication or a reproducible-build proof.
The detached checks do not run the recorded native programs.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib

from mutation_module_closure import Closure
from nu8_acceptance_audit import FULL_MODULES, FULL_ROOTS, WIRE_ROOTS, WITNESS_ROOTS, audit_source, witness_calls
from source_identity import vendor_content

PROGRAMS = {'worker': 'lean/.lake/build/bin/nu8_acceptance',
            'controls': 'lean/.lake/build/bin/nu8_acceptance_controls',
            'sha': 'target-1/release/sha256-batch', 'blake': 'target-1/release/blake2b256-batch',
            'native': 'target-2/release/historical-canopy-reference', 'pq': 'target-3/release/bonsai-native',
            'shielded': 'target-4/debug/shielded-native'}
_HISTORICAL_AUDIT_FILES = ('inventory.json', 'Build.log', 'KernelAudit.lean', 'KernelAudit.log', 'Public.lean',
                           'Public.log', 'Stable0.lean', 'Stable0.log', 'Stable1.lean', 'Stable1.log')
AUDIT_FILES = _HISTORICAL_AUDIT_FILES + ('SourceWitness.lean', 'SourceWitness.log')
AUDITED_ROOTS = FULL_ROOTS + WIRE_ROOTS + WITNESS_ROOTS
FEATURES = {'worker': 'lean', 'controls': 'lean test controls', 'sha': 'zebra-oracle', 'blake': 'zebra-oracle',
            'native': 'offline-native --no-default-features', 'pq': 'bonsai-native --no-default-features',
            'shielded': 'shielded-native --no-default-features'}
CARGO = ['cargo', 'build', '--locked', '--offline']
COMMANDS = [
    ['lake', 'build', 'nu8_acceptance', 'nu8_acceptance_controls'],
    CARGO + ['--release', '-p', 'zebra-oracle', '--bin', 'sha256-batch', '--bin', 'blake2b256-batch'],
    CARGO + ['--release', '--manifest-path', 'crates/offline-native/Cargo.toml', '--no-default-features', '--bin', 'historical-canopy-reference'],
    CARGO + ['--release', '--manifest-path', 'crates/bonsai-native/Cargo.toml', '--no-default-features'],
    CARGO + ['--manifest-path', 'crates/shielded-native/Cargo.toml', '--no-default-features'],
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def info(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink(), 'missing or indirect file: ' + str(path))
    with path.open('rb') as f:
        return {'sha256': hashlib.file_digest(f, 'sha256').hexdigest(), 'bytes': path.stat().st_size}


def dump(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x', encoding='utf-8') as f:
        json.dump(obj, f, sort_keys=True, indent=2)
        f.write('\n')


def load(path):
    return json.loads(path.read_bytes())


def source_inventory(root, revision_id=None):
    # A deliberate superset of the executable closure. Include the interpreters,
    # deployment, actual build scripts and lockfiles, not just worker entry points.
    paths = {'Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml', 'toolchains.lock.toml', '.cargo/config.toml',
             'lean/lakefile.toml', 'lean/lake-manifest.json', 'lean/lean-toolchain', 'requirements/vendor-zebra.json'}
    directories = [('lean', {'.lean'}), ('tools', {'.py'}), ('crates', {'.rs', '.toml', '.lock'}),
                   ('xtask', {'.rs', '.toml'}), ('profiles', {'.json'}), ('decisions', {'.json'}),
                   ('fixtures/nu8-acceptance', {'.json'}), ('fixtures/nu8-economics', {'.json'}),
                   ('tests/nu8-acceptance', {'.py', '.lean'})]
    from lean_artifacts import dependency_selected
    if dependency_selected(root / 'lean'):
        from ethlib_dependency import verify
        verify(root / 'lean')
        paths.update(('requirements/ethlib-pin.json', 'lean/ethlib/source.json', 'lean/ethlib/LICENSE',
                      'lean/ethlib/lakefile.toml', 'lean/ethlib/lake-manifest.json'))
    # The pinned producers predate the external witness in the audit closure.
    if revision_id not in _HISTORICAL_AUDITS:
        directories.append(('tests/nu8-deployment', {'.lean'}))
    for directory, suffixes in directories:
        for base, children, names in os.walk(root / directory):
            children[:] = [n for n in children if n not in ('.lake', 'target', '__pycache__')]
            for name in names:
                if Path(name).suffix in suffixes:
                    paths.add((Path(base) / name).relative_to(root).as_posix())
    return {p: info(root / p) for p in sorted(paths)}


def revision(root, expected):
    def git(*args):
        return subprocess.check_output(['git', *args], cwd=root, text=True).strip()
    require(git('rev-parse', '--verify', 'HEAD^{commit}') == expected, 'source revision mismatch')
    require(not git('status', '--porcelain', '--untracked-files=all', '--ignore-submodules=all'), 'source tree is not clean')
    require(git('rev-parse', expected + ':vendor/zebra') == load(root / 'requirements/vendor-zebra.json')['revision'],
            'vendor revision mismatch')


def vendor(root):
    pin = load(root / 'requirements/vendor-zebra.json')
    require(vendor_content(root / 'vendor/zebra') == (pin['fileCount'], pin['contentSha256']), 'vendor content mismatch')
    return pin


# Detached readers use their own generator for the current audit. Only the exact
# producers pinned by the acceptance and transition readers use historical audits;
# bind both the historical generator and its output without executing producer code.
_HISTORICAL_MODULES = ['Zcash.Experimental.NU8.Acceptance', 'Zcash.Runtime.NU8Acceptance',
                       'Zcash.Runtime.NU8AcceptanceProbe']
_ACCEPTANCE_ROOTS = ['Zcash.Experimental.NU8.Acceptance.' + name for name in (
    'validate', 'validateM', 'validate_sound', 'validateM_sound', 'Execution.sound',
    'Header.check_sound', 'Header.checkM_id', 'Retained.switchM', 'embed_exact', 'exact_inventory',
    'accept_history', 'Chain.money', 'Chain.pool_lookup', 'Chain.live', 'Chain.pq_creator',
    'Source.conservation', 'switch_active', 'failure_retains', 'validate_recorded', 'validateM_recorded',
    'tree_progress')]
_TRANSITION_ROOTS = _ACCEPTANCE_ROOTS + ['Zcash.Experimental.NU8.Acceptance.' + name for name in (
    'Deployment.enabled_iff', 'Deployment.select_iff', 'Supported.select', 'ActivationCut.no_reseed',
    'ActivationCut.historicalWindow', 'Origin.lift', 'Header.Admissible.recheck', 'PreparedSource.complete',
    'PreparedSource.deferred', 'ConstructibleState.complete', 'Admitted.authorized', 'realizing_provider',
    'scoped_complete', 'ScopedProgress.unique', 'admitted_progress', 'Admitted.successor', 'activation_history')]
_HISTORICAL_AUDITS = {
    # Revision: (proof roots, audit generator SHA-256, generated kernel program SHA-256).
    '80c9f2c368037cd3999b52d635c22226acedaa89': (
        _ACCEPTANCE_ROOTS, 'ea1669f45bbd6560ed144a727e44869af2cf13933ca99b9a75589143e6876d38',
        '7762516f2b9fa6238cc92002dd3744e295e131eb6efadd5a2fcf1920623c9ece'),
    '338ad48f05b64fd8a4dcd9947481f7c3303144f5': (
        _TRANSITION_ROOTS, 'cdd7f4b003f9f3b554a0f7b32415914a4ea6ea346bbd66e488f6af67430f8e1b',
        'd3c4b08782ca62c10a8891a037fc8a2ac7dc5d13873ed3a3f2c927151268166d'),
}


def proof_roots(revision_id):
    historical = _HISTORICAL_AUDITS.get(revision_id)
    return AUDITED_ROOTS if historical is None else historical[0]


def audit(root, evidence, revision_id):
    historical = _HISTORICAL_AUDITS.get(revision_id)
    modules = FULL_MODULES if historical is None else _HISTORICAL_MODULES
    folder = evidence / 'Audits/Full'
    inv = load(folder / 'inventory.json')
    closure = Closure(root, modules, None)
    require(set(inv) == set(closure.sources), 'audit module closure mismatch')
    for module, source in closure.sources.items():
        require(inv[module].get('source') == source, 'audit source mismatch: ' + module)
        require(set(inv[module]['artifacts']) == {'.ir', '.ir.sig', '.olean', '.olean.private', '.olean.server'},
                'audit artifact inventory: ' + module)
    if historical is None:
        require((folder / 'KernelAudit.lean').read_text() == audit_source(modules, FULL_ROOTS, True),
                'foreign kernel audit')
        require((folder / 'SourceWitness.lean').read_bytes() ==
                (root / 'tests/nu8-deployment/SourceWitness.lean').read_bytes(), 'foreign source witness')
        witness_calls((folder / 'SourceWitness.log').read_text())
        files = AUDIT_FILES
    else:
        _, generator, kernel = historical
        require(info(root / 'tools/nu8_acceptance_audit.py')['sha256'] == generator,
                'foreign historical audit generator')
        files = _HISTORICAL_AUDIT_FILES
    log = (folder / 'KernelAudit.log').read_text()
    for name in proof_roots(revision_id):
        require('AXIOMS ' + name + ' standard allowlist only' in log, 'audit proof root: ' + name)
    inventory = {name: info(folder / name) for name in files}
    if historical is not None:
        require(inventory['KernelAudit.lean']['sha256'] == kernel, 'foreign historical kernel audit')
    return inventory


def program_info(programs):
    require(programs.keys() == PROGRAMS.keys(), 'program inventory')
    return {k: info(path) for k, path in programs.items()}


def check_build(root, evidence, revision_id, sources, programs):
    path = evidence / 'Proofs/Build.json'
    receipt = load(path)
    require(receipt['format'] == 'nu8-build-receipt-v1' and receipt['revision'] == revision_id, 'build revision mismatch')
    require(receipt['sources'] == sources, 'build source closure mismatch')
    require(receipt['vendor'] == load(root / 'requirements/vendor-zebra.json'), 'vendor identity mismatch')
    require(receipt['features'] == FEATURES and receipt['commands'] == COMMANDS, 'production feature identity')
    require(receipt['programs'] == programs and programs.keys() == PROGRAMS.keys(), 'build executable identity')
    require(receipt['audit'] == audit(root, evidence, revision_id), 'audit inventory mismatch')
    require(receipt['logs'] == build_logs(evidence), 'build log inventory')
    lean = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    rust = tomllib.loads((root / 'rust-toolchain.toml').read_text())['toolchain']['channel']
    versions = receipt['tool_versions']
    require(lean['source_commit'] in versions['lean'] and lean['release'].lstrip('v') in versions['lean'] and
            (root / 'lean/lean-toolchain').read_text().strip() == lean['toolchain'] and
            all(versions[k].startswith(k + ' ' + rust + ' ') for k in ('cargo', 'rustc')), 'toolchain identity')
    return info(path)


def build_logs(evidence):
    return [info(evidence / 'Proofs/Build' / f'{n}.log') for n in range(len(COMMANDS))]


def build(root, evidence, workspace, expected):
    revision(root, expected)
    require(not workspace.exists() and not workspace.is_relative_to(root), 'build workspace must be fresh and external')
    sources = source_inventory(root, expected)
    pin = vendor(root)
    tree = workspace / 'source'
    tree.mkdir(parents=True)
    # No prebuilt modules, target objects or ignored files from the mutable checkout.
    with subprocess.Popen(['git', 'archive', '--format=tar', expected], cwd=root, stdout=subprocess.PIPE) as archive:
        with tarfile.open(fileobj=archive.stdout, mode='r|') as tar:
            tar.extractall(tree, filter='data')
        archive.stdout.read()
        require(archive.wait() == 0, 'revision export failed')
    shutil.copytree(root / 'vendor/zebra', tree / 'vendor/zebra', dirs_exist_ok=True, symlinks=True,
                    ignore=shutil.ignore_patterns('.git', 'target', '__pycache__', '.DS_Store'))
    require(source_inventory(tree, expected) == sources and vendor(tree) == pin, 'exported build source differs')
    logs = evidence / 'Proofs/Build'
    logs.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_', 'CARGO_PROFILE_', 'CARGO_TARGET_'))
           and k not in ('CARGO_ENCODED_RUSTFLAGS', 'RUSTFLAGS', 'RUSTC', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER')}
    env['LEAN_NUM_THREADS'] = '5'
    versions = {k: subprocess.check_output([k, '--version'], cwd=tree / 'lean', env=env, text=True).strip()
                for k in ('lean', 'lake', 'rustc', 'cargo')}
    versions['python'] = sys.version

    def compile_target(n):
        runenv = dict(env)
        if n:
            runenv['CARGO_TARGET_DIR'] = str(workspace / ('target-' + str(n)))
        with (logs / f'{n}.log').open('xb') as log:
            subprocess.run(COMMANDS[n], cwd=tree if n else tree / 'lean', env=runenv,
                           stdout=log, stderr=subprocess.STDOUT, check=True)

    def lean_build():
        compile_target(0)
        # Inspect the actual private module artifacts used by this build, not a
        # separately built checkout that happens to have the same source names.
        subprocess.run([sys.executable, '-B', 'tools/nu8_acceptance_audit.py', '--output', str(evidence / 'Audits/Full')],
                       cwd=tree, env=env, stdout=sys.stderr, check=True)

    with ThreadPoolExecutor(max_workers=1) as pool:
        lean = pool.submit(lean_build)
        for n in range(1, len(COMMANDS)):
            compile_target(n)
        lean.result()
    paths = {k: (tree if k in ('worker', 'controls') else workspace) / name for k, name in PROGRAMS.items()}
    revision(root, expected)
    require(source_inventory(root, expected) == sources == source_inventory(tree, expected) and vendor(tree) == pin,
            'source changed during build')
    receipt = {'format': 'nu8-build-receipt-v1', 'revision': expected, 'sources': sources, 'vendor': pin,
               'audit': audit(tree, evidence, expected), 'features': FEATURES, 'commands': COMMANDS,
               'logs': build_logs(evidence),
               'tool_versions': versions, 'programs': program_info(paths),
               'boundary': 'Local build observations. Content integrity is not authentication or independent reproduction.'}
    dump(evidence / 'Proofs/Build.json', receipt)
    check_build(root, evidence, expected, sources, receipt['programs'])
    print(json.dumps({k: str(v) for k, v in paths.items()}, sort_keys=True))


def observe(root, evidence, programs, expected):
    revision(root, expected)
    sources = source_inventory(root, expected)
    executables = program_info(programs)
    return {'programs': executables, 'build': check_build(root, evidence, expected, sources, executables)}


def seal_before(root, evidence, programs, expected, output):
    before = observe(root, evidence, programs, expected)
    dump(output, {'format': 'nu8-qualification-v1', 'revision': expected, 'before': before,
                  'proof_roots': proof_roots(expected), 'features': FEATURES,
                  'audit': info(evidence / 'Audits/Full/inventory.json'),
                  'scope': 'Exact sources, vendor pin, toolchains, logs and outputs in the hash-bound Proofs/Build.json. No compiler, registry cache or executable is needed for detached checks.'})


def campaign_files(evidence):
    return {p.name: info(p) for p in sorted((evidence / 'Campaign').iterdir())}


def seal_after(manifest, root, evidence, programs):
    obj = load(manifest)
    require('after' not in obj, 'qualification already sealed')
    obj['after'] = observe(root, evidence, programs, obj['revision'])
    require(obj['after'] == obj['before'], 'campaign input drift')
    obj['campaign'] = campaign_files(evidence)
    tmp = manifest.with_suffix('.tmp')
    dump(tmp, obj)
    os.replace(tmp, manifest)


def verify(root, evidence, manifest, archive_revision=None, excluded=None):
    obj = load(manifest)
    require(obj.get('format') == 'nu8-qualification-v1', 'qualification format')
    if archive_revision is not None:
        require(obj['revision'] == archive_revision, 'archive revision mismatch')
    require(obj['features'] == FEATURES and obj['proof_roots'] == proof_roots(obj['revision']),
            'qualification scope mismatch')
    require(obj['after'] == obj['before'], 'campaign input drift')
    programs = obj['before']['programs']
    build_id = check_build(root, evidence, obj['revision'], source_inventory(root, obj['revision']), programs)
    require(obj['before']['build'] == build_id, 'build receipt hash mismatch')
    require(obj['audit'] == info(evidence / 'Audits/Full/inventory.json'), 'qualification audit identity')
    require(obj['campaign'] == campaign_files(evidence), 'campaign observation seal mismatch')
    identity = load(evidence / 'Campaign/identity.json')
    require(identity['revision'] == obj['revision'], 'campaign revision mismatch')
    require(identity['programs'].keys() == PROGRAMS.keys(), 'campaign program inventory')
    for key, expected in programs.items():
        actual = identity['programs'][key]
        require(all(actual[k] == v for k, v in expected.items()) and actual['name'] == Path(PROGRAMS[key]).name,
                'campaign executable mismatch: ' + key)
        if excluded is not None:
            matches = [item for item in excluded if item['metadata'].get('role') == key]
            require(len(matches) == 1 and all(matches[0][k] == v for k, v in expected.items()) and
                    matches[0]['metadata']['architecture'] == actual['file'], 'excluded executable identity: ' + key)
    return obj


def expect(label, call):
    try:
        call()
    except ValueError as exc:
        if str(exc) != label:
            raise
        print('IDENTITY CONTROL: ' + label)
        return
    raise AssertionError('surviving identity change: ' + label)


def controls(root, evidence, manifest, revision_id):
    """Change one actual verifier input per isolated control. Never run a substituted program."""
    expect('archive revision mismatch', lambda: verify(root, evidence, manifest, '0' * 40))
    with tempfile.TemporaryDirectory(prefix='nu8-identity-controls-') as tmp:
        tmp = Path(tmp)
        inventory = source_inventory(root, revision_id)
        for name in inventory:
            dest = tmp / 'source' / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / name, dest)
        for name in ('Acceptance/Ready', 'Economics/Recovery'):
            path = tmp / 'source/lean/Zcash/Experimental/NU8' / (name + '.lean')
            original = path.read_bytes()
            path.write_bytes(original + b'\n-- foreign dependency\n')
            expect('build source closure mismatch', lambda: verify(tmp / 'source', evidence, manifest, revision_id))
            path.write_bytes(original)
        directory = tmp / 'evidence'
        shutil.copytree(evidence / 'Audits/Full', directory / 'Audits/Full')
        build_path = directory / 'Proofs/Build.json'
        dump(build_path, load(evidence / 'Proofs/Build.json'))
        audit_path = directory / 'Audits/Full/inventory.json'
        inv = load(audit_path)
        name = 'Zcash.Experimental.NU8.Acceptance.Ready'
        inv[name]['source'] = '0' * 64
        audit_path.write_text(json.dumps(inv))
        check = lambda: verify(root, directory, manifest, revision_id)
        expect('audit source mismatch: ' + name, check)
        shutil.copyfile(evidence / 'Audits/Full/inventory.json', audit_path)
        for field, role, value, label in [('programs', 'worker', {'sha256': '0' * 64, 'bytes': 1}, 'build executable identity'),
                                          ('features', 'shielded', 'fixture-factory', 'production feature identity')]:
            changed = load(evidence / 'Proofs/Build.json')
            changed[field][role] = value
            build_path.write_text(json.dumps(changed))
            expect(label, check)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('build', 'bind-reader', 'verify', 'controls'))
    parser.add_argument('--producer-archive', type=Path)
    parser.add_argument('--native', type=Path)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument('--evidence', type=Path, required=True)
    parser.add_argument('--workspace', type=Path)
    parser.add_argument('--revision', required=True)
    args = parser.parse_args()
    root, evidence = args.root.resolve(), args.evidence.resolve()
    if args.action == 'build':
        if not args.workspace:
            parser.error('build needs --workspace')
        build(root, evidence, args.workspace.resolve(), args.revision)
        return
    import nu8_acceptance_reader as reader
    if args.action == 'bind-reader':
        if not args.producer_archive or not args.native:
            parser.error('bind-reader needs --producer-archive and --native')
        require(root == Path(__file__).resolve().parents[1], 'foreign reader source root')
        reader.bind(root, evidence, args.revision, args.producer_archive, args.native.resolve(strict=True))
        return
    excluded = None
    if (root.parent / 'manifest.json').is_file():
        archive = load(root.parent / 'manifest.json')
        require(archive['source_revision'] == args.revision, 'descriptor revision mismatch')
        excluded = archive['excluded']
    reader.verify(root, evidence, args.revision, excluded, controls=args.action == 'controls')


if __name__ == '__main__':
    main()
