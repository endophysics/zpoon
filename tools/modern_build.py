"""Isolated production-feature build and detached provenance verification.

The retained build record contains observations, not a reproducible-build proof.
Its source, toolchain, execution host and reader remain explicit trust boundaries.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tomllib

import modern_cargo as cargo
import nu8_transition_instrument as instrument
from observations import canonical_hash, sha256
from source_identity import vendor_content

DECISION = '43811e7e1f1f7e15e06109b7dae1daf7ae3f24e5ee573a75b26ef5c8873310c7'
REGISTRY = 'registry+https://github.com/rust-lang/crates.io-index'
ADMIN = {'.git', 'target', '__pycache__', '.DS_Store'}


def selection(root):
    path = root / 'decisions/modern-conformance.json'
    if sha256(path) != DECISION:
        raise ValueError('unreviewed modern source selection')
    selected = json.loads(path.read_bytes())
    if selected['zebra']['revision'] != 'ffb797028f9559fe330ee87f40d23068174cd834' or selected['zebra']['release'] != 'v8.0.1' or selected['zips']['revision'] != 'a2273ec795575a5d2e509fedec37b771c610b598':
        raise ValueError('wrong modern source pin')
    return {key: selected[key] for key in ('zebra', 'zips')}


def sources(root, zebra, zips):
    selected = selection(root)
    for key, directory in (('zebra', zebra), ('zips', zips)):
        pin = selected[key]
        if vendor_content(directory) != (pin['fileCount'], pin['contentSha256']):
            raise ValueError(f'wrong modern {key} content')
    if sha256(zebra / 'Cargo.lock') != selected['zebra']['cargoLockSha256']:
        raise ValueError('wrong Zebra Cargo.lock')
    return selected


def inventory(directory):
    """Record all source files and symlinks, with the vendor identity exclusions."""
    rows = {}
    def fail(error):
        raise error
    for base, directories, files in os.walk(directory, followlinks=False, onerror=fail):
        directories[:] = sorted(set(directories) - ADMIN)
        for name in directories[:]:
            path = Path(base) / name
            if path.is_symlink():
                rows[path.relative_to(directory).as_posix()] = 'link:' + os.readlink(path)
                directories.remove(name)
        for name in sorted(set(files) - ADMIN):
            path = Path(base) / name
            key = path.relative_to(directory).as_posix()
            if path.is_symlink():
                rows[key] = 'link:' + os.readlink(path)
            elif path.is_file():
                rows[key] = sha256(path)
            else:
                raise ValueError(f'unsupported source object: {path}')
    return rows


def _vendor_digest(rows):
    encoded = []
    for path, value in rows.items():
        kind, digest = ('symlink', value[5:]) if value.startswith('link:') else ('file', value)
        encoded.append((path, kind, digest))
    data = json.dumps(sorted(encoded), ensure_ascii=True, separators=(',', ':')).encode('ascii')
    return len(encoded), hashlib.sha256(data).hexdigest()


def _locked(path):
    entries = tomllib.loads(path.read_text())['package']
    result = {(p['name'], p['version'], p.get('source')): p.get('checksum') for p in entries}
    if len(result) != len(entries):
        raise ValueError('duplicate lock package')
    return result


def _registry(crate, checksum):
    archive = crate.parents[2] / 'cache' / crate.parent.name / (crate.name + '.crate')
    if sha256(archive) != checksum:
        raise ValueError(f'registry archive changed: {crate.name}')
    paths = set()
    with tarfile.open(archive, 'r|gz') as package:
        for member in package:
            if member.isdir():
                continue
            name = Path(member.name).relative_to(crate.name)
            path = crate / name
            if not member.isfile() or '..' in name.parts or path.is_symlink() or name in paths:
                raise ValueError(f'unexpected dependency member: {member.name}')
            paths.add(name)
            with package.extractfile(member) as original:
                if hashlib.file_digest(original, 'sha256').hexdigest() != sha256(path):
                    raise ValueError(f'edited dependency source: {member.name}')
    extra = {p.relative_to(crate) for p in crate.rglob('*') if not p.is_dir()} - paths - {Path('.cargo-ok')}
    if extra:
        raise ValueError(f'unlisted dependency inputs: {crate.name}: {extra}')


def _patches(before, after, patches):
    instrument.verify(patches)
    changed = {key for key in before.keys() | after.keys() if before.get(key) != after.get(key)}
    if changed != set(patches):
        raise ValueError('unrecorded instrumentation source changes')
    for path, patch in patches.items():
        if before.get(path) != patch['before'] or after.get(path) != patch['after']:
            raise ValueError(f'instrumentation content mismatch: {path}')


def _packages(metadata, locked, crate, zebra, home):
    features = {node['id']: sorted(node['features']) for node in metadata['resolve']['nodes']}
    packages = {}
    for pkg in metadata['packages']:
        key = (pkg['name'], pkg['version'], pkg['source'])
        checksum = locked[key]
        folder = Path(pkg['manifest_path']).parent.resolve()
        if pkg['source']:
            if pkg['source'] != REGISTRY or folder != home / 'registry/src' / cargo.INDEX / '-'.join(key[:2]):
                raise ValueError(f'unselected dependency origin: {key}')
            _registry(folder, checksum)
            origin = REGISTRY
        elif folder == crate:
            origin = 'crates/modern-oracle'
        elif folder.is_relative_to(zebra):
            origin = 'artifacts/modern-zebra/' + folder.relative_to(zebra).as_posix()
        else:
            raise ValueError(f'unselected path dependency: {key}')
        name = '@'.join(key[:2])
        if name in packages:
            raise ValueError(f'ambiguous dependency identity: {name}')
        active = features[pkg['id']]
        if set(active) & {'fuzzing', 'proptest-impl'}:
            raise ValueError(f'test or fuzz feature enabled: {name}')
        packages[name] = dict(source=origin, checksum=checksum, features=active)
    return packages


def build(root: Path, output: Path, zebra: Path, zips: Path):
    root, output, zebra, zips = (Path(p).resolve() for p in (root, output, zebra, zips))
    selected = sources(root, zebra, zips)
    source_crate = root / cargo.CRATE
    crate_before, zebra_before = inventory(source_crate), inventory(zebra)
    upstream, locked = _locked(zebra / 'Cargo.lock'), _locked(source_crate / 'Cargo.lock')
    manifest = tomllib.loads((source_crate / 'Cargo.toml').read_text())
    own = (manifest['package']['name'], manifest['package']['version'], None)
    for key, checksum in locked.items():
        if key != own and (key not in upstream or upstream[key] != checksum):
            raise ValueError(f'outside Zebra release lock: {key}')
    work = cargo.prepare(output)
    workspace = work / 'workspace'
    crate = workspace / cargo.CRATE
    crate.parent.mkdir(parents=True)
    shutil.copytree(source_crate, crate, symlinks=True, ignore=shutil.ignore_patterns(*ADMIN))
    staged_zebra = workspace / 'artifacts/modern-zebra'
    staged_zebra.parent.mkdir(parents=True)
    patches = instrument.stage(zebra, staged_zebra)
    zebra_after = inventory(staged_zebra)
    _patches(zebra_before, zebra_after, patches)
    if inventory(crate) != crate_before:
        raise ValueError('crate staging changed source')
    home = work / 'cargo'
    cargo.provision(Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo')) / 'registry', home, locked)
    rustup = Path.home() / '.cargo/bin/rustup'
    compiler = Path(subprocess.check_output([rustup, 'which', '--toolchain', cargo.TOOLCHAIN, 'rustc'], text=True).strip()).resolve()
    env = cargo.environment(work, compiler)
    approved = root / '.cargo/config.toml'
    cargo.configuration(crate, home, approved)
    tools = cargo.tool_info(compiler, env)
    metadata = json.loads(subprocess.check_output([compiler.with_name('cargo'), 'metadata', '--locked', '--offline', '--format-version', '1'], cwd=crate, env=dict(env, CARGO_TARGET_DIR=str(work / 'metadata'))))
    packages = _packages(metadata, locked, crate, staged_zebra, home)
    with (output / 'metadata.json').open('x') as stream:
        json.dump(metadata, stream, sort_keys=True, separators=(',', ':'))
    configuration = cargo.policy(crate, env, tools)
    if (work / 'target').is_symlink() or any((work / 'target').iterdir()):
        raise ValueError('nonempty or redirected initial target')
    with (output / 'build.jsonl').open('xb') as stdout, (output / 'build.log').open('xb') as stderr:
        subprocess.run(configuration['command'], cwd=crate, env=env, stdout=stdout, stderr=stderr, check=True)
    compilation = cargo.events(output, configuration)
    generated = {}
    with (output / 'build.jsonl').open() as stream:
        for line in stream:
            event = json.loads(line)
            if event['reason'] == 'build-script-executed':
                directory = Path(event['out_dir'])
                if not directory.is_relative_to(work / 'target'):
                    raise ValueError('redirected build-script output')
                for path in directory.rglob('*'):
                    if path.is_file():
                        generated[path.relative_to(work / 'target').as_posix()] = sha256(path)
    binary = Path(compilation['adapters']['modern-transition'])
    if binary.is_symlink() or not binary.is_file():
        raise ValueError('unexpected executable origin')
    destination = output / 'modern-transition'
    shutil.copy2(binary, destination)
    cargo.configuration(crate, home, approved)
    if (sources(root, zebra, zips) != selected or inventory(source_crate) != crate_before
            or inventory(crate) != crate_before or inventory(staged_zebra) != zebra_after
            or cargo.tool_info(compiler, env) != tools
            or _packages(metadata, locked, crate, staged_zebra, home) != packages):
        raise ValueError('build inputs changed during compilation')
    record = dict(schema='modern-transition-build-v1', selection=selected,
                  crate=crate_before, crateSha256=canonical_hash(crate_before),
                  zebraInventory=zebra_before, instrumentation=patches,
                  instrumentedSourceSha256=canonical_hash(zebra_after),
                  zebraSourceSha256=selected['zebra']['contentSha256'], packages=packages,
                  graphSha256=canonical_hash(metadata['resolve']), metadataSha256=sha256(output / 'metadata.json'),
                  tools=tools, configuration=configuration,
                  buildTools={name: sha256(root / 'tools' / name) for name in
                              ('modern_cargo.py', 'modern_build.py', 'nu8_transition_instrument.py')},
                  compilation=compilation, generated=generated, binary=sha256(destination),
                  architecture=subprocess.check_output(['/usr/bin/file', '-b', destination], text=True).strip(),
                  buildLogSha256=sha256(output / 'build.log'), buildEventsSha256=sha256(output / 'build.jsonl'))
    validate(root, output, record)
    return destination, record


def validate(root: Path, output: Path, closure: dict):
    """Verify retained evidence without a Git checkout or the staged upstream tree."""
    root, output = Path(root).resolve(), Path(output).resolve()
    decision = closure['configuration']
    metadata = json.loads((output / 'metadata.json').read_bytes())
    if (closure['schema'] != 'modern-transition-build-v1' or closure['selection'] != selection(root)
            or closure['crate'] != inventory(root / cargo.CRATE)
            or closure['crateSha256'] != canonical_hash(closure['crate'])
            or closure['buildTools'] != {name: sha256(root / 'tools' / name) for name in
                                         ('modern_cargo.py', 'modern_build.py', 'nu8_transition_instrument.py')}
            or closure['metadataSha256'] != sha256(output / 'metadata.json')
            or closure['graphSha256'] != canonical_hash(metadata['resolve'])
            or decision != cargo.policy(decision['cwd'], decision['environment'], closure['tools'])
            or closure['compilation'] != cargo.events(output, decision)
            or sha256(output / 'build.jsonl') != closure['buildEventsSha256']
            or sha256(output / 'build.log') != closure['buildLogSha256']):
        raise ValueError('unselected modern build provenance')
    instrument.verify(closure['instrumentation'])
    before = closure['zebraInventory']
    pin = closure['selection']['zebra']
    if _vendor_digest(before) != (pin['fileCount'], pin['contentSha256']) or closure['zebraSourceSha256'] != pin['contentSha256']:
        raise ValueError('wrong retained Zebra source inventory')
    after = dict(before)
    for path, patch in closure['instrumentation'].items():
        if before.get(path) != patch['before']:
            raise ValueError('wrong instrumentation original')
        after[path] = patch['after']
    _patches(before, after, closure['instrumentation'])
    if canonical_hash(after) != closure['instrumentedSourceSha256']:
        raise ValueError('wrong instrumented source identity')
    nodes = {node['id']: sorted(node['features']) for node in metadata['resolve']['nodes']}
    observed = {}
    for pkg in metadata['packages']:
        key = '@'.join((pkg['name'], pkg['version']))
        if key in observed or pkg['id'] not in nodes:
            raise ValueError('ambiguous retained feature graph')
        observed[key] = nodes[pkg['id']]
    if set(observed) != set(closure['packages']) or any(observed[key] != pkg['features'] for key, pkg in closure['packages'].items()):
        raise ValueError('feature graph and package inventory disagree')
    with (output / 'build.jsonl').open() as stream:
        for line in stream:
            event = json.loads(line)
            if event['reason'] == 'compiler-artifact':
                if event['package_id'] not in nodes or not set(event['features']).issubset(nodes[event['package_id']]):
                    raise ValueError('compiled artifact does not match resolved feature graph')
    locked = _locked(root / cargo.CRATE / 'Cargo.lock')
    for key, pkg in closure['packages'].items():
        name, version = key.rsplit('@', 1)
        source = REGISTRY if pkg['source'] == REGISTRY else None
        if ((name, version, source) not in locked or locked[(name, version, source)] != pkg['checksum']
                or set(pkg['features']) & {'fuzzing', 'proptest-impl'}
                or not (pkg['source'] == REGISTRY or pkg['source'] == 'crates/modern-oracle'
                        or pkg['source'].startswith('artifacts/modern-zebra/'))):
            raise ValueError(f'unselected package or feature: {key}')
    for tool in ('rustc', 'cargo'):
        if not closure['tools'][tool]['version'].startswith(f'{tool} {cargo.TOOLCHAIN} '):
            raise ValueError('wrong retained compiler version')
    binary = output / 'modern-transition'
    if binary.exists() and (binary.is_symlink() or sha256(binary) != closure['binary']):
        raise ValueError('retained executable changed')
