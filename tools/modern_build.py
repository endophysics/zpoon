"""Build only the separately selected Zebra libraries and component process."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tomllib

import modern_cargo as cargo
from modern_cargo import CRATE
from modern_review import decision
from observations import sha256
from source_identity import vendor_content

# Manifest, release-subset lock and canonical resolved package/feature inventory.
PIN = ('02a0fb3a8e0d27635f2eaaa29aa9c93ebe954b7823d53f1c25b9f132450c23e6',
       '56d1dcd44de689d7be4fb8b30c2140bbb1b8a80c68652991374bb13cfae91ad9',
       'e58f795fe5e01be6df425454805fd32dfe5e22ae214dd8f14d6fbfe4b15c494a')


def sources(root: Path) -> dict:
    cargo.select(root, PIN)
    selected = decision(root)
    for key in ('zips', 'zebra'):
        pin = selected[key]
        directory = root / 'artifacts' / ('modern-' + key)
        if vendor_content(directory) != (pin['fileCount'], pin['contentSha256']):
            raise ValueError(f'wrong modern {key} export')
        if (directory / '.git').exists():
            rev = subprocess.check_output(['git', 'rev-parse', 'HEAD', 'HEAD^{tree}'], cwd=directory, text=True)
            if rev.splitlines() != [pin['revision'], pin['tree']]:
                raise ValueError(f'wrong modern {key} Git object')
    lock = root / 'artifacts/modern-zebra/Cargo.lock'
    if sha256(lock) != selected['zebra']['cargoLockSha256']:
        raise ValueError('wrong upstream Cargo.lock')
    return selected


def _locked(path):
    return {(pkg['name'], pkg['version'], pkg.get('source')): pkg.get('checksum')
            for pkg in tomllib.loads(path.read_text())['package']}


def _registry(crate: Path, checksum: str) -> None:
    # Cargo checks the archive on download, not the extracted input on every build.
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


def _inputs(root, output):
    selected = cargo.select(root, PIN)
    crate = root / CRATE
    upstream = _locked(root / 'artifacts/modern-zebra/Cargo.lock')
    locked = _locked(crate / 'Cargo.lock')
    for key, checksum in locked.items():
        if key[0] != 'modern-oracle' and (key not in upstream or upstream[key] != checksum):
            raise ValueError(f'outside Zebra release lock: {key}')
    work = cargo.prepare(output)
    home = work / 'cargo'
    cache = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo')) / 'registry'
    cargo.provision(cache, home, locked)
    rustup = Path.home() / '.cargo/bin/rustup'
    compiler = Path(subprocess.check_output([rustup, 'which', '--toolchain', cargo.TOOLCHAIN, 'rustc'], text=True).strip())
    env = cargo.environment(work, compiler)
    cargo.configuration(root, home)
    tools = cargo.tool_info(compiler, env)
    metadata = json.loads(subprocess.check_output(
        [compiler.with_name('cargo'), 'metadata', '--locked', '--offline', '--format-version', '1'],
        cwd=crate, env=dict(env, CARGO_TARGET_DIR=str(work / 'metadata'))))
    packages = {}
    features = {node['id']: node['features'] for node in metadata['resolve']['nodes']}
    for pkg in metadata['packages']:
        key = (pkg['name'], pkg['version'], pkg['source'])
        checksum = locked[key]
        folder = Path(pkg['manifest_path']).parent.resolve()
        if pkg['source']:
            if folder != home / 'registry/src' / cargo.INDEX / '-'.join(key[:2]):
                raise ValueError(f'unselected dependency origin: {key}')
            _registry(folder, checksum)
        elif folder != crate and not folder.is_relative_to(root / 'artifacts/modern-zebra'):
            raise ValueError(f'unselected path dependency: {key}')
        packages['@'.join(key[:2])] = {'source': pkg['source'] or str(folder.relative_to(root)),
                                       'checksum': checksum, 'features': features[pkg['id']]}
    if cargo.select(root, PIN, packages) != selected:
        raise ValueError('adapter selection changed during resolution')
    return dict(selection=selected, tools=tools, packages=packages, configuration=cargo.policy(crate, env, tools))


def compile_bins(root, output, bins=('modern-oracle',), overlay=None):
    """The optional overlay is for non-qualifying behavioral experiments only."""
    record = _inputs(root, output)
    decision = record['configuration']
    env = decision['environment']
    home = Path(env['CARGO_HOME'])
    target = Path(env['CARGO_TARGET_DIR'])
    if overlay is not None:
        decision['cwd'] = str(overlay / CRATE)
        cargo.configuration(overlay, home)
    cargo.configuration(root, home)
    if target.is_symlink() or any(target.iterdir()):
        raise ValueError('nonempty or redirected initial target')
    with (output / 'build.jsonl').open('xb') as stdout, (output / 'build.log').open('xb') as stderr:
        subprocess.run(decision['command'], cwd=decision['cwd'], env=env, stdout=stdout, stderr=stderr, check=True)
    record['compilation'] = cargo.events(output, decision, bins)
    generated = {}
    for line in (output / 'build.jsonl').read_bytes().splitlines():
        row = json.loads(line)
        if row['reason'] == 'build-script-executed':
            directory = Path(row['out_dir'])
            for path in directory.rglob('*'):
                if path.is_file():
                    generated[str(path.relative_to(target))] = sha256(path)
    record['generated'] = generated
    if overlay is not None:
        cargo.configuration(overlay, home)
    cargo.configuration(root, home)
    if (cargo.tool_info(Path(env['RUSTC']), env) != record['tools']
            or cargo.select(root, PIN, record['packages']) != record['selection']):
        raise ValueError('build inputs changed during compilation')
    return record


def validate(root, output, closure):
    cargo.validate(root, output, closure, PIN)


def build(root: Path, output: Path) -> tuple[Path, dict]:
    closure = compile_bins(root, output)
    binary = Path(closure['compilation']['adapters']['modern-oracle'])
    if binary.is_symlink() or not binary.is_file():
        raise ValueError('unexpected executable origin')
    closure.update(binary=sha256(binary),
                   architecture=subprocess.check_output(['/usr/bin/file', '-b', binary], text=True).strip())
    validate(root, output, closure)
    return binary, closure
