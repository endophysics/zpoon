"""Build only the separately selected Zebra libraries and component process."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
import tomllib

from modern_review import decision
from observations import sha256
from source_identity import vendor_content

CRATE = Path('crates/modern-oracle')
TOOLCHAIN = '1.100.0'


def sources(root: Path) -> dict:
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


def build(root: Path, output: Path) -> tuple[Path, dict]:
    crate = root / CRATE
    upstream = _locked(root / 'artifacts/modern-zebra/Cargo.lock')
    locked = _locked(crate / 'Cargo.lock')
    for key, checksum in locked.items():
        if key[0] != 'modern-oracle' and (key not in upstream or upstream[key] != checksum):
            raise ValueError(f'outside Zebra release lock: {key}')
    compiler = Path(subprocess.check_output(['rustup', 'which', '--toolchain', TOOLCHAIN, 'rustc'], text=True).strip())
    cargo = compiler.with_name('cargo')
    # Never inherit a candidate, compiler wrapper, custom target or feature override.
    env = {k: os.environ[k] for k in ('HOME', 'CARGO_HOME', 'TMPDIR', 'SDKROOT') if k in os.environ}
    env.update(PATH=f"{compiler.parent}:{os.environ['PATH']}", RUSTC=str(compiler), CARGO_ENCODED_RUSTFLAGS='',
               CARGO_TARGET_DIR=str(crate / 'target'), CARGO_INCREMENTAL='0')
    versions = {p.name: {'sha256': sha256(p), 'version': subprocess.check_output([p, '-vV'], env=env, text=True)}
                for p in (compiler, cargo)}
    metadata = json.loads(subprocess.check_output([cargo, 'metadata', '--locked', '--offline', '--format-version', '1'],
                                                 cwd=crate, env=env))
    packages = {}
    features = {node['id']: node['features'] for node in metadata['resolve']['nodes']}
    for pkg in metadata['packages']:
        key = (pkg['name'], pkg['version'], pkg['source'])
        checksum = locked[key]
        folder = Path(pkg['manifest_path']).parent.resolve()
        if pkg['source']:
            if not pkg['source'].startswith('registry+') or not checksum:
                raise ValueError(f'unselected dependency origin: {key}')
            _registry(folder, checksum)
        elif folder != crate and not folder.is_relative_to(root / 'artifacts/modern-zebra'):
            raise ValueError(f'unselected path dependency: {key}')
        packages['@'.join(key[:2])] = {'source': pkg['source'] or str(folder.relative_to(root)),
                                       'checksum': checksum, 'features': features[pkg['id']]}
    arguments = ['build', '--locked', '--offline', '--message-format=json-render-diagnostics']
    with (output / 'build.jsonl').open('xb') as stdout, (output / 'build.log').open('xb') as stderr:
        subprocess.run([cargo, *arguments], cwd=crate, env=env, stdout=stdout, stderr=stderr, check=True)
    generated = {}
    executables = []
    for line in (output / 'build.jsonl').read_bytes().splitlines():
        row = json.loads(line)
        if row.get('executable') and row['target']['name'] == 'modern-oracle':
            executables.append(Path(row['executable']))
        if row['reason'] == 'build-script-executed':
            directory = Path(row['out_dir'])
            for path in directory.rglob('*'):
                if path.is_file():
                    generated[str(path.relative_to(crate / 'target'))] = sha256(path)
    binary, = executables
    if binary != crate / 'target/debug/modern-oracle' or binary.is_symlink():
        raise ValueError('unexpected executable origin')
    return binary, {'command': ['cargo', *arguments], 'tools': versions, 'lock': sha256(crate / 'Cargo.lock'),
                    'packages': packages, 'generated': generated, 'binary': sha256(binary),
                    'architecture': subprocess.check_output(['file', '-b', binary], text=True).strip()}
