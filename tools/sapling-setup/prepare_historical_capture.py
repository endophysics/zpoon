#!/usr/bin/env python3
"""Prepare the pinned 2018 Sapling matrix recorder for a Cargo --offline run.

All registry crates come from the historical Cargo.lock. Source replacement
preserves the two pinned Git identities and leaves their manifests/code intact.
Use --fetch to acquire missing public archives, or pass a populated archive dir.
"""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tomllib


MPC = ('sapling-mpc', 'zcash/sapling-mpc', '7934d34502745f3a8c03a7f98355a990d42930b7',
       '8e531f62b754b0ee84c4d25c8795e9445fc9e4875ef5a92e1a50c9dd73b72373')
CIRCUIT = ('sapling-crypto', 'zcash-hackworks/sapling-crypto', 'eb409fa3cf8df215ae8d35f5e385751a0c5ffb85',
           'ee9e039ff94cf2ea11ce969fe6133ff611e627852cc8f86ec6c384da9211b729')
BLAKE = ('blake2-rfc', 'gtank/blake2-rfc', '7a5b5fc99ae483a0043db7547fb79a6fa44b88a9',
         '8a873cc41f02e669e8071ab5919931dd4263f050becf0c19820b0497c07b0ca3')
REGISTRY = 'registry+https://github.com/rust-lang/crates.io-index'


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def acquire(path, url, sha256, fetch):
    if not path.exists() and fetch:
        part = path.with_name(path.name + '.part')
        subprocess.run(['curl', '-qfsSL', '--max-time', '60', '--retry', '2', url, '-o', part], check=True)
        if digest(part) != sha256:
            raise ValueError(f'not the pinned archive: {part}')
        part.replace(path)
    if digest(path) != sha256:
        raise ValueError(f'not the pinned archive: {path}')
    return path


def unpack(archive, target, root):
    with tarfile.open(archive, 'r:gz') as src:
        src.extractall(target, filter='data')
    return target / root


def vendor_checksums(path, package):
    files = {f.relative_to(path).as_posix(): digest(f) for f in path.rglob('*') if f.is_file()}
    (path / '.cargo-checksum.json').write_text(json.dumps({'files': files, 'package': package}))


def prepare(archives, destination, fetch):
    archives = archives.resolve()
    archives.mkdir(parents=True, exist_ok=True)
    destination = destination.resolve()
    destination.mkdir(parents=True)  # Must be new: no stale compiler inputs.

    def git_archive(pin, target):
        name, slug, revision, sha256 = pin
        url = f'https://codeload.github.com/{slug}/tar.gz/{revision}'
        return unpack(acquire(archives / f'{name}.tar.gz', url, sha256, fetch), target, f'{name}-{revision}')

    workspace = git_archive(MPC, destination)
    lock_path = workspace / 'Cargo.lock'
    if digest(lock_path) != '1317e82bdba7e7fe91195619803cbd12488ec589304198d8c20774f3b9ef0d1a':
        raise ValueError('archived Cargo.lock differs from retained authority')
    for key, pin in [('sapling', CIRCUIT), ('blake', BLAKE)]:
        path = git_archive(pin, destination / key)
        vendor_checksums(path, None)
    lock = tomllib.loads(lock_path.read_text())
    registry = destination / 'registry'
    registry.mkdir()
    for p in lock['package']:
        if p.get('source') != REGISTRY:
            continue
        package, version = p['name'], p['version']
        stem = f'{package}-{version}'
        checksum = lock['metadata'][f'checksum {package} {version} ({REGISTRY})']
        crate = acquire(archives / f'{stem}.crate',
                        f'https://static.crates.io/crates/{package}/{stem}.crate', checksum, fetch)
        vendor_checksums(unpack(crate, registry, stem), checksum)

    config = '''[source.crates-io]
replace-with = "ceremony-registry"
[source.ceremony-registry]
directory = "../registry"
'''
    for key, (_, slug, revision, _) in [('sapling', CIRCUIT), ('blake', BLAKE)]:
        config += f'''[source.ceremony-{key}-upstream]
git = "https://github.com/{slug}"
rev = "{revision}"
replace-with = "ceremony-{key}"
[source.ceremony-{key}]
directory = "../{key}"
'''
    config_dir = workspace / '.cargo'
    config_dir.mkdir()
    (config_dir / 'config.toml').write_text(config)
    shutil.copyfile(Path(__file__).with_name('historical_capture.rs'), workspace / 'src/bin/historical_capture.rs')
    # Register only our extra target. Promote the already locked Bellman
    # 0.1.0 to a direct dependency so the recorder can implement its trait.
    with (workspace / 'Cargo.toml').open('a') as manifest:
        manifest.write('\n[dependencies.bellman]\nversion = "=0.1.0"\n'
                       '\n[[bin]]\nname = "historical_capture"\nrequired-features = ["verification"]\n')
    root_deps = 'name = "sapling-mpc"\nversion = "0.2.0"\ndependencies = [\n'
    lock_path.write_text(lock_path.read_text().replace(
        root_deps, root_deps + f' "bellman 0.1.0 ({REGISTRY})",\n', 1))
    print(workspace)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archives', type=Path)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--fetch', action='store_true')
    options = parser.parse_args()
    prepare(options.archives, options.destination, options.fetch)
