"""Extract the reviewed EthLib leaf from Git objects, never a developer's working tree."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib

if __package__:
    from .lean_header import read_header
    from .offline_config import strict_json
else:
    from lean_header import read_header
    from offline_config import strict_json

ROOTS = ('EthLib.Cryptography.Hash.Blake2b.Digest', 'EthLib.Cryptography.Proofs.Hash.Blake2b.Digest')
PIN = Path(__file__).resolve().parents[1] / 'requirements/ethlib-pin.json'
CONFIG = '''name = "EthLib"
defaultTargets = ["EthLib"]

[[lean_lib]]
name = "EthLib"
globs = ["EthLib.+"]
'''.encode()
MANIFEST = b'{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"EthLib","lakeDir":".lake","fixedToolchain":false}\n'
REQUIRE = {'name': 'EthLib', 'path': 'ethlib'}
RESOLVED = {'name': 'EthLib', 'type': 'path', 'dir': 'ethlib', 'configFile': 'lakefile.toml',
            'manifestFile': 'lake-manifest.json', 'scope': '', 'inherited': False, 'copy': False}


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _json(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + '\n').encode()


def _closure(load):
    files = {'LICENSE': load('LICENSE')}
    pending = list(ROOTS)
    while pending:
        name = pending.pop()
        path = name.replace('.', '/') + '.lean'
        if path in files:
            continue
        files[path] = load(path)
        header = read_header(files[path].decode())
        if not header.is_module or header.prelude:
            raise ValueError(f'not a standard EthLib module: {name}')
        for edge in header.imports:
            prefix = edge.module.partition('.')[0]
            if prefix == 'EthLib':
                pending.append(edge.module)
            elif prefix not in {'Init', 'Std'}:
                raise ValueError(f'unapproved dependency {name} -> {edge.module}')
    return files


def extract(repo: Path, commit: str, dest: Path) -> dict:
    """Produce a review candidate in a new directory. Never update the selected pin."""
    if not re.fullmatch('[0-9a-f]{40}', commit):
        raise ValueError('EthLib extraction requires a full immutable commit')

    def git(*args):
        return subprocess.check_output(['git', '--no-replace-objects', '-C', repo, *args])

    def blob(path):
        row = git('ls-tree', '-z', commit, '--', path)
        if not row.startswith(b'100644 blob ') or row.count(b'\0') != 1:
            raise ValueError(f'missing or indirect EthLib source: {path}')
        return git('cat-file', 'blob', f'{commit}:{path}')

    if git('cat-file', '-t', commit) != b'commit\n':
        raise ValueError('not an EthLib commit')
    tree = git('rev-parse', commit + '^{tree}').decode().strip()
    sources = _closure(blob)
    lock = {'schema': 'zpoon.ethlib-source.v1', 'commit': commit, 'tree': tree, 'license': 'CC0-1.0',
            'roots': ROOTS, 'toolchain': blob('lean-toolchain').decode().strip(),
            'upstream': 'https://github.com/ethereum/EthLib',
            'files': {path: _sha(data) for path, data in sources.items()},
            'workspace': {name: _sha(blob(name)) for name in ('lakefile.lean', 'lean-toolchain', 'lake-manifest.json')}}
    sources.update({'lakefile.toml': CONFIG, 'lake-manifest.json': MANIFEST, 'source.json': _json(lock)})
    dest.mkdir()
    for path, data in sources.items():
        target = dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    return {'commit': commit, 'tree': tree, 'sourceSha256': _sha(sources['source.json'])}


def _file(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'missing or indirect EthLib input: {path}')
    return path.read_bytes()


def _entries(base):
    for item in base.iterdir():
        if item.is_symlink():
            raise ValueError(f'indirect EthLib input: {item}')
        if item.is_dir():
            if item.name != '.lake':
                yield from _entries(item)
        elif item.is_file() and not item.name.startswith('._') and item.name != '.DS_Store':
            yield item
        elif not item.is_file():
            raise ValueError(f'invalid EthLib input: {item}')


def verify(lean: Path, *, manifest: bool = True) -> dict:
    """Validate the leaf against the reviewer's pin, including in an installed client.

    Only detached raw-Lean overlays, which have no Lake workspace, omit the parent manifest.
    """
    base = lean / 'ethlib'
    if lean.is_symlink() or base.is_symlink() or not base.is_dir():
        raise ValueError(f'missing or indirect EthLib package at {base}')
    actual = {p.relative_to(base).as_posix() for p in _entries(base)}
    raw = _file(base / 'source.json')
    pin = strict_json(_file(PIN), PIN)
    lock = strict_json(raw, base / 'source.json')
    if (pin != {'commit': lock['commit'], 'tree': lock['tree'], 'sourceSha256': _sha(raw)}
            or lock['schema'] != 'zpoon.ethlib-source.v1' or lock['roots'] != list(ROOTS)):
        raise ValueError('wrong EthLib pin or package selection')
    expected = set(lock['files']) | {'source.json', 'lakefile.toml', 'lake-manifest.json'}
    if actual != expected:
        raise ValueError(f'unexpected or missing EthLib inputs: {sorted(actual ^ expected)}')
    if _file(base / 'lakefile.toml') != CONFIG or _file(base / 'lake-manifest.json') != MANIFEST:
        raise ValueError('unreviewed EthLib workspace metadata')
    sources = _closure(lambda path: _file(base / path))
    if {path: _sha(data) for path, data in sources.items()} != lock['files']:
        raise ValueError('EthLib sources differ from the selected transitive closure')
    if manifest:
        config = tomllib.loads(_file(lean / 'lakefile.toml').decode())
        path = lean / 'lake-manifest.json'
        resolved = strict_json(_file(path), path)
        if (config.get('require') != [REQUIRE] or (lean / 'lakefile.lean').exists()
                or any(p.name in ('EthLib', 'EthLib.lean') for p in lean.iterdir())
                or _json(resolved) != _json({'version': '1.3.0', 'packagesDir': '.lake/packages',
                                             'packages': [RESOLVED], 'name': 'zcashLean',
                                             'lakeDir': '.lake', 'fixedToolchain': False})):
            raise ValueError('invalid zcashLean EthLib dependency resolution')
    return lock


def modules(lean: Path, *, manifest: bool = True) -> dict[str, Path]:
    lock = verify(lean, manifest=manifest)
    return {path[:-5].replace('/', '.'): lean.absolute() / 'ethlib' / path
            for path in lock['files'] if path.endswith('.lean')}


def verified_library(lean: Path) -> Path:
    """Raw-Lean clients need a fresh, complete artifact group, not just a search path."""
    if __package__:
        from .integrity import verify_artifact_groups
    else:
        from integrity import verify_artifact_groups
    verify_artifact_groups(lean.parent, modules(lean))
    return lean.absolute() / 'ethlib/.lake/build/lib/lean'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extract', type=Path, help='local EthLib Git repository')
    parser.add_argument('--commit')
    parser.add_argument('directory', type=Path, help='ZPOON lean directory, or new leaf directory for extraction')
    args = parser.parse_args()
    if bool(args.extract) != bool(args.commit):
        parser.error('specify --extract and --commit together')
    result = extract(args.extract, args.commit, args.directory) if args.extract else verify(args.directory)
    print(_json(result).decode(), end='')
