"""Issue an inspectable source snapshot; never run code from an archive.

The runtime capsule and this source archive are separate.  Inspect the source
and select a trusted reader independently before consuming the runtime capsule.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import tarfile
import tempfile
import tomllib

if __package__:
    from .observations import source_closure
    from .source_identity import verify_vendor
else:
    from observations import source_closure
    from source_identity import verify_vendor

SDK = (('sapling-crypto', '0.9.0'), ('zcash_note_encryption', '0.5.1'), ('jubjub', '0.11.1'))
MANIFEST = 'source-manifest.json'
SKIP = {'.git', '.lake', 'target', '__pycache__', '.cargo-home'}
GENERATED_INPUTS = ('examples/downstream/lake-manifest.json',)
RECOVERY_UNTRACKED = frozenset({
    'crates/offline-native/src/historical/sapling_recovery.rs',
    'crates/offline-native/src/historical/sapling_recovery_fixture.rs',
    'examples/downstream/SaplingRecovery.lean',
    'fixtures/golden/sapling-recovery-model.json',
    'fixtures/golden/sapling-recovery-nu7-h412.json',
    'lean/Tests/SaplingRecovery.lean',
    'lean/Tests/SaplingRecoveryWitness.lean',
    'lean/Zcash/Chain/Historical/SaplingRecoveryProofs.lean',
    'lean/Zcash/Pools/Sapling/Recovery/Exec.lean',
    'lean/Zcash/Pools/Sapling/Recovery/Proofs.lean',
    'lean/Zcash/Pools/Sapling/Recovery/Replay.lean',
    'lean/Zcash/Pools/Sapling/Recovery/ReplayProofs.lean',
    'lean/Zcash/Pools/Sapling/Recovery/Spec.lean',
    'lean/Zcash/Pools/Sapling/Recovery/Types.lean',
    'lean/Zcash/Validation/Historical/SaplingRecoveryExec.lean',
    'lean/Zcash/Validation/Historical/SaplingRecoveryProofs.lean',
    'lean/Zcash/Validation/Historical/SaplingRecoverySpec.lean',
    'tests/test_sapling_recovery.py',
    'tests/test_sapling_recovery_gate.py',
    'tests/test_sapling_recovery_mutations.py',
    'tests/test_sapling_recovery_native.py',
    'tests/test_sapling_recovery_source.py',
    'tests/test_sapling_recovery_transport.py',
    'tools/sapling_recovery_build.py',
    'tools/sapling_recovery_capsule.py',
    'tools/sapling_recovery_mutations.py',
    'tools/sapling_recovery_native.py',
    'tools/sapling_recovery_qualification.py',
    'tools/sapling_recovery_reference.py',
    'tools/sapling_recovery_sessions.py',
    'tools/sapling_recovery_source.py',
    'tools/sapling_recovery_transport.py',
})


def _git(root: Path, *args: str) -> bytes:
    return subprocess.run(['git', '-C', str(root), *args], check=True, stdout=subprocess.PIPE).stdout


def _paths(data: bytes) -> list[str]:
    return [os.fsdecode(p) for p in data.split(b'\0') if p]


def _relevant(path: str) -> bool:
    # Exact paths avoid accidentally publishing a user's similarly named files.
    return path in RECOVERY_UNTRACKED


def _untracked(root: Path) -> list[str]:
    return _paths(_git(root, 'ls-files', '--others', '--exclude-standard', '-z'))


def _sha(path: Path) -> str:
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def reader_identity(root: Path) -> dict:
    """Identify all Python tools used by the trusted reader, without Git."""
    tools = Path(root) / 'tools'
    if not tools.is_dir():
        raise ValueError(f'missing trusted reader tools: {tools}')
    reader = {}
    for path in sorted(tools.glob('*.py')):
        if path.is_symlink() or not path.is_file():
            raise ValueError(f'indirect trusted reader tool: {path}')
        reader[path.name] = _sha(path)
    if 'sapling_recovery_capsule.py' not in reader:
        raise ValueError('missing Sapling capsule reader')
    reader_hash = hashlib.sha256(json.dumps(reader, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    return {'entrypoint': 'tools/sapling_recovery_capsule.py', 'pythonToolsSha256': reader_hash}


def checkout(root: Path) -> dict:
    """Return the JSON-safe producer checkout identity for dependencies.json.

    Dirty tracked entries include staged and unstaged status; untracked entries
    list only automatically selected recovery sources. Other untracked names
    are deliberately not disclosed. The closure binds all actual build inputs.
    """
    root = Path(root).resolve(strict=True)
    commit = _git(root, 'rev-parse', '--verify', 'HEAD').decode().strip()
    raw = _git(root, 'status', '--porcelain=v1', '-z', '--untracked-files=no').split(b'\0')
    entries = []
    i = 0
    while i < len(raw) and raw[i]:
        item = os.fsdecode(raw[i]); i += 1
        row = {'path': item[3:], 'status': item[:2]}
        if 'R' in item[:2] or 'C' in item[:2]:
            row['from'] = os.fsdecode(raw[i]); i += 1
        entries.append(row)
    untracked = _untracked(root)
    entries.extend({'path': p, 'status': '??'} for p in untracked if _relevant(p))
    entries.extend({'path': p, 'status': 'generated'} for p in GENERATED_INPUTS if (root / p).is_file())
    return {'commit': commit, 'dirty': bool(entries or untracked),
            'dirtyEntries': sorted(entries, key=lambda x: (x['path'], x['status'])),
            'otherUntrackedCount': sum(not _relevant(p) for p in untracked),
            'reader': reader_identity(root), 'sourceSha256': source_closure(root)}


def _safe_name(name: str) -> PurePosixPath:
    p = PurePosixPath(name)
    if not name or p.is_absolute() or '..' in p.parts or p.as_posix() != name or '\\' in name:
        raise ValueError(f'unsafe source path: {name!r}')
    return p


def _copy(root: Path, destination: Path, name: str) -> None:
    p = _safe_name(name)
    source = root.joinpath(*p.parts)
    # Never traverse a symlink in a parent component, even if it points inward.
    for parent in list(source.parents)[:-1]:
        if parent == root:
            break
        if parent.is_symlink():
            raise ValueError(f'symlinked source directory: {name}')
    mode = source.lstat().st_mode
    target = destination.joinpath(*p.parts)
    target.parent.mkdir(parents=True, exist_ok=True)
    if stat.S_ISLNK(mode):
        link = os.readlink(source)
        resolved = (source.parent / link).resolve(strict=False)
        if os.path.isabs(link) or not resolved.is_relative_to(root):
            raise ValueError(f'escaping source symlink: {name}')
        target.symlink_to(link)
    elif stat.S_ISREG(mode):
        shutil.copy2(source, target, follow_symlinks=False)
    else:
        raise ValueError(f'unsupported source object: {name}')


def _vendor(root: Path) -> list[str]:
    directory = root / 'vendor/zebra'
    pin = json.loads((root / 'requirements/vendor-zebra.json').read_text())
    verify_vendor(root, pin['revision'])
    result = []
    for base, dirs, files in os.walk(directory, followlinks=False):
        dirs[:] = sorted(set(dirs) - {'.git', 'target', '__pycache__', '.DS_Store'})
        for name in dirs[:]:
            if (Path(base) / name).is_symlink():
                result.append((Path(base) / name).relative_to(root).as_posix())
                dirs.remove(name)
        result.extend((Path(base) / name).relative_to(root).as_posix()
                      for name in files if name not in {'.git', 'target', '__pycache__', '.DS_Store'})
    return result


def _sdk(root: Path, destination: Path) -> list[dict]:
    lock = tomllib.loads((root / 'Cargo.lock').read_text())
    cargo_home = Path(os.environ.get('CARGO_HOME', Path.home() / '.cargo'))
    result = []
    for name, version in SDK:
        packages = [p for p in lock['package'] if p['name'] == name and p['version'] == version
                    and p.get('source') == 'registry+https://github.com/rust-lang/crates.io-index']
        if len(packages) != 1 or 'checksum' not in packages[0]:
            raise ValueError(f'missing exact locked SDK crate: {name} {version}')
        checksum = packages[0]['checksum']
        candidates = sorted((cargo_home / 'registry/cache').glob(f'*/{name}-{version}.crate'))
        source = next((p for p in candidates if p.is_file() and _sha(p) == checksum), None)
        if source is None:
            raise ValueError(f'locked SDK crate unavailable or checksum mismatch: {name} {version}; populate Cargo cache')
        prefix = f'{name}-{version}'
        destination.mkdir(parents=True, exist_ok=True)
        crate = destination / f'{prefix}.crate'
        shutil.copyfile(source, crate)
        if _sha(crate) != checksum:
            raise ValueError(f'SDK crate changed while copying: {name} {version}')
        seen = set()
        with tarfile.open(crate, 'r:gz') as package:
            for member in package:
                path = _safe_name(member.name.rstrip('/'))
                if path.parts[0] != prefix or str(path) in seen:
                    raise ValueError(f'unsafe or duplicate SDK member: {member.name}')
                seen.add(str(path))
                out = destination.joinpath(*path.parts)
                if member.isdir():
                    out.mkdir(parents=True, exist_ok=True)
                elif member.isfile() and not member.issym() and not member.islnk():
                    out.parent.mkdir(parents=True, exist_ok=True)
                    with package.extractfile(member) as inp, out.open('xb') as dst:
                        shutil.copyfileobj(inp, dst)
                else:
                    raise ValueError(f'unsupported SDK member: {member.name}')
        result.append({'name': name, 'version': version, 'crateSha256': checksum,
                       'cratePath': f'sdk/{prefix}.crate',
                       'source': 'Cargo.lock crates.io checksum', 'path': 'sdk/' + prefix})
    return result


def issue(root: Path, runtime: Path, archive: Path, extra_untracked: tuple[str, ...] = ()) -> dict:
    root = Path(root).resolve(strict=True)
    runtime = Path(runtime).resolve(strict=True)
    archive = Path(archive).absolute()
    if archive.exists() or archive.is_symlink():
        raise ValueError('archive must not exist')
    deps = json.loads((runtime / 'dependencies.json').read_text())
    identity = checkout(root)
    if deps.get('checkout') != identity or deps.get('sourceSha256') != identity['sourceSha256']:
        raise ValueError('runtime checkout or source closure differs from producer checkout')
    tracked = _paths(_git(root, 'ls-files', '-z'))
    untracked = _untracked(root)
    extras = set(extra_untracked)
    if not extras <= set(untracked):
        raise ValueError('explicit untracked sources must be unignored untracked files')
    files = {p for p in tracked if p != 'vendor/zebra' and (root / p).exists() or
             p != 'vendor/zebra' and (root / p).is_symlink()}
    files.update(p for p in untracked if _relevant(p) or p in extras)
    files.update(p for p in GENERATED_INPUTS if (root / p).is_file() or (root / p).is_symlink())
    files.update(_vendor(root))
    # Check out-of-scope generated artifacts are never transported, even if staged.
    files = {p for p in files if not (set(PurePosixPath(p).parts) & SKIP)}
    with tempfile.TemporaryDirectory(prefix='sapling-source-', dir=archive.parent) as temp:
        stage = Path(temp)
        tree = stage / 'checkout'
        tree.mkdir()
        for name in sorted(files):
            _copy(root, tree, name)
        copied = source_closure(tree)
        if copied != identity['sourceSha256']:
            raise ValueError('source snapshot differs from source_closure; inspect excluded untracked/ignored inputs and explicitly include only intended sources')
        sdk = _sdk(root, stage / 'sdk')
        if checkout(root) != identity:
            raise ValueError('checkout changed while issuing source archive')
        roles = {}
        paths = sorted(p for p in stage.rglob('*') if p.is_file() or p.is_symlink())
        for p in paths:
            rel = p.relative_to(stage).as_posix()
            roles[rel] = {'symlink': os.readlink(p)} if p.is_symlink() else {'sha256': _sha(p), 'bytes': p.stat().st_size}
        manifest = {'schemaVersion': 1, 'checkout': identity, 'sourceSha256': copied,
                    'buildInputs': {'sourceSha256': copied, 'cargoLockSha256': _sha(tree / 'Cargo.lock'),
                                    'toolchainsLockSha256': _sha(tree / 'toolchains.lock.toml'),
                                    'leanToolchainSha256': _sha(tree / 'lean/lean-toolchain')},
                    'sdk': sdk, 'roles': roles}
        data = (json.dumps(manifest, sort_keys=True, indent=2, ensure_ascii=True) + '\n').encode()
        temporary = stage / 'archive.tar.gz'
        with tarfile.open(temporary, 'x:gz') as package:
            for p in paths:
                package.add(p, arcname=p.relative_to(stage).as_posix(), recursive=False)
            info = tarfile.TarInfo(MANIFEST); info.size = len(data); info.mode = 0o644
            package.addfile(info, io.BytesIO(data))
        # Atomic no-clobber publication; do not follow a destination symlink.
        os.link(temporary, archive)
    return {'archive': str(archive), 'archiveSha256': _sha(archive),
            'manifestSha256': hashlib.sha256(data).hexdigest(), 'sourceSha256': copied}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('runtime', type=Path, help='runtime directory containing dependencies.json')
    parser.add_argument('archive', type=Path, help='new source-only .tar.gz path')
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument('--include-untracked', action='append', default=[], metavar='PATH',
                        help='explicitly include an additional unignored untracked source (repeatable)')
    args = parser.parse_args()
    print(json.dumps(issue(args.root, args.runtime, args.archive, tuple(args.include_untracked)), sort_keys=True))


if __name__ == '__main__':
    main()
