"""Paths of the v4.37.1 module artifacts, independent of their producer.

Raw ``lean -o`` does not produce a Lake trace.  Overlay builders must discard
all five paths for every replaced module, rebuild its reverse dependency
closure, and copy rather than link sealed artifacts; this helper does not
assert that any of the paths exists or that the remaining cache is valid.
"""
from hashlib import sha256
from pathlib import Path
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tomllib


def selected_lake() -> str:
    return os.environ.get('ZPOON_LAKE', 'lake')


def checked_lean_toolchain(root: Path, reported: str) -> dict:
    """Check the observed release and source commit, not the host triple."""
    lean = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    version = re.search(r'\bversion ([^,\s)]+).*?\bcommit ([^,\s)]+)', reported) if isinstance(reported, str) else None
    if not version or version.groups() != (lean['release'].removeprefix('v'), lean['source_commit']):
        raise ValueError(f'wrong Lean toolchain: {reported}')
    if lean.get('mathlib_revision') != MATHLIB_REVISION or 'no_mathlib' in lean:
        raise ValueError('toolchain lock disagrees with the pinned Mathlib dependency')
    return lean


MATHLIB_REVISION = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
_MATHLIB_URL = 'https://github.com/leanprover-community/mathlib4.git'
_PACKAGES = Path('.lake/packages')
_ARTIFACTS = Path('.lake/build/lib/lean')
_COMMUNITY = 'leanprover-community'
_GIT_PINS = (
    ('mathlib', '', _MATHLIB_URL, MATHLIB_REVISION, MATHLIB_REVISION, 'lean'),
    ('plausible', _COMMUNITY, 'plausible', 'a8bf4891aaf66ddc65658bd750547a9bf92d24e9', 'main', 'toml'),
    ('LeanSearchClient', _COMMUNITY, 'LeanSearchClient', 'bb1df0f7eae8bd95584b37b5f6bd33c6440d2e3c', 'main', 'toml'),
    ('importGraph', _COMMUNITY, 'import-graph', 'f0ec96a5dd1e6b3bc30b24b8d4a8654f44400fb4', 'main', 'toml'),
    ('proofwidgets', _COMMUNITY, 'ProofWidgets4', 'b73b2425e20b658d63cd5ae2ed30be6348834470', 'main', 'lean'),
    ('aesop', _COMMUNITY, 'aesop', 'ca855b22e68cfea2e5c1c10cc7df40ed293e1cc2', 'master', 'toml'),
    ('Qq', _COMMUNITY, 'quote4', '18f91fdfbd847b5caa9f53cab0431d61a070bb7e', 'master', 'toml'),
    ('batteries', _COMMUNITY, 'batteries', '18769424d1fbdc9c879be31a1c59d2f3aa5622b1', 'main', 'toml'),
    ('Cli', 'leanprover', 'lean4-cli', '34f029c3662d55f9d83b8231c636030769aaa555', 'v4.37.0', 'toml'),
)
CORE_MODULES = frozenset({'Init', 'Lean', 'Std', 'Lake'})
PROJECT_MODULES = {'Zcash': '', 'Tests': '', 'CompElliptic': 'vendor', 'CompPoly': 'vendor',
                   'Clean': 'vendor', 'Ironwood': 'vendor'}
RETIRED_MODULES = frozenset({'ZpoonPallas', 'ZpoonIronwood'})
PACKAGE_MODULES = {
    'Mathlib': 'mathlib', 'Cache': 'mathlib', 'Plausible': 'plausible',
    'LeanSearchClient': 'LeanSearchClient', 'ImportGraph': 'importGraph',
    'ImportGraphLake': 'importGraph', 'ProofWidgets': 'proofwidgets', 'Aesop': 'aesop',
    'Qq': 'Qq', 'Batteries': 'batteries', 'Cli': 'Cli',
}


def expected_git_packages(*, inherited: bool = False) -> dict[str, dict]:
    """The reviewed Lake lock entries, keyed by package name, for project or client."""
    return {
        name: dict(name=name, type='git', scope=scope, subDir=None, rev=rev, inputRev=input_rev,
                   url=f'https://github.com/{scope}/{repo}' if scope else repo,
                   inherited=inherited or name != 'mathlib',
                   manifestFile='lake-manifest.json', configFile=f'lakefile.{extension}')
        for name, scope, repo, rev, input_rev, extension in _GIT_PINS
    }


def _package_files(lean: Path) -> tuple[Path, Path]:
    config = lean / 'lakefile.toml'
    manifest = lean / 'lake-manifest.json'
    alternate = lean / 'lakefile.lean'
    lake_dir = lean / '.lake'
    overrides = lake_dir / 'package-overrides.json'
    if (lean.absolute() != lean.resolve() or config.is_symlink() or manifest.is_symlink()
            or alternate.is_symlink() or alternate.exists() or lake_dir.is_symlink()
            or overrides.is_symlink() or overrides.exists()):
        raise ValueError('indirect or alternate Lean workspace configuration')
    return config, manifest


def _manifest_packages(manifest: Path, name: str, data: bytes) -> list:
    if __package__:
        from .offline_config import strict_json
    else:
        from offline_config import strict_json
    lock = strict_json(data, manifest)
    metadata = {'version': '1.3.0', 'name': name, 'packagesDir': str(_PACKAGES),
                'lakeDir': '.lake', 'fixedToolchain': False}
    if (not isinstance(lock, dict) or {k: v for k, v in lock.items() if k != 'packages'} != metadata
            or lock['fixedToolchain'] is not False or not isinstance(lock.get('packages'), list)):
        raise ValueError(f'invalid {name} package manifest')
    return lock['packages']


def _project_config(config: Path) -> dict:
    if not config.is_file():
        raise ValueError('missing Lean package configuration')
    project = tomllib.loads(config.read_text())
    if (project.get('packagesDir', str(_PACKAGES)) != str(_PACKAGES)
            or project.get('lakeDir', '.lake') != '.lake'):
        raise ValueError('alternate Lean package directories')
    return project


def require_fixture_package(lean: Path) -> None:
    """Admit an explicitly selected, named, dependency-free Lake control."""
    config, manifest = _package_files(lean)
    project = _project_config(config)
    name = project.get('name')
    if not isinstance(name, str) or not name or name == 'zcashLean' or project.get('require', []) != []:
        raise ValueError('invalid dependency-free Lean fixture configuration')
    if manifest.exists() and _manifest_packages(manifest, name, manifest.read_bytes()):
        raise ValueError('unexpected Lean fixture dependencies')


def require_package(lean: Path, *, retained_435: bool = False) -> None:
    """Validate the unified package and every pinned Lake dependency entry."""
    config, manifest = _package_files(lean)
    project = _project_config(config)
    if not manifest.is_file():
        raise ValueError('missing Lean package manifest')
    if project.get('name') != 'zcashLean':
        raise ValueError('invalid zcashLean package configuration')
    data = manifest.read_bytes()
    if retained_435:
        # Exact pre-schema-change dependency-free producer lock, read-only.
        toolchain = lean / 'lean-toolchain'
        if (project.get('require', []) != [] or
                sha256(data).hexdigest() != '8e69b732648cab8b31367ee4c5446d133fff5eed74a94d128529e43fc96c7976' or
                toolchain.is_symlink() or not toolchain.is_file() or
                toolchain.read_text().strip() != 'leanprover/lean4:v4.35.0'):
            raise ValueError('foreign retained Lake package')
        return
    direct = {'name': 'mathlib', 'git': _MATHLIB_URL, 'rev': MATHLIB_REVISION}
    if project.get('require') != [direct]:
        raise ValueError('unexpected Lean package dependency')
    expected = expected_git_packages()
    for entry in _manifest_packages(manifest, 'zcashLean', data):
        name = entry.get('name') if isinstance(entry, dict) else None
        wanted = expected.pop(name, None) if isinstance(name, str) else None
        if entry != wanted or wanted is None or entry['inherited'] is not wanted['inherited']:
            raise ValueError(f'unexpected Lean manifest dependency: {name}')
    if expected:
        raise ValueError('missing Lean manifest dependencies: ' + ', '.join(expected))


def source_workspace(lean: Path, *, source_only: bool = False) -> bool:
    """Return whether a source walker is operating on a real unified package."""
    config, manifest = _package_files(lean)
    if not config.exists() and not manifest.exists() and (
            source_only or not ((lean / 'lean-toolchain').exists() or (lean / 'lean-toolchain').is_symlink())):
        return False
    require_package(lean)
    return True


def package_source_root(lean: Path, name: str) -> Path:
    return lean / _PACKAGES / name


def _git_bytes(checkout: Path, *args: str) -> bytes:
    env = {key: value for key, value in os.environ.items() if not key.startswith('GIT_')}
    return subprocess.run(['git', '--no-replace-objects', '--no-optional-locks', '-C', str(checkout),
                           '-c', 'core.fsmonitor=false', '-c', 'core.hooksPath=/dev/null', *args],
                          check=True, capture_output=True, env=env | {'GIT_TERMINAL_PROMPT': '0'}).stdout


def git_checkout_command(checkout: Path, *args: str) -> str:
    return _git_bytes(checkout, *args).decode().strip()


def _object_id(kind: bytes, data: bytes) -> bytes:
    digest = hashlib.sha1(kind + b' ' + str(len(data)).encode() + b'\0')
    digest.update(data)
    return digest.digest()


def _lake_outputs(directory: Path) -> None:
    # Only build/ is staged. Lake's compiled configuration and a dependency's
    # own nested workspace are local to the producer, never client inputs.
    for child in directory.iterdir():
        if child.name not in ('build', 'config', 'packages') or child.is_symlink() or not child.is_dir():
            raise ValueError(f'unexpected Lake input: {child}')


def _worktree_id(directory: Path, relative: str, links: dict[str, bytes]) -> bytes:
    """Recreate the Git tree from disk, not the index, attributes or ignore rules."""
    entries = []
    with os.scandir(directory) as children:
        for child in children:
            if not relative and child.name == '.git':
                continue
            name = relative + child.name
            info = child.stat(follow_symlinks=False)
            mode = info.st_mode
            if name in ('.lake', 'lean/.lake'):
                if not stat.S_ISDIR(mode):
                    raise ValueError(f'indirect Lake directory: {child.path}')
                _lake_outputs(Path(child.path))
                continue
            if name in links:
                if not stat.S_ISDIR(mode) or any(Path(child.path).iterdir()):
                    raise ValueError(f'expected unpopulated submodule: {child.path}')
                tag, oid = b'160000', links[name]
            elif stat.S_ISDIR(mode):
                tag, oid = b'40000', _worktree_id(Path(child.path), name + '/', links)
            elif stat.S_ISLNK(mode):
                tag, oid = b'120000', _object_id(b'blob', os.readlink(os.fsencode(child.path)))
            elif stat.S_ISREG(mode):
                # ProofWidgets writes this sidecar for the tracked npm lock.
                if name == 'widget/package-lock.json.hash' and info.st_size == 16:
                    trace = directory / 'package-lock.json.trace'
                    if trace.is_file() and not trace.is_symlink():
                        output = json.loads(trace.read_bytes())['outputs']
                        if Path(child.path).read_text() + '.art' == output:
                            continue
                tag = b'100755' if mode & stat.S_IXUSR else b'100644'
                with open(child.path, 'rb') as source:
                    if info.st_size < 128 * 1024:
                        oid = _object_id(b'blob', source.read())
                    else:
                        digest = hashlib.sha1(b'blob ' + str(info.st_size).encode() + b'\0')
                        oid = hashlib.file_digest(source, lambda: digest).digest()
            else:
                raise ValueError(f'unsupported Git checkout entry: {child.path}')
            raw = os.fsencode(child.name)
            # Git sorts directories as if their names ended with a slash.
            entries.append((raw + (b'/' if tag == b'40000' else b''), tag + b' ' + raw + b'\0' + oid))
    entries.sort()
    return _object_id(b'tree', b''.join(record for _, record in entries))


def _matches_commit(checkout: Path, revision: str) -> bool:
    commit = _git_bytes(checkout, 'cat-file', 'commit', revision)
    if _object_id(b'commit', commit).hex() != revision:
        return False
    links = {}
    if (checkout / '.gitmodules').is_file():
        for row in _git_bytes(checkout, 'ls-tree', '-rz', '--full-tree', revision).split(b'\0'):
            if row.startswith(b'160000 commit '):
                header, path = row.split(b'\t', 1)
                links[os.fsdecode(path)] = bytes.fromhex(header.split()[2].decode())
    return commit.startswith(b'tree ' + _worktree_id(checkout, '', links).hex().encode() + b'\n')


def pinned_git_checkout(checkout: Path, revision: str, *, untracked: bool) -> None:
    git_dir = checkout / '.git'
    alternates = git_dir / 'objects/info/alternates'
    if (checkout != checkout.resolve() or git_dir.is_symlink() or not git_dir.is_dir() or
            (git_dir / 'commondir').exists() or alternates.resolve() != alternates or
            alternates.exists() or alternates.is_symlink()):
        raise ValueError(f'expected a self-contained Git checkout: {checkout}')
    if (not re.fullmatch('[0-9a-f]{40}', revision) or
            git_checkout_command(checkout, 'rev-parse', '--show-toplevel') != str(checkout) or
            git_checkout_command(checkout, 'rev-parse', 'HEAD') != revision or
            git_checkout_command(checkout, 'status', '--porcelain', f'--untracked-files={"all" if untracked else "no"}') or
            not _matches_commit(checkout, revision)):
        raise ValueError(f'installed Git checkout differs from the requested commit: {checkout}')


def provision_dependencies(source_lean: Path, client: Path, *, packages_dir: Path | None = None) -> None:
    """Stage independent pinned Git checkouts without copying nested workspaces."""
    require_package(source_lean)
    source = source_lean.absolute() / _PACKAGES if packages_dir is None else packages_dir.resolve(strict=True)
    destination = client.resolve() / _PACKAGES
    if source == destination or destination != destination.resolve():
        raise ValueError(f'non-isolated client package cache: {destination}')
    overrides = destination.parent / 'package-overrides.json'
    if overrides.exists() or overrides.is_symlink():
        raise ValueError(f'alternate client dependencies: {destination.parent}')
    destination.mkdir(parents=True, exist_ok=True)
    copy = ['cp', '-cRp'] if sys.platform == 'darwin' else ['cp', '-a', '--reflink=auto']
    for name, entry in expected_git_packages().items():
        original, clone = source / name, destination / name
        pinned_git_checkout(original, entry['rev'], untracked=True)
        if not clone.exists() and not clone.is_symlink():
            cache = original / '.lake/build'
            clone.mkdir()
            members = [str(path) for path in original.iterdir() if path.name != '.lake']
            subprocess.run([*copy, *members, str(clone)], check=True)
            if cache.is_dir():
                (clone / '.lake').mkdir()
                subprocess.run([*copy, str(cache), str(clone / '.lake/build')], check=True)
        pinned_git_checkout(clone, entry['rev'], untracked=True)
        if (clone / '.lake/packages').exists():
            raise ValueError(f'nested client dependency workspace: {clone}')


def package_artifact_roots(lean: Path) -> tuple[Path, ...]:
    """Locate only the locked dependency caches; not every dependency needs compilation."""
    require_package(lean)
    roots = []
    for name in expected_git_packages():
        root = package_source_root(lean, name) / _ARTIFACTS
        if root.resolve() != root.absolute():
            raise ValueError(f'indirect Lean package artifact root: {root}')
        if root.is_dir():
            _check_shadowing(root, {prefix for prefix, owner in PACKAGE_MODULES.items() if owner != name}
                             | PROJECT_MODULES.keys() | CORE_MODULES | RETIRED_MODULES)
            roots.append(root)
    return tuple(roots)


def _check_shadowing(root: Path, reserved) -> None:
    for prefix in reserved:
        # Lean chooses the search root by the first module component.
        for path in (root / prefix, *(root / (prefix + suffix)
                      for suffix in ('.lean', '.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig'))):
            if path.exists() or path.is_symlink():
                raise ValueError(f'Lean artifact root shadows a reserved module: {path}')


def guard_project_roots(lean: Path) -> None:
    """Reject conflicting sources and stale or competing compiled module roots before building."""
    lean = lean.resolve()
    local = lean / _ARTIFACTS
    if local.resolve() != local:
        raise ValueError(f'indirect Lean project artifact root: {local}')
    owners = {prefix: lean / root for prefix, root in PROJECT_MODULES.items()}
    dependencies = {prefix: package_source_root(lean, name) for prefix, name in PACKAGE_MODULES.items()}
    _check_shadowing(local, CORE_MODULES | RETIRED_MODULES | PACKAGE_MODULES.keys())
    for root in (lean, lean / 'vendor'):
        _check_shadowing(root, {name for name, owner in owners.items() if root != owner}
                         | CORE_MODULES | RETIRED_MODULES | PACKAGE_MODULES.keys())
    for key in ('LEAN_PATH', 'LEAN_SRC_PATH'):
        if (value := os.environ.get(key)) is None:
            continue
        compiled = key == 'LEAN_PATH'
        expected = ({name: local for name in owners} if compiled else owners) | {
            name: root / _ARTIFACTS if compiled else root for name, root in dependencies.items()
        }
        for item in value.split(os.pathsep):
            root = Path(os.path.abspath(item))
            if root.resolve() != root:
                raise ValueError(f'indirect ambient Lean root: {root}')
            _check_shadowing(root, {name for name, owner in expected.items() if root != owner} | RETIRED_MODULES)


def search_path(lean: Path, *roots: Path, source_only: bool = False) -> str:
    """Keep raw mutation cones isolated. Package-backed audits use Lake's environment."""
    paths = [str(root.absolute()) for root in roots]
    if len(set(paths)) != len(paths) or any(os.pathsep in p or root.resolve() != root.absolute()
                                           for p, root in zip(paths, roots)):
        raise ValueError('multiple or invalid Lean artifact roots')
    source_workspace(lean, source_only=source_only)
    for root in roots:
        _check_shadowing(root, PACKAGE_MODULES.keys() | CORE_MODULES | RETIRED_MODULES)
    return os.pathsep.join(paths)


MODULE_COMPANIONS = ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')


def module_files(olean: Path) -> dict[str, Path]:
    """Return the complete public/private/interpreter artifact group."""
    if olean.suffix != '.olean':
        raise ValueError('expected an .olean path')
    stem = olean.with_suffix('')
    return {suffix: Path(str(stem) + suffix) for suffix in MODULE_COMPANIONS}


def compiled_module_files(olean: Path, *, split: bool) -> dict[str, Path]:
    """Use the compiled module mode, not the presence of optional-looking files."""
    files = module_files(olean)
    if split:
        return files
    if any(path.exists() or path.is_symlink() for suffix, path in files.items() if suffix != '.olean'):
        raise ValueError(f'legacy module has stale split companions: {olean}')
    return {'.olean': olean}


def lake_executables(lean: Path) -> dict[str, str]:
    """Return the executable targets registered by this Lake workspace."""
    executable = {}
    for row in _project_config(lean / 'lakefile.toml').get('lean_exe', []):
        name, root = row.get('name'), row.get('root')
        if (not isinstance(name, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9-]*', name)
                or name in executable or not isinstance(root, str) or not root):
            raise ValueError('invalid or ambiguous Lake executable')
        executable[name] = root
    return executable
