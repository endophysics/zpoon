"""Paths of the v4.37.1 module artifacts, independent of their producer.

Raw ``lean -o`` does not produce a Lake trace.  Overlay builders must discard
all five paths for every replaced module, rebuild its reverse dependency
closure, and copy rather than link sealed artifacts; this helper does not
assert that any of the paths exists or that the remaining cache is valid.
"""
from pathlib import Path
import os
import re
import tomllib


def selected_lake() -> str:
    return os.environ.get('ZPOON_LAKE', 'lake')


def checked_lean_toolchain(root: Path, reported: str) -> dict:
    """Check the observed release and source commit, not the host triple."""
    lean = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    version = re.search(r'\bversion ([^,\s)]+).*?\bcommit ([^,\s)]+)', reported) if isinstance(reported, str) else None
    if not version or version.groups() != (lean['release'].removeprefix('v'), lean['source_commit']):
        raise ValueError(f'wrong Lean toolchain: {reported}')
    return lean


def require_standalone(lean: Path) -> None:
    """The library and raw-Lean overlays must not acquire a second package root."""
    config = lean / 'lakefile.toml'
    manifest = lean / 'lake-manifest.json'
    alternate = lean / 'lakefile.lean'
    if (lean.is_symlink() or config.is_symlink() or manifest.is_symlink() or
            alternate.is_symlink() or alternate.exists()):
        raise ValueError('indirect or alternate Lean workspace configuration')
    # Source-only overlays have neither Lake file.
    project = tomllib.loads(config.read_text()) if config.exists() else {}
    if project.get('require', []) != []:
        raise ValueError('unexpected Lean package dependency')
    if manifest.exists() or project.get('name') == 'zcashLean':
        if __package__:
            from .offline_config import strict_json
        else:
            from offline_config import strict_json
        if not manifest.is_file():
            raise ValueError('missing Lean package manifest')
        lock = strict_json(manifest.read_bytes(), manifest)
        if not isinstance(lock, dict) or lock.get('packages') != []:
            raise ValueError('unexpected Lean manifest dependencies')
        if project.get('name') == 'zcashLean' and (
                lock != {'version': '1.3.0', 'name': 'zcashLean', 'packages': [],
                         'packagesDir': '.lake/packages', 'lakeDir': '.lake', 'fixedToolchain': False}
                or lock['fixedToolchain'] is not False):
            raise ValueError('invalid zcashLean package manifest')


def search_path(lean: Path, *roots: Path) -> str:
    """Use only the requested project or overlay artifact roots."""
    require_standalone(lean)
    paths = [str(path) for path in roots]
    if any(os.pathsep in path for path in paths):
        raise ValueError('multiple or invalid Lean artifact roots')
    return os.pathsep.join(paths)


def module_files(olean: Path) -> dict[str, Path]:
    """Return the complete public/private/interpreter artifact group."""
    if olean.suffix != '.olean':
        raise ValueError('expected an .olean path')
    stem = olean.with_suffix('')
    return {suffix: Path(str(stem) + suffix) for suffix in
            ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')}
