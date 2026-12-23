"""Paths of the v4.37.1 module artifacts, independent of their producer.

Raw ``lean -o`` does not produce a Lake trace.  Overlay builders must discard
all five paths for every replaced module, rebuild its reverse dependency
closure, and copy rather than link sealed artifacts; this helper does not
assert that any of the paths exists or that the remaining cache is valid.
"""
from pathlib import Path
import os
import tomllib


def dependency_selected(lean: Path) -> bool:
    """A missing selected package must not turn a workspace into a legacy one."""
    if lean.is_dir() and any(entry.name == 'ethlib' for entry in lean.iterdir()):
        return True
    config = lean / 'lakefile.toml'
    return config.is_file() and bool(tomllib.loads(config.read_text()).get('require', []))


def search_path(lean: Path, *roots: Path) -> str:
    """Resolve the selected dependency before adding its compiled import root."""
    paths = [str(path) for path in roots]
    if any(os.pathsep in path for path in paths):
        raise ValueError('multiple or invalid Lean artifact roots')
    if dependency_selected(lean):
        if __package__:
            from .ethlib_dependency import verified_library
        else:
            from ethlib_dependency import verified_library
        path = str(verified_library(lean))
        if os.pathsep in path:
            raise ValueError('multiple or invalid Lean dependency roots')
        paths.append(path)
    return os.pathsep.join(paths)


def module_library(lean: Path, module: str) -> Path:
    """Map a closure-verified module to its actual Lake producer."""
    package = lean / 'ethlib' if module.partition('.')[0] == 'EthLib' else lean
    return package / '.lake/build/lib/lean'


def module_files(olean: Path) -> dict[str, Path]:
    """Return the complete public/private/interpreter artifact group."""
    if olean.suffix != '.olean':
        raise ValueError('expected an .olean path')
    stem = olean.with_suffix('')
    return {suffix: Path(str(stem) + suffix) for suffix in
            ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')}
