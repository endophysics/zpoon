"""Paths of the v4.37.1 module artifacts, independent of their producer.

Raw ``lean -o`` does not produce a Lake trace.  Overlay builders must discard
all five paths for every replaced module, rebuild its reverse dependency
closure, and copy rather than link sealed artifacts; this helper does not
assert that any of the paths exists or that the remaining cache is valid.
"""
from pathlib import Path


def module_files(olean: Path) -> dict[str, Path]:
    """Return the complete public/private/interpreter artifact group."""
    if olean.suffix != '.olean':
        raise ValueError('expected an .olean path')
    stem = olean.with_suffix('')
    return {suffix: Path(str(stem) + suffix) for suffix in
            ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')}
