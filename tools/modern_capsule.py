"""Portable modern review files: bind the Git executable bit, not host permissions."""
from __future__ import annotations

import hashlib
from pathlib import Path
import shutil
import stat
import tempfile


def permissions(path: Path) -> int:
    mode = path.lstat().st_mode
    if not stat.S_ISREG(mode) or mode & 0o7000:
        raise ValueError(f'not a safe regular file: {path}')
    return 0o700 if mode & 0o111 else 0o600


def record(path: Path) -> dict:
    mode = permissions(path)
    with path.open('rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    return dict(sha256=digest, bytes=path.stat().st_size, gitMode='100755' if mode == 0o700 else '100644')


def restore_mode(path: Path, mode: int) -> None:
    if mode not in (0o600, 0o700):
        raise ValueError(f'unselected archive mode: {mode:o}')
    path.chmod(mode)


def check_zip(package: Path, *, challenge=False) -> tuple[int, int]:
    import zip_source
    rows = zip_source.check(package)
    executables = [name for name, row in rows.items() if row['mode'] == '100755']
    if challenge:
        with tempfile.TemporaryDirectory() as temp:
            copy = Path(temp) / 'source'
            shutil.copytree(package, copy)
            name = executables[0]
            path = copy / 'zcash-zips-source' / name
            before = record(path)
            path.chmod(0o600)
            if record(path) != dict(before, gitMode='100644'):
                raise ValueError('mode-only challenge changed other file properties')
            try:
                zip_source.check(copy)
            except ValueError as failure:
                if str(failure) != f'pinned source mode changed: {name}':
                    raise
            else:
                raise ValueError('mode-only change passed ZIP validation')
    return len(rows), len(executables)
