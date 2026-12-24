"""Read-only preflight for the original 14 capsules and recovered metadata."""
from pathlib import Path
import hashlib
import sys

# Original delivery ledger, not computed from the directory under review.
LEDGER = '67b83a5c0817cf7106adaa4f43e2950b82250c654dd90b6150d868f9557a7f5d'


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def verify(directory):
    directory = directory.resolve()

    def check(name, expected):
        path = directory / name
        if not path.is_file():
            raise ValueError(f'missing required delivery input: {name}')
        if path.resolve() != path or path.stat().st_nlink != 1 or digest(path) != expected:
            raise ValueError(f'substituted delivery input: {name}')

    check('SHA256SUMS', LEDGER)
    files = {}
    for line in (directory / 'SHA256SUMS').read_text().splitlines():
        sha, name = line.split('  ', 1)
        files[name] = sha
    for name in sorted(files, key=lambda n: n.endswith('.tar.xz')):
        check(name, files[name])
    for path in directory.rglob('*'):
        name = path.relative_to(directory).as_posix()
        if name not in files and name not in ('SHA256SUMS', 'review-logs'):
            raise ValueError(f'unexpected delivery input: {name}')
    return files


if __name__ == '__main__':
    entries = verify(Path(sys.argv[1]))
    print(f'Authenticated {len(entries)} original files against SHA256SUMS {LEDGER}')
