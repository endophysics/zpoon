"""Regular-file transport for a detached, independently selected reader."""
import hashlib
import io
import json
from pathlib import Path
import shutil
import stat
import tarfile
import unicodedata


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f'duplicate JSON key: {key}')
        result[key] = value
    return result


def load(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def relative(name):
    path = Path(name)
    require(path.parts and not path.is_absolute() and '..' not in path.parts and path.as_posix() == name
            and not any(c in name for c in ('\\', ':', '\x00')), f'bad dependency path: {name}')
    return path


def regular(path):
    require(path.is_file() and path.absolute() == path.resolve() and path.stat().st_nlink == 1,
            f'missing or indirect dependency: {path}')


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def archive_files(root):
    result = set()
    for path in root.rglob('*'):
        mode = path.lstat().st_mode
        if stat.S_ISDIR(mode):
            continue
        require(stat.S_ISREG(mode) and path.stat().st_nlink == 1, f'indirect archive member: {path}')
        result.add(path.relative_to(root).as_posix())
    return result


def select_checker(root, trusted):
    # All imports below the issued tools path must be regular source files
    # identical to the independently distributed reader. No bytecode, native
    # extensions, packages or archive-defined import hooks are permitted.
    issued = root / 'tools'
    require(not issued.is_symlink() and issued.resolve() != trusted.resolve(), 'use an independent trusted reader')
    scripts = {p.name: p for p in trusted.glob('*.py')}
    require({p.name for p in issued.iterdir()} == set(scripts), 'unexpected checker files')
    for name, script in scripts.items():
        regular(issued / name)
        require(digest(issued / name) == digest(script), f'untrusted checker: {name}')


def unpack(archive, destination, manifest, expected, *, preserve_executable=False):
    """Never extract a tar path, mode or link. Publish only a complete fresh directory."""
    import tempfile
    require(not destination.exists() and not destination.is_symlink(), 'extraction requires a fresh directory')
    seen = set()
    with tempfile.TemporaryDirectory(dir=destination.parent) as temp:
        root = Path(temp) / 'issued'
        root.mkdir()
        with tarfile.open(archive, 'r|*') as package:
            for member in package:
                path = root / relative(member.name)
                key = unicodedata.normalize('NFC', member.name).casefold()
                require(key not in seen and member.type in (tarfile.REGTYPE, tarfile.AREGTYPE)
                        and not member.linkname and member.sparse is None and member.size >= 0,
                        f'duplicate or unsafe archive member: {member.name}')
                seen.add(key)
                path.parent.mkdir(parents=True, exist_ok=True)
                with package.extractfile(member) as source, path.open('xb') as target:
                    shutil.copyfileobj(source, target)
                require(path.stat().st_size == member.size, f'truncated member: {member.name}')
                if preserve_executable and member.mode & 0o111:
                    path.chmod(0o755)
        require(digest(root / manifest) == expected, f'bad dependency: {manifest}')
        root.rename(destination)


def pack(archive, files, manifest, data, *, preserve_executable=False):
    # XZ's larger dictionary keeps repeated Lean module and export data compact.
    # Retain gzip for existing deliveries; unpack already detects both formats.
    if Path(archive).suffix == '.xz':
        output = tarfile.open(archive, 'x:xz', preset=1)
    else:
        output = tarfile.open(archive, 'x:gz', compresslevel=5)
    with output as package:
        for name, path in sorted(files.items()):
            relative(name)
            require(name != manifest and path.is_file() and path.resolve() == path,
                    f'missing or indirect dependency: {name}')
            header = tarfile.TarInfo(name)
            header.size = path.stat().st_size
            if preserve_executable and path.stat().st_mode & 0o111:
                header.mode = 0o755
            with path.open('rb') as stream:
                package.addfile(header, stream)
        header = tarfile.TarInfo(manifest)
        header.size = len(data)
        package.addfile(header, io.BytesIO(data))
    return hashlib.sha256(data).hexdigest()
