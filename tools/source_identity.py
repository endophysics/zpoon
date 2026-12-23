"""Membership of qualification inputs and independent content identity of pinned Zebra."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tempfile

PIN = Path("requirements/vendor-zebra.json")
ZEBRA_UPSTREAM = "https://github.com/ZcashFoundation/zebra.git"
# Cargo and local tooling outputs are not part of the source export. In
# particular, .git can be a directory, pointer file, or link.
ADMIN = {".git", "target", "__pycache__", ".DS_Store"}


def _walk_error(error: OSError) -> None:
    raise error


# These outputs are never first-party source. A build which actually selects
# a Lake dependency must separately check its manifest and installed artifacts.
EXAMPLE_MANIFESTS = frozenset({'examples/public/lake-manifest.json',
                               'examples/downstream/lake-manifest.json'})


def metadata(name: str) -> bool:
    return any(part.startswith('._') or part == '.DS_Store' for part in Path(name).parts)


def qualification_files(root: Path, *, legacy: bool = False):
    """Walk maintained inputs, not Git's view of them. V1 is for sealed records only."""
    suffixes = {'.c', '.cxx', '.cpp', '.h', '.hpp', '.rs', '.lock', '.toml', '.lean', '.py',
                '.sh', '.json', '.nix', '.md'}
    skip = {'.git', '.lake', 'target', '__pycache__', '.cargo-home'}
    for tree in ('lean', 'crates', 'xtask', 'fuzz', 'requirements', 'tools', 'profiles', 'tests',
                 'fixtures', 'scripts', 'examples', 'decisions', 'docs'):
        base = root / tree
        if not legacy and base.is_symlink():
            raise ValueError(f'indirect source directory: {tree}')
        if not base.exists():
            continue
        for directory, children, names in os.walk(base, followlinks=False, onerror=_walk_error):
            directory = Path(directory)
            ignored = skip | {'artifacts', 'corpus'} if tree == 'fuzz' else skip
            children[:] = [child for child in children if child not in ignored and (legacy or not metadata(child))]
            if not legacy:
                for child in children:
                    if (directory / child).is_symlink():
                        raise ValueError(f'indirect source directory: {directory / child}')
            # The extracted package is an exact input set, including extensionless
            # assets such as its license. Keep build and metadata exclusions above.
            package_source = not legacy and tree == 'lean' and directory.is_relative_to(base / 'ethlib')
            for basename in names:
                if basename in skip or (not legacy and metadata(basename)):
                    continue
                path = directory / basename
                if not legacy and basename == 'lake-manifest.json' and path.relative_to(root).as_posix() in EXAMPLE_MANIFESTS:
                    continue
                if path.is_symlink() or package_source or tree == 'fixtures' or path.suffix in suffixes or basename in (
                        'lean-toolchain', 'Makefile', 'Dockerfile'):
                    if not legacy and path.is_symlink():
                        raise ValueError(f'indirect qualification source: {path}')
                    if not path.is_symlink() and not path.is_file():
                        raise ValueError(f'not a regular source: {path}')
                    yield path


def vendor_content(directory: Path) -> tuple[int, str]:
    """Hash relative names, object kinds and bytes; never follow directory links."""
    if not directory.is_dir():
        raise ValueError(f"missing vendored Zebra sources: {directory}")
    rows = []
    for base, directories, files in os.walk(directory, followlinks=False, onerror=_walk_error):
        directories[:] = sorted(set(directories) - ADMIN)
        for name in directories[:]:
            path = Path(base) / name
            if path.is_symlink():
                rows.append((path.relative_to(directory).as_posix(), "symlink", os.readlink(path)))
                directories.remove(name)
        for name in sorted(set(files) - ADMIN):
            path = Path(base) / name
            key = path.relative_to(directory).as_posix()
            mode = path.lstat().st_mode
            if stat.S_ISLNK(mode):
                rows.append((key, "symlink", os.readlink(path)))
            elif stat.S_ISREG(mode):
                with path.open("rb") as contents:
                    rows.append((key, "file", hashlib.file_digest(contents, "sha256").hexdigest()))
            else:
                raise ValueError(f"unsupported vendored source object: {key}")
    # Directory metadata and checkout roots do not participate in the fingerprint.
    encoded = json.dumps(sorted(rows), ensure_ascii=True, separators=(",", ":")).encode("ascii")
    return len(rows), hashlib.sha256(encoded).hexdigest()


def _checkout_revision(vendor: Path) -> str | None:
    marker = vendor / ".git"
    if not (marker.exists() or marker.is_symlink()):
        return None  # Do not mistake the enclosing first-party repository for Zebra.
    if marker.is_file():
        pointer = marker.read_text(encoding="utf-8").strip()
        if not pointer.startswith("gitdir: ") or not pointer[8:]:
            raise ValueError(f"unrecognized vendored Git pointer: {marker}")
        if not (vendor / pointer[8:]).exists():
            return None  # Extracted package carrying a pointer to absent checkout metadata.
    try:
        result = subprocess.run(["git", "-C", str(vendor), "rev-parse", "--show-toplevel", "HEAD"],
                                capture_output=True, text=True, check=False)
    except FileNotFoundError:
        return None
    lines = result.stdout.splitlines()
    if result.returncode != 0 or len(lines) != 2 or Path(lines[0]).resolve() != vendor.resolve():
        raise ValueError(f"could not check vendored Git metadata at {marker}: {result.stderr.strip()}")
    return lines[1]


def _read_pin(root: Path) -> dict:
    with (root / PIN).open("rb") as source:
        pin = json.load(source)
    if (not isinstance(pin, dict) or set(pin) != {"schemaVersion", "revision", "fileCount", "contentSha256"}
            or pin["schemaVersion"] != 1 or not isinstance(pin["revision"], str)
            or not re.fullmatch(r"[0-9a-f]{40}", pin["revision"])
            or type(pin["fileCount"]) is not int or pin["fileCount"] <= 0
            or not isinstance(pin["contentSha256"], str) or not re.fullmatch(r"[0-9a-f]{64}", pin["contentSha256"])):
        raise ValueError("invalid Zebra source content pin")
    return pin


def _check_checkout(vendor: Path, pin: dict) -> None:
    count, actual = vendor_content(vendor)
    if (count, actual) != (pin["fileCount"], pin["contentSha256"]):
        raise ValueError(f"vendor/zebra content differs from the pinned source inventory ({count} files, sha256 {actual})")
    revision = _checkout_revision(vendor)
    if revision is not None and revision != pin["revision"]:
        raise ValueError(f"vendor/zebra Git revision differs from the pinned revision: {revision}")


def verify_vendor(root: Path, expected_revision: str) -> dict:
    """Verify actual source bytes, with an additional revision check in usable checkouts."""
    pin = _read_pin(root)
    if pin["revision"] != expected_revision:
        raise ValueError("Zebra source pin revision disagreement")
    _check_checkout(root / "vendor/zebra", pin)
    return pin


def provision_vendor(root: Path, repository: str = ZEBRA_UPSTREAM) -> dict:
    """Export the exact pinned checkout into an otherwise Gitless source package."""
    pin = _read_pin(root)
    vendor = root / "vendor/zebra"
    if vendor.parent.is_symlink() or vendor.is_symlink():
        raise ValueError(f"refusing to provision Zebra through a symbolic link: {vendor}")
    if vendor.exists() and (not vendor.is_dir() or any(vendor.iterdir())):
        _check_checkout(vendor, pin)
        return pin
    vendor.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".zebra-", dir=vendor.parent) as temporary:
        stage = Path(temporary) / "checkout"
        git = ["git", "-C", str(stage)]
        stage.mkdir()
        subprocess.run([*git, "init", "--quiet", "--template="], check=True)
        subprocess.run([*git, "fetch", "--quiet", "--no-tags", "--depth=1", "--", repository, pin["revision"]],
                       check=True)
        subprocess.run([*git, "-c", "core.autocrlf=false", "-c", "core.symlinks=true",
                        "checkout", "--quiet", "--detach", "FETCH_HEAD"], check=True)
        _check_checkout(stage, pin)
        shutil.rmtree(stage / ".git")
        # Directory rename publishes the verified checkout at once, replacing
        # only an absent or still-empty destination, never a populated tree.
        stage.rename(vendor)
    return pin
