#!/usr/bin/env python3
"""Package and independently verify a portable greatest-work evidence distribution."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import sys
import tarfile
import tempfile

LIMIT = 200_000_000
CHUNK = 1024 * 1024
HEX = re.compile(r"[0-9a-f]{64}\Z")


def fail(message):
    raise ValueError(message)


def digest_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()


def safe_path(name):
    if not isinstance(name, str) or not name or "\\" in name or "\x00" in name:
        fail("invalid member path")
    p = PurePosixPath(name)
    if p.is_absolute() or any(x in ("", ".", "..") for x in name.split("/")):
        fail("unsafe member path: " + name)
    return p


def check_payload(header, name):
    # Reject all recognized native containers, not just ARM, and nested archives.
    magics = (b"\x7fELF", b"MZ", b"!<arch>\n", b"!<thin>\n", b"PK\x03\x04",
              b"\x1f\x8b", b"\xfd7zXZ\x00", b"BZh", b"7z\xbc\xaf\x27\x1c",
              b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe", b"\xfe\xed\xfa\xcf",
              b"\xcf\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
              b"\xca\xfe\xba\xbf", b"\xbf\xba\xfe\xca")
    if header.startswith(magics) or (len(header) >= 262 and header[257:262] == b"ustar"):
        fail("native binary or nested archive outside binaries/: " + name)


def inventory(root):
    contained, excluded = [], []
    for directory, dirs, files in os.walk(root, followlinks=False):
        dirs.sort(); files.sort()
        for name in dirs + files:
            path = Path(directory) / name
            rel = path.relative_to(root).as_posix()
            safe_path(rel)
            st = path.lstat()
            if stat.S_ISLNK(st.st_mode) or not (stat.S_ISDIR(st.st_mode) or stat.S_ISREG(st.st_mode)):
                fail("campaign contains non-regular entry: " + rel)
            if name.startswith("._"):
                fail("remove AppleDouble metadata from campaign: " + rel)
            if stat.S_ISDIR(st.st_mode):
                continue
            if stat.S_IMODE(st.st_mode) & 0o7000:
                fail("special permission bits are not portable: " + rel)
            item = {"path": rel, "size": st.st_size, "mode": stat.S_IMODE(st.st_mode),
                    "sha256": digest_file(path)}
            if rel.split("/")[0] == "binaries":
                excluded.append(item)
            else:
                with path.open("rb") as f:
                    check_payload(f.read(512), rel)
                contained.append(item)
    return contained, excluded


def json_bytes(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode()


def external_inputs(root):
    """Retrieval information only: no detached check assumes these bytes exist."""
    path = root / "external-inputs.json"
    if not path.exists():
        return []
    entries = json.loads(path.read_bytes(), object_pairs_hook=unique_object)
    if not isinstance(entries, list):
        fail("bad external input list")
    for item in entries:
        if not isinstance(item, dict) or set(item) != {"source", "revision", "inventory", "sha256"}:
            fail("bad external input")
        source = safe_path(item["inventory"])
        if (not item["source"] or not item["revision"] or
                digest_file(root / source) != item["sha256"]):
            fail("missing or changed external inventory")
    return entries


def pack(campaign, dest):
    root = Path(campaign).resolve(strict=True)
    if not root.is_dir():
        fail("campaign must be a directory")
    dest = Path(dest).absolute()
    if dest.exists() or dest.is_symlink():
        fail("destination must not exist")
    if root == dest or root in dest.resolve().parents:
        fail("destination must be outside campaign")
    contained, excluded = inventory(root)
    dest.mkdir()
    try:
        groups = [contained]
        parts = []
        while groups:
            items = groups.pop(0)
            name = f"part-{len(parts) + 1:04d}.tar.xz"
            archive = dest / name
            with tarfile.open(archive, "w:xz", format=tarfile.PAX_FORMAT) as tar:
                for item in items:
                    path = root / item["path"]
                    info = tar.gettarinfo(str(path), arcname=item["path"])
                    if not info.isfile() or info.size != item["size"] or stat.S_IMODE(info.mode) != item["mode"]:
                        fail("campaign changed during packaging: " + item["path"])
                    info.mode = item["mode"]
                    info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mtime = 0
                    with path.open("rb") as f:
                        tar.addfile(info, f)
            length = archive.stat().st_size
            if length > LIMIT:
                archive.unlink()
                if len(items) < 2:
                    fail("archive exceeds 200,000,000 bytes; curate or subdivide the large input file")
                middle = len(items) // 2
                groups[0:0] = [items[:middle], items[middle:]]
                continue
            parts.append({"name": name, "size": length, "sha256": digest_file(archive),
                          "members": [x["path"] for x in items], "requires": []})
        index = {"format": "greatest-work-portable-v1", "parts": parts,
                 "contained": contained, "intentionally_excluded": excluded,
                 "externally_retrievable": external_inputs(root),
                 "unavailable": [
                     "Compiler caches and any dependency artifacts not contained in this distribution are unavailable; rebuild/recheck requires the supplied source, pins and rebuild instructions plus their prerequisites.",
                     "Excluded original binaries are unavailable for re-execution here; their original run identities and observations are not replaced by this distribution."],
                 "scope": "Contained files and recorded original observations only; no fresh execution or full build/execution closure is asserted."}
        index_path = dest / "index.json"
        index_path.write_bytes(json_bytes(index))
        index_hash = digest_file(index_path)
        # Reconsume the sealed distribution in a fresh directory, not the campaign.
        with tempfile.TemporaryDirectory(prefix="work-delivery-check-") as temp:
            verify(index_path, index_hash, Path(temp) / "extracted")
        (dest / "verification.log").write_text(
            "PASS: authenticated index, archive sizes/hashes, member paths, bytes, modes and portable format; fresh extraction.\n"
            "Transport only. Reconsume observations separately; no binary execution or module rebuild.\n")
        print(f"index: {index_path}\nsha256: {index_hash}\nparts: {len(parts)}")
    except BaseException:
        shutil.rmtree(dest)
        raise


def validate_item(item):
    if not isinstance(item, dict) or set(item) != {"path", "size", "mode", "sha256"}:
        fail("invalid inventory entry")
    safe_path(item["path"])
    if type(item["size"]) is not int or item["size"] < 0 or type(item["mode"]) is not int or not 0 <= item["mode"] <= 0o777 or not isinstance(item["sha256"], str) or not HEX.fullmatch(item["sha256"]):
        fail("invalid inventory metadata")


def verify(index_path, expected, dest):
    if not index_path or not Path(index_path).is_file():
        fail("incomplete delivery: missing external index.json")
    if not expected:
        fail("incomplete delivery: missing independently supplied index SHA256")
    if not isinstance(expected, str) or not HEX.fullmatch(expected):
        fail("expected SHA256 must be 64 lowercase hexadecimal characters")
    index_path = Path(index_path)
    raw = index_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != expected:
        fail("index SHA256 mismatch")
    index = json.loads(raw, object_pairs_hook=unique_object)
    if not isinstance(index, dict) or set(index) != {"format", "parts", "contained", "intentionally_excluded", "externally_retrievable", "unavailable", "scope"} or index["format"] != "greatest-work-portable-v1":
        fail("invalid index format")
    for key in ("parts", "contained", "intentionally_excluded", "externally_retrievable", "unavailable"):
        if not isinstance(index[key], list):
            fail("invalid index list: " + key)
    if not isinstance(index["scope"], str) or not all(isinstance(s, str) for s in index["unavailable"]):
        fail("unsupported index metadata")
    entries = {}
    for key in ("contained", "intentionally_excluded"):
        for item in index[key]:
            validate_item(item)
            name = item["path"]
            if name in entries or (name.split("/")[0] == "binaries") != (key == "intentionally_excluded"):
                fail("duplicate or misplaced inventory entry: " + name)
            entries[name] = (key, item)
    contained = {k: v for k, (kind, v) in entries.items() if kind == "contained"}
    assigned, part_names = set(), set()
    for part in index["parts"]:
        if not isinstance(part, dict) or set(part) != {"name", "size", "sha256", "members", "requires"}:
            fail("invalid part")
        name = part["name"]
        if not isinstance(name, str) or not re.fullmatch(r"part-[0-9]{4,}\.tar\.xz", name) or name in part_names:
            fail("invalid part name")
        part_names.add(name)
        if type(part["size"]) is not int or not 0 < part["size"] <= LIMIT or not isinstance(part["sha256"], str) or not HEX.fullmatch(part["sha256"]) or not isinstance(part["members"], list) or part["requires"] != []:
            fail("invalid part metadata")
        for member in part["members"]:
            if not isinstance(member, str) or member not in contained or member in assigned:
                fail("invalid or duplicate part member")
            assigned.add(member)
    if not part_names or assigned != set(contained):
        fail("incomplete part inventory")
    dest = Path(dest)
    if dest.exists() or dest.is_symlink():
        fail("destination must not exist")
    dest.mkdir()
    try:
        for part in index["parts"]:
            archive = index_path.parent / part["name"]
            if not archive.is_file() or archive.is_symlink() or archive.stat().st_size != part["size"] or digest_file(archive) != part["sha256"]:
                fail("archive size or SHA256 mismatch: " + part["name"])
            seen = set()
            with tarfile.open(archive, "r:xz") as tar:
                for member in tar:
                    name = member.name
                    safe_path(name)
                    if name not in part["members"] or name in seen or not member.isfile():
                        fail("unexpected, duplicate or non-regular archive member: " + name)
                    seen.add(name)
                    item = contained[name]
                    if member.size != item["size"] or member.mode != item["mode"]:
                        fail("member size or mode mismatch: " + name)
                    source = tar.extractfile(member)
                    if source is None:
                        fail("unreadable member: " + name)
                    target = dest.joinpath(*PurePosixPath(name).parts)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    h = hashlib.sha256(); total = 0; header = b""
                    with target.open("xb") as out:
                        while True:
                            block = source.read(CHUNK)
                            if not block:
                                break
                            if len(header) < 512:
                                header += block[:512-len(header)]
                            h.update(block); total += len(block); out.write(block)
                    check_payload(header, name)
                    if total != item["size"] or h.hexdigest() != item["sha256"]:
                        fail("member content mismatch: " + name)
                    os.chmod(target, item["mode"])
            if seen != set(part["members"]):
                fail("missing archive member")
        if external_inputs(dest) != index["externally_retrievable"]:
            fail("external dependency metadata differs")
    except BaseException:
        shutil.rmtree(dest)
        raise
    print("PASS: authenticated transport and fresh extraction only. Excluded binaries and external inputs not checked.")


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            fail("duplicate JSON key: " + key)
        result[key] = value
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("pack"); p.add_argument("--campaign", required=True); p.add_argument("--dest", required=True)
    p = sub.add_parser("verify")
    p.add_argument("--index", help="required external distribution descriptor")
    p.add_argument("--sha256", help="required independently supplied index digest")
    p.add_argument("--dest", required=True)
    args = parser.parse_args()
    try:
        if args.command == "pack":
            pack(args.campaign, args.dest)
        else:
            verify(args.index, args.sha256, args.dest)
    except (OSError, ValueError, tarfile.TarError, EOFError) as exc:
        print("error: " + str(exc), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
