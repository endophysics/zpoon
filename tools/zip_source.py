#!/usr/bin/env python3
"""Stage or check an offline, immutable zcash/zips source package."""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tempfile

REPOSITORY = "https://github.com/zcash/zips"
SCOPE = "Full source union, not a compiled-edition semantic model."
METADATA = ("source.lock.json", "source-manifest.json")
COMMIT = re.compile(r"[0-9a-f]{40}")
DIGEST = re.compile(r"[0-9a-f]{64}")
NUMBERED = re.compile(r"zips/zip-\d{4}\.(?:rst|md)")
DRAFT = re.compile(r"zips/draft-.+\.(?:rst|md)")


def _safe(value: object) -> bool:
    if not isinstance(value, str) or not value or "\\" in value or "\x00" in value:
        return False
    p = PurePosixPath(value)
    return not p.is_absolute() and all(part not in ("", ".", "..") for part in value.split("/")) and str(p) == value


def _digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check(package: Path) -> dict[str, dict]:
    """Validate the entire package read-only and return manifest rows by path."""
    package = Path(package)
    lock_path, manifest_path = (package / name for name in METADATA)
    if lock_path.is_symlink() or manifest_path.is_symlink():
        raise ValueError("source metadata must not be a symbolic link")
    lock = json.loads(lock_path.read_bytes())
    manifest = json.loads(manifest_path.read_bytes())
    if not isinstance(lock, dict) or not isinstance(manifest, dict):
        raise ValueError("source lock and manifest must be objects")
    if not isinstance(lock.get("repository"), str) or not lock["repository"] or lock.get("repository") != manifest.get("repository"):
        raise ValueError("source repository mismatch")
    if not isinstance(lock.get("commit"), str) or not COMMIT.fullmatch(lock["commit"]) or lock["commit"] != manifest.get("commit"):
        raise ValueError("source commit mismatch or not a full immutable commit")
    files = manifest.get("files")
    if not isinstance(files, list):
        raise ValueError("source manifest must contain files")
    rows = {}
    for row in files:
        if not isinstance(row, dict) or not _safe(row.get("path")):
            raise ValueError("unsafe or malformed source manifest path")
        name = row["path"]
        if name in rows:
            raise ValueError(f"duplicate source manifest path: {name}")
        if type(row.get("bytes")) is not int or row["bytes"] < 0 or not isinstance(row.get("sha256"), str) or not DIGEST.fullmatch(row["sha256"]):
            raise ValueError(f"invalid source manifest size or digest: {name}")
        if row.get("mode") not in ("100644", "100755"):
            raise ValueError(f"invalid source manifest mode: {name}")
        rows[name] = row
    source = package / "zcash-zips-source"
    if source.is_symlink() or not source.is_dir():
        raise ValueError("source tree missing or not a directory")
    actual = set()
    for base, dirs, names in os.walk(source, followlinks=False):
        for name in dirs + names:
            path = Path(base) / name
            mode = path.lstat().st_mode
            if not (stat.S_ISDIR(mode) or stat.S_ISREG(mode)):
                raise ValueError(f"source entry is not a regular file or directory: {path}")
            if stat.S_ISREG(mode):
                actual.add(path.relative_to(source).as_posix())
    if actual != set(rows):
        raise ValueError(f"source inventory mismatch: missing={sorted(set(rows) - actual)}, unexpected={sorted(actual - set(rows))}")
    for name, row in rows.items():
        data = (source / name).read_bytes()
        if len(data) != row["bytes"] or _digest(data) != row["sha256"]:
            raise ValueError(f"pinned source size or digest changed: {name}")
        if row["mode"] != ("100755" if (source / name).stat().st_mode & 0o111 else "100644"):
            raise ValueError(f"pinned source mode changed: {name}")
    protocol = rows.get("protocol/protocol.tex")
    if not protocol or lock.get("protocol_sha256") != protocol["sha256"]:
        raise ValueError("protocol digest mismatch")
    for label, pattern in (("numbered_zips", NUMBERED), ("unnumbered_drafts", DRAFT)):
        if type(lock.get(label)) is not int or lock[label] != sum(bool(pattern.fullmatch(n)) for n in rows):
            raise ValueError(f"{label} count mismatch")
    return rows


def _git(checkout: Path, *args: str) -> bytes:
    return subprocess.run(["git", "--no-replace-objects", "-C", str(checkout), *args], check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def stage(checkout: Path, commit: str, output: Path, acquired_on: str, protocol_version: str, rationale: str, repository: str = REPOSITORY) -> None:
    """Create a new package only after its complete Git tree has been verified."""
    if not COMMIT.fullmatch(commit):
        raise ValueError("commit must be a full lowercase SHA-1")
    if datetime.date.fromisoformat(acquired_on).isoformat() != acquired_on or not protocol_version.strip() or not rationale.strip() or not repository.strip():
        raise ValueError("explicit acquisition date, version, rationale and repository are required")
    output = Path(output)
    if output.exists() or output.is_symlink():
        raise ValueError("output already exists")
    if _git(checkout, "rev-parse", "--verify", commit + "^{commit}").decode().strip() != commit:
        raise ValueError("selected object is not the requested commit")
    timestamp = _git(checkout, "show", "-s", "--format=%cI", commit).decode().strip()
    commit_data = _git(checkout, "cat-file", "commit", commit)
    if hashlib.sha1(b"commit " + str(len(commit_data)).encode() + b"\0" + commit_data).hexdigest() != commit:
        raise ValueError("Git commit identity mismatch")
    timestamp = datetime.datetime.fromisoformat(timestamp).astimezone(datetime.timezone.utc).isoformat().replace("+00:00", "Z")
    root_tree = _git(checkout, "rev-parse", commit + "^{tree}").decode().strip()
    tree_data = _git(checkout, "cat-file", "tree", root_tree)
    if hashlib.sha1(b"tree " + str(len(tree_data)).encode() + b"\0" + tree_data).hexdigest() != root_tree:
        raise ValueError("Git root tree identity mismatch")
    entries = _git(checkout, "ls-tree", "-rzt", "--full-tree", commit).split(b"\0")
    with tempfile.TemporaryDirectory(prefix=".zip-source-", dir=output.parent) as tmp:
        package = Path(tmp) / "package"
        source = package / "zcash-zips-source"
        source.mkdir(parents=True)
        rows = []
        for entry in entries:
            if not entry:
                continue
            metadata, raw_path = entry.split(b"\t", 1)
            mode, kind, oid = metadata.decode("ascii").split()
            name = raw_path.decode("utf-8")
            if mode == "040000" and kind == "tree" and _safe(name):
                data = _git(checkout, "cat-file", "tree", oid)
                if hashlib.sha1(b"tree " + str(len(data)).encode() + b"\0" + data).hexdigest() != oid:
                    raise ValueError(f"Git tree identity mismatch: {name}")
                continue
            if mode not in ("100644", "100755") or kind != "blob" or not _safe(name):
                raise ValueError(f"unsupported tracked entry: {name}")
            data = _git(checkout, "cat-file", "blob", oid)
            if hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != oid:
                raise ValueError(f"Git blob identity mismatch: {name}")
            path = source / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            path.chmod(0o755 if mode == "100755" else 0o644)
            rows.append({"path": name, "bytes": len(data), "sha256": _digest(data), "mode": mode})
        rows.sort(key=lambda row: row["path"])
        by_name = {row["path"]: row for row in rows}
        if "protocol/protocol.tex" not in by_name:
            raise ValueError("Git tree lacks protocol/protocol.tex")
        lock = {"repository": repository, "commit": commit, "commit_date": timestamp,
                "protocol_version": protocol_version, "protocol_sha256": by_name["protocol/protocol.tex"]["sha256"],
                "numbered_zips": sum(bool(NUMBERED.fullmatch(n)) for n in by_name),
                "unnumbered_drafts": sum(bool(DRAFT.fullmatch(n)) for n in by_name),
                "source_scope": SCOPE, "generated_on": acquired_on, "selection_rationale": rationale}
        manifest = {"repository": repository, "commit": commit, "files": rows}
        for name, value in zip(METADATA, (lock, manifest)):
            (package / name).write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
        check(package)
        os.rename(package, output)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    check_parser = sub.add_parser("check")
    check_parser.add_argument("package", type=Path)
    stage_parser = sub.add_parser("stage")
    stage_parser.add_argument("--checkout", required=True, type=Path)
    stage_parser.add_argument("--commit", required=True)
    stage_parser.add_argument("--output", required=True, type=Path)
    stage_parser.add_argument("--acquired-on", required=True)
    stage_parser.add_argument("--protocol-version", required=True)
    stage_parser.add_argument("--rationale", required=True)
    stage_parser.add_argument("--repository", default=REPOSITORY)
    args = parser.parse_args()
    if args.command == "check":
        check(args.package)
    else:
        stage(args.checkout, args.commit, args.output, args.acquired_on, args.protocol_version, args.rationale, args.repository)


if __name__ == "__main__":
    main()
