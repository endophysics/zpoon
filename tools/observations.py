"""Verification observations are disposable, exact-input execution records."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import stat
from collections.abc import Iterable

if __package__:
    from .source_identity import qualification_files, vendor_content
else:
    from source_identity import qualification_files, vendor_content

SCHEMA = 1


def sha256(path: Path) -> str:
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def identity(path: Path, *, executable: bool = False) -> dict:
    path = path.resolve(strict=True)
    mode = path.stat().st_mode
    if not stat.S_ISREG(mode) or (executable and not os.access(path, os.X_OK)):
        raise ValueError(f"expected {'an executable' if executable else 'a regular file'}: {path}")
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": sha256(path)}


def canonical_hash(value: object) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()).hexdigest()


SOURCE_POLICY = "zpoon.qualification-source.v2"
LEGACY_SOURCE_POLICY = "zpoon.qualification-source.v1"


def source_digest(rows) -> str:
    """Domain-separate current receipts, even on a tree with no generated outputs."""
    return canonical_hash({"policy": SOURCE_POLICY, "files": rows})


def source_closure(root: Path) -> str:
    return source_digest(source_inventory(root))


def source_inventory(root: Path, *, vendor: Path | None = None,
                     policy: str = SOURCE_POLICY) -> list[tuple[str, str]]:
    """Detached readers can relocate the Zebra tree, never substitute a digest."""
    if policy not in (SOURCE_POLICY, LEGACY_SOURCE_POLICY):
        raise ValueError(f"unknown qualification source policy: {policy}")
    legacy = policy == LEGACY_SOURCE_POLICY
    inventory = []
    for name in ("Cargo.toml", "Cargo.lock", "toolchains.lock.toml", "rust-toolchain.toml", ".cargo/config.toml"):
        path = root / name
        if not legacy and path.resolve() != root.resolve() / name:
            raise ValueError(f"indirect qualification source: {name}")
        inventory.append((name, sha256(path)))
    _, zebra = vendor_content(root / "vendor/zebra" if vendor is None else vendor)
    inventory.append(("vendor/zebra", zebra))
    for path in qualification_files(root, legacy=legacy):
        name = path.relative_to(root).as_posix()
        if legacy and path.is_symlink():
            inventory.append((name, "link:" + os.readlink(path)))
            if not path.is_file():
                continue
        inventory.append((name, sha256(path)))
    return sorted(inventory)


def check_source(root: Path, expected: str, *, policy: str, vendor: Path | None = None) -> None:
    """Use the independently selected producer policy. Never retry a mismatch as v1."""
    rows = source_inventory(root, vendor=vendor, policy=policy)
    actual = canonical_hash(rows) if policy == LEGACY_SOURCE_POLICY else source_digest(rows)
    if actual != expected:
        raise ValueError(f"{policy}: source closure mismatch (measured {actual})")


def seal_row(lane: str, *, contract: str, source: str, toolchains: dict, inputs: list[dict],
             executables: list[dict], command: list[str], receipt: dict | None,
             executions: int, exit_code: int | None, failure: str | None) -> dict:
    if type(executions) is not int or executions < 0:
        raise ValueError(f"invalid execution count for {lane}")
    status = "blocked" if exit_code is None else (
        "passed" if exit_code == 0 and failure is None and receipt is not None and executions > 0 else "failed")
    return {"scenario": lane, "contractSha256": contract, "sourceSha256": source,
            "toolchains": toolchains, "inputs": inputs, "executables": executables,
            "command": command, "receipt": receipt, "executions": executions,
            "exitCode": exit_code, "status": status, "failure": failure}


def fresh_pass(row: dict, *, contract: str, source: str, toolchains: dict) -> bool:
    """Never infer a fresh observation from a copied status flag."""
    try:
        if (row["status"] != "passed" or row["exitCode"] != 0 or row["failure"] is not None
                or type(row["executions"]) is not int or row["executions"] <= 0
                or row["contractSha256"] != contract or row["sourceSha256"] != source
                or row["toolchains"] != toolchains or not row["command"] or not row["executables"]):
            return False
        return all(identity(Path(item["path"])) == item
                   for item in [*row["inputs"], *row["executables"], row["receipt"], *row.get("evidence", [])])
    except (KeyError, TypeError, ValueError, OSError):
        return False


def write_report(path: Path, selected: Iterable[str], observations: list[dict]) -> dict:
    selected = sorted(set(selected))
    present = {row["scenario"]: row for row in observations}
    if len(present) != len(observations) or set(present) != set(selected) or not selected:
        raise ValueError("verification did not produce one result for every required lane")
    status = ("failed" if any(row["status"] == "failed" for row in observations) else
              "blocked" if any(row["status"] == "blocked" for row in observations) else "passed")
    result = {"schemaVersion": SCHEMA, "status": status, "requiredLanes": selected, "observations": observations}
    with path.open("x", encoding="utf-8") as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write("\n")
    return result
