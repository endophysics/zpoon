#!/usr/bin/env python3
"""Generate and validate the source-only projection of modeled upgrade identities."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any


PROJECTION_PATH = Path("requirements/upgrade-identities.json")
SOURCE_PATHS = (Path("lean/Zcash/Network/Public.lean"),)
EXPORTER_PATH = Path("lean/Zcash/Meta/UpgradeIdentityExport.lean")
PROJECTION_SCHEMA = "zpoon.upgrade-identities.v1"
LEAN_EXPORT_SCHEMA = "zpoon.upgrade-identities.lean-export.v1"
REGENERATE_COMMAND = "python3 tools/zpoon.py config generate --refresh-upgrades"
IDENTIFIER = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")
LABEL = re.compile(r"^[A-Za-z][A-Za-z0-9.]*$")
SYNTHETIC_IDENTITIES = {
    "genesis": {"label": "Genesis", "phase": "genesis"},
    "beforeOverwinter": {"label": "Sprout", "phase": "sprout"},
}
SYNTHETIC_PHASES = frozenset(row["phase"] for row in SYNTHETIC_IDENTITIES.values())
PHASES = {"network-upgrade", *SYNTHETIC_PHASES}
ROW_FIELDS = {"constructor", "label", "code", "phase"}


class UpgradeIdentityError(ValueError):
    """The checked-in identity projection is malformed or no longer current."""


class UpgradeIdentityExecutionError(OSError):
    """The compiler/exporter could not provide an identity observation."""

    def __init__(self, stage: str, reason: str, detail: str):
        self.stage = stage
        self.reason = reason
        super().__init__(f"upgrade identity {stage} {reason}: {detail}")


class UpgradeIdentityOutputError(UpgradeIdentityError):
    """The exporter returned no usable JSON observation."""


def _canonical_json(value: Any) -> str:
    return json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def _load_json(path: Path) -> Any:
    def reject_duplicates(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, value in pairs:
            if key in result:
                raise UpgradeIdentityError(f"duplicate JSON key {key!r} in {path}")
            result[key] = value
        return result

    try:
        return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=reject_duplicates)
    except json.JSONDecodeError as error:
        raise UpgradeIdentityError(f"invalid JSON in {path}: {error}") from error


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise UpgradeIdentityError(message)


def _sha256(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def _root(root: Path) -> Path:
    result = Path(root).resolve()
    _require(result.is_dir(), f"repository root is not a directory: {result}")
    return result


def _source_bindings(root: Path) -> list[dict[str, str]]:
    bindings: list[dict[str, str]] = []
    for relative in SOURCE_PATHS:
        path = root / relative
        if not path.is_file():
            raise OSError(f"modeled upgrade identity source is missing: {relative}")
        bindings.append({"path": relative.as_posix(), "sha256": _sha256(path)})
    return bindings


def _validate_rows(value: Any, context: str) -> list[dict[str, Any]]:
    _require(isinstance(value, list) and value,
             f"{context}.rows must be a non-empty array")
    if not isinstance(value, list):
        return []
    rows: list[dict[str, Any]] = []
    constructors: set[str] = set()
    labels: set[str] = set()
    codes: set[int] = set()
    previous_code = -1
    for index, row in enumerate(value):
        location = f"{context}.rows[{index}]"
        _require(isinstance(row, dict), f"{location} must be an object")
        if not isinstance(row, dict):
            continue
        _require(set(row) == ROW_FIELDS,
                 f"{location} fields must be {sorted(ROW_FIELDS)}")
        constructor = row.get("constructor")
        label = row.get("label")
        code = row.get("code")
        phase = row.get("phase")
        _require(isinstance(constructor, str) and bool(IDENTIFIER.fullmatch(constructor)),
                 f"{location}.constructor must be an unqualified Lean constructor")
        _require(isinstance(label, str) and bool(LABEL.fullmatch(label)),
                 f"{location}.label must be a stable catalog label")
        _require(type(code) is int and 0 <= code <= 0xFFFFFFFF,
                 f"{location}.code must be an unsigned 32-bit integer")
        _require(isinstance(phase, str) and phase in PHASES,
                 f"{location}.phase must be one of {sorted(PHASES)}")
        if not (isinstance(constructor, str) and isinstance(label, str)
                and type(code) is int and isinstance(phase, str)):
            continue
        expected = SYNTHETIC_IDENTITIES.get(constructor)
        if expected is not None:
            _require(label == expected["label"] and phase == expected["phase"],
                     f"{location} must map {constructor} to "
                     f"{expected['label']}/{expected['phase']}")
        else:
            _require(phase not in SYNTHETIC_PHASES,
                     f"{location} may not use a synthetic selection phase")
        _require(constructor not in constructors,
                 f"{context} duplicates constructor mapping: {constructor}")
        _require(label not in labels,
                 f"{context} duplicates catalog label mapping: {label}")
        _require(code not in codes, f"{context} duplicates catalog code mapping: {code}")
        _require(code > previous_code,
                 f"{context}.rows must be in strictly increasing modeled code order")
        constructors.add(constructor)
        labels.add(label)
        codes.add(code)
        previous_code = code
        rows.append({"constructor": constructor, "label": label, "code": code, "phase": phase})
    missing_synthetics = sorted(set(SYNTHETIC_IDENTITIES) - constructors)
    _require(not missing_synthetics,
             f"{context} is missing required synthetic identities: {missing_synthetics}")
    _require(len(rows) == len(value), f"{context} has malformed identity rows")
    return rows


def _validate_projection(root: Path, document: Any) -> list[dict[str, Any]]:
    _require(isinstance(document, dict), "upgrade identity projection must be an object")
    if not isinstance(document, dict):
        return []
    _require(set(document) == {"schema", "source", "rows"},
             "upgrade identity projection fields must be schema, source, and rows")
    _require(document.get("schema") == PROJECTION_SCHEMA,
             f"upgrade identity projection schema must be {PROJECTION_SCHEMA!r}")
    source = document.get("source")
    _require(isinstance(source, dict) and set(source) == {"files"},
             "upgrade identity projection source must contain only files")
    files = source.get("files") if isinstance(source, dict) else None
    expected = _source_bindings(root)
    _require(files == expected,
             "upgrade identity projection is stale: modeled source provenance changed; "
             f"regenerate with `{REGENERATE_COMMAND}`")
    return _validate_rows(document.get("rows"), "upgrade identity projection")


def load(root: Path) -> list[dict]:
    """Load the committed source-bound projection in modeled code order.

    This deliberately avoids Lean so catalog queries remain usable from a
    source-only extraction.  It rejects changed modeled source bytes rather
    than silently serving a stale projection.
    """
    root = _root(root)
    path = root / PROJECTION_PATH
    if not path.is_file():
        raise OSError(f"committed upgrade identity projection is missing: {PROJECTION_PATH}")
    rows = _validate_projection(root, _load_json(path))
    return [dict(row) for row in rows]


def _export_rows(root: Path, lake: str) -> list[dict[str, Any]]:
    _require(isinstance(lake, str) and lake, "lake executable must be a non-empty string")
    exporter = root / EXPORTER_PATH
    if not exporter.is_file():
        raise OSError(f"Lean upgrade identity exporter is missing: {EXPORTER_PATH}")
    def run(stage: str, command: list[str]) -> subprocess.CompletedProcess[str]:
        try:
            result = subprocess.run(
                command, cwd=root / "lean", check=False, capture_output=True,
                text=True, timeout=120,
            )
        except subprocess.TimeoutExpired as error:
            raise UpgradeIdentityExecutionError(stage, "timeout", str(error)) from error
        except OSError as error:
            raise UpgradeIdentityExecutionError(stage, "unavailable", str(error)) from error
        if result.returncode != 0:
            detail = result.stderr.strip() or result.stdout.strip() or f"exit status {result.returncode}"
            reason = "signal" if result.returncode < 0 else "nonzero"
            raise UpgradeIdentityExecutionError(stage, reason, detail)
        return result

    run("build", [lake, "build", "Zcash.Network.Public"])
    completed = run("export", [
        lake, "env", "lean", "--run", EXPORTER_PATH.relative_to("lean").as_posix()
    ])
    try:
        exported = json.loads(completed.stdout)
    except json.JSONDecodeError as error:
        raise UpgradeIdentityOutputError(f"Lean upgrade identity exporter emitted invalid JSON: {error}") from error
    _require(isinstance(exported, dict), "Lean upgrade identity exporter must emit an object")
    if not isinstance(exported, dict):
        return []
    _require(set(exported) == {"schema", "declaration", "rows"},
             "Lean upgrade identity exporter has unexpected fields")
    _require(exported.get("schema") == LEAN_EXPORT_SCHEMA,
             f"Lean upgrade identity exporter schema must be {LEAN_EXPORT_SCHEMA!r}")
    _require(exported.get("declaration") == "Zcash.Network.Upgrade",
             "Lean upgrade identity exporter named an unexpected declaration")
    return _validate_rows(exported.get("rows"), "Lean upgrade identity exporter")


def _projection(rows: list[dict[str, Any]], root: Path) -> dict[str, Any]:
    return {
        "schema": PROJECTION_SCHEMA,
        "source": {"files": _source_bindings(root)},
        "rows": rows,
    }


def generate(root: Path, *, lake: str) -> list[dict]:
    """Deliberately regenerate the committed projection from the Lean model."""
    root = _root(root)
    rows = _export_rows(root, lake)
    projection = root / PROJECTION_PATH
    if not projection.parent.is_dir():
        raise OSError(f"projection directory is missing: {projection.parent}")
    projection.write_text(_canonical_json(_projection(rows, root)), encoding="utf-8")
    return [dict(row) for row in rows]


def verify_lean(root: Path, *, lake: str) -> list[dict]:
    """Compare the committed projection with evaluated identities from Lean."""
    root = _root(root)
    committed = load(root)
    modeled = _export_rows(root, lake)
    if committed != modeled:
        raise UpgradeIdentityError(
            "upgrade identity projection does not match actual modeled Lean identities; "
            f"regenerate with `{REGENERATE_COMMAND}`\n"
            f"committed: {json.dumps(committed, sort_keys=True)}\n"
            f"modeled: {json.dumps(modeled, sort_keys=True)}"
        )
    return committed


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--lake", default="lake")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("check", help="check the committed source-only projection")
    commands.add_parser("generate", help="regenerate the projection from Lean")
    commands.add_parser("verify-lean", help="compare the projection with actual Lean values")
    args = parser.parse_args(argv)
    try:
        if args.command == "check":
            rows = load(args.root)
        elif args.command == "generate":
            rows = generate(args.root, lake=args.lake)
        else:
            rows = verify_lean(args.root, lake=args.lake)
    except (UpgradeIdentityError, OSError) as error:
        print(error, file=sys.stderr)
        return 2
    print(json.dumps(rows, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
