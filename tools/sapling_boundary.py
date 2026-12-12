"""Portable evidence for the concrete Sapling boundary executable."""
from __future__ import annotations

import json
from pathlib import Path

from historical_v5_bytes import _strict_equal
from mixed_block_context import _load, _strict_load
import observations
import qualification

TARGET = "sapling_boundary"
_EXPECTED = {
    "negative-net": ("balance", "-6"),
    "negative-randomness": ("balance", "-12"),
    "cofactor-kernel": ("cofactor", "true"),
    "subgroup": ("admission", "accepted"),
    "mixed-torsion": ("admission", "accepted"),
    "identity": ("admission", "smallOrder"),
    "order-two": ("admission", "smallOrder"),
    "nonidentity-control": ("admission", "true"),
    "binding-positive": ("binding", "true"),
    "binding-negative": ("binding", "true"),
    "field-u": ("representation", "field"),
    "field-v": ("representation", "field"),
    "negative-zero": ("representation", "point"),
    "wrong-sign": ("representation", "point"),
    "off-curve": ("representation", "point"),
    "full-group-scalar": ("scalar", "true"),
    "staged-positive": ("staged", "true"),
    "budget": ("staged", "batch.inputLimit"),
    "missing": ("staged", "batch.wrongCardinality"),
    "width": ("staged", "batch.digestWidth"),
    "association": ("staged", "batch.requestMismatch"),
    "extra": ("staged", "batch.wrongCardinality"),
    "provider-unavailable": ("staged", "provider.unavailable"),
    "plan-fixed-inputs": ("plan", "true"),
    "plan-pure-staged": ("plan", "true"),
    "plan-discrepancy": ("plan", "discrepancy"),
    "plan-budget": ("plan", "batch.inputLimit"),
    "plan-missing": ("plan", "batch.wrongCardinality"),
    "plan-width": ("plan", "batch.digestWidth"),
    "plan-association": ("plan", "batch.requestMismatch"),
    "plan-extra": ("plan", "batch.wrongCardinality"),
    "plan-unavailable": ("plan", "provider.unavailable"),
}
CASE_IDS = set(_EXPECTED)
_EXPECTED = {key: ("sapling-boundary-" + family, expected)
             for key, (family, expected) in _EXPECTED.items()}
FAMILIES = {family for family, _ in _EXPECTED.values()}
_ROLES = ("sapling-boundary.stdout.log", "sapling-boundary.stderr.log", "sapling-boundary.process.json")


def _rows(text):
    rows = [_strict_load(line, "Sapling boundary output") for line in text.splitlines()]
    seen = {}
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"id", "input", "family", "expected", "actual"}:
            raise ValueError("invalid Sapling boundary row")
        name = row["id"]
        if name in seen or name not in _EXPECTED:
            raise ValueError("unexpected or duplicate Sapling boundary row")
        family, expected = _EXPECTED[name]
        input_id = ("v5-one-spend-one-output" if family == "sapling-boundary-plan"
                    else "two-layer-digest" if family == "sapling-boundary-staged" else name)
        if row["input"] != input_id or (row["family"], row["expected"], row["actual"]) != (family, expected, expected):
            raise ValueError(f"incorrect Sapling boundary result: {name}")
        seen[name] = row
    if set(seen) != CASE_IDS:
        raise ValueError("incomplete Sapling boundary matrix")
    return [{"id": name, "families": [family], "executions": 1}
            for name, (family, _) in _EXPECTED.items()]


def _counts():
    return {family: sum(f == family for f, _ in _EXPECTED.values()) for family in sorted(FAMILIES)}


def run(root, output, executable):
    root, output, executable = Path(root), Path(output), Path(executable)
    before = observations.identity(executable, executable=True)
    processes = []
    qualification.run_process(root, output, "sapling-boundary", [str(executable.resolve())], processes)
    if observations.identity(executable, executable=True) != before:
        raise ValueError("Sapling boundary executable changed during execution")
    process = {"executable": before, **processes[0]}
    (output / _ROLES[2]).write_text(json.dumps(process, sort_keys=True) + "\n", encoding="utf-8")
    counts, cases = verify(output, before, output)
    return counts, cases, [observations.identity(output / role) for role in _ROLES]


def verify(output, executable, original):
    process = _load(output / _ROLES[2], "Sapling boundary process")
    expected = {"executable": executable, "label": "sapling-boundary", "command": [executable["path"]], "exitCode": 0}
    for side in ("stdout", "stderr"):
        name = f"sapling-boundary.{side}.log"
        expected[side] = {**observations.identity(output / name), "path": str(original / name)}
    _strict_equal(process, expected, "Sapling boundary execution")
    return _counts(), _rows((output / _ROLES[0]).read_text(encoding="utf-8"))
