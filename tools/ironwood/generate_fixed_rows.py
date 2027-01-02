#!/usr/bin/env python3
"""Render extracted Action fixed-row and optional V1 allocation witnesses as Lean data."""

import argparse
from pathlib import Path


KEYGEN = Path(__file__).resolve().parents[2] / "lean/vendor/Ironwood/Snark/Keygen"
PALLAS_BASE_CARD = 28948022309329048855892746252171976963363056481941560715954676764349967630337


def packed_row(row: list[int]) -> list[str]:
    lines: list[str] = []
    line = "  "
    for i, scalar in enumerate(row):
        token = str(scalar) + ("," if i < len(row) - 1 else "")
        if len(line) > 2 and len(line) + len(token) > 102:
            lines.append(line)
            line = "  "
        line += token + " "
    return [*lines, line.rstrip()]


def render_fixed(path: Path) -> str:
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()[:29]]
    if len(rows) != 29 or any(len(row) != 2048 for row in rows):
        raise ValueError("expected 29 fixed columns of 2048 scalars at the start of the dump")
    if any(not 0 <= scalar < PALLAS_BASE_CARD for row in rows for scalar in row):
        raise ValueError("fixed scalar representatives must be canonical")
    lines = [
        "-- Fixed scalar representatives in column order from the Action keygen witness.",
        "import Mathlib.Data.Nat.Basic", "", "namespace Zcash.Snark.Keygen", "",
        "namespace FixedRowsData", "",
    ]
    for i, row in enumerate(rows):
        lines.extend([f"def row{i} : List ℕ := #[", *packed_row(row), "].toList", ""])
    lines.extend([
        "end FixedRowsData", "", "open FixedRowsData in",
        "/-- The witness ordered by fixed column, then evaluation-domain row. -/",
        "def fixedScalarRows : List (List ℕ) :=",
        "  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11,",
        "   row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22,",
        "   row23, row24, row25, row26, row27, row28]", "", "end Zcash.Snark.Keygen", "",
    ])
    return "\n".join(lines)


def render_constants(path: Path) -> str:
    entries = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    if len(entries) != 182 or any(len(entry) != 3 for entry in entries):
        raise ValueError("expected 182 deferred-constant tuples: value, column, row")
    if any(not 0 <= v < PALLAS_BASE_CARD or c != 3 or not 0 <= r < 2048
           for v, c, r in entries):
        raise ValueError("expected canonical field scalars in fixed column 3")
    lines = [
        "-- V1 constant allocations in synthesis order.",
        "import Mathlib.Data.Nat.Basic", "", "namespace Zcash.Snark.Keygen", "",
        "/-- Value, fixed column, and row for each deferred constant in synthesis order. -/",
        "def actionReducedConstantCopyEntries : List (ℕ × ℕ × ℕ) := #[",
    ]
    for i, (v, c, r) in enumerate(entries):
        lines.append(f"  ({v}, {c}, {r})" + ("," if i < len(entries) - 1 else ""))
    return "\n".join([*lines, "].toList", "", "end Zcash.Snark.Keygen", ""])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path, help="Action witness dump, fixed columns first")
    parser.add_argument("--constants", type=Path, help="ordered V1 allocation tuple dump")
    parser.add_argument("--out-dir", type=Path, default=KEYGEN)
    args = parser.parse_args()
    (args.out_dir / "CertificateFixedRowsData.lean").write_text(render_fixed(args.rows))
    if args.constants is not None:
        (args.out_dir / "CertificateConstantRowsData.lean").write_text(render_constants(args.constants))


if __name__ == "__main__":
    main()
