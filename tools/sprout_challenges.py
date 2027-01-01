#!/usr/bin/env python3
"""Run the Lean challenge-only comparison against the retained pinned Sprout report."""

import argparse
import os
import subprocess
from pathlib import Path


PARAMETER_BYTES = 725_523_612
SUFFIX_OFFSET = 725_470_776


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parameters", type=Path, help="selected sprout-groth16.params")
    parser.add_argument("reference", type=Path, help="retained sprout-native.json")
    args = parser.parse_args()

    with args.parameters.open("rb") as params:
        if os.fstat(params.fileno()).st_size != PARAMETER_BYTES:
            parser.error(f"{args.parameters}: expected {PARAMETER_BYTES} bytes")
        params.seek(SUFFIX_OFFSET)
        suffix = params.read(PARAMETER_BYTES - SUFFIX_OFFSET + 1)
    if len(suffix) != PARAMETER_BYTES - SUFFIX_OFFSET:
        parser.error(f"{args.parameters}: incorrect phase-2 suffix length")

    lean_root = Path(__file__).resolve().parents[1] / "lean"
    return subprocess.run(
        ["lake", "env", "lean", "--run", "Tests/SaplingCeremonyChallenge.lean",
         "--sprout", str(args.reference.resolve())],
        cwd=lean_root, input=suffix, check=False,
    ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
