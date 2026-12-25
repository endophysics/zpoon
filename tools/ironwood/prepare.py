#!/usr/bin/env python3
"""Check the checked-in source port. Never fetch, overlay or rebuild dependencies."""

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parents[1] / 'lean'
IRONWOOD = '6ea8611d82582c0a4666332b7dd0c83f9e31642b'
UPSTREAM = {
    'Clean': 'e4f973bf3aed32673cdb9c381ec5671535bae051',
    'CompElliptic': '2c0444035a84db957f27f06433715058d1e890ad',
    'CompPoly': 'd458e5cebd364b15660ff8de20ec964dcd52c120',
}


def check():
    sys.path.insert(0, str(ROOT.parent))
    from lean_artifacts import require_package
    from lean_owners import locked_vendor_files
    require_package(LEAN)
    original = json.loads((ROOT / 'locks/ironwood.json').read_bytes())
    if {p['name']: p['rev'] for p in original['packages'] if p['name'] in UPSTREAM} != UPSTREAM:
        raise SystemExit('unreviewed upstream dependency selection')
    selected = locked_vendor_files(LEAN.parent, required=True)
    print(f'{len(selected)} pinned files; Ironwood {IRONWOOD}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', required=True)
    parser.parse_args()
    check()
