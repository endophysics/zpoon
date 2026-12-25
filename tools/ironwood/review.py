#!/usr/bin/env python3
"""Read extracted capsules; no Lean, Cargo, git checkout, network or original machine needed."""

import argparse
from pathlib import Path
import subprocess as sp
import sys

sys.dont_write_bytecode = True
from native.campaign import read_json, same_json
from qualify import checked_result, digest, jobs_for, recorded, require, validate_matched


def files(root):
    found = {}
    for path in sorted(root.rglob('*')):
        require(not path.is_symlink(), 'unexpected symlink')
        if path.is_file() and path != root / 'inventory.json':
            found[path.relative_to(root).as_posix()] = digest(path)
    return found


def inventory(root):
    expected = read_json(root / 'inventory.json')
    require(files(root) == expected, f'{root.name}: missing, extra or changed files')


def compare(native, proofs):
    evidence = native / 'evidence'
    report = read_json(proofs / 'comparisons.json')
    validate_matched(report)
    require(same_json(read_json(proofs / 'h424.json'), recorded(evidence)), 'wrong accepted occurrence')
    jobs = jobs_for(evidence)
    require([j[0]['name'] for j in jobs] == [r.get('name') for r in report['results']], 'case membership/order changed')
    for (row, verdict, binding), observed in zip(jobs, report['results'], strict=True):
        checked = checked_result(row, verdict, binding, observed)
        require(checked['disposition'] == 'matched', 'unexpected verdict: ' + row['name'])
        require(observed.get('inputSha256') == checked['inputSha256'], 'wrong comparator input: ' + row['name'])
        require(same_json(checked, observed), 'wrong comparison association: ' + row['name'])
    return len(jobs)


def main():
    from audit import review_closures

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('native', type=Path)
    parser.add_argument('proofs', type=Path)
    args = parser.parse_args()
    inventory(args.source)
    sp.run([sys.executable, Path(__file__).parent / 'native/audit.py', args.native], check=True)
    count = compare(args.native, args.proofs)
    inventory(args.proofs)
    review_closures(args.source, args.proofs)
    print(f'{count} recorded comparisons re-associated. No fresh native or Lean execution.')


if __name__ == '__main__':
    main()
