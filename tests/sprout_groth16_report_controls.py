#!/usr/bin/env python3
"""Reject the substituted proof in the recorded H4/H5 comparison publication."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))

from branch_sessions import HistoricalTranscript, RowOverlay
from sprout_groth16_controls import equal, load_prefix, publication


class ChangedProof(HistoricalTranscript):
    def ask(self, row=None):
        report = self.report(row)
        body = report.body
        if report.outcome['invocation'] != 14:
            return body

        attempt = body['attempts'][0]
        receipt = attempt['normalized'][4]
        equal((body['status'], attempt['height'], receipt['job']['kind']),
              ('published', 4, 5), 'original comparison publication proof site')
        statement = receipt['sproutProof']
        proof = statement['proof']
        changed = ('0' if proof[0] != '0' else '1') + proof[1:]
        normalized = RowOverlay(attempt['normalized'], 4, receipt | {'sproutProof': statement | {'proof': changed}})
        return body | {'attempts': RowOverlay(body['attempts'], 0, attempt | {'normalized': normalized})}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', type=Path)
    parser.add_argument('worker', type=Path)
    args = parser.parse_args()
    init, originals = load_prefix(args.inputs, 5)

    with HistoricalTranscript(args.worker).open() as channel:
        baseline = publication(channel, init, originals, compare=True)
    equal(baseline['proofs'], 3, 'checked H4 and both independent H4 replays')

    try:
        with ChangedProof(args.worker).open() as channel:
            publication(channel, init, originals, compare=True)
    except ValueError as exc:
        equal(str(exc), 'H4 checked Sprout proof statement', 'substitution reached the mandatory proof check')
    else:
        raise ValueError('accepted invocation 14 normalized[4].sproutProof.proof mutation')
    print(json.dumps({'baseline': baseline, 'rejected': 'invocation 14 normalized[4].sproutProof.proof'}))


if __name__ == '__main__':
    main()
