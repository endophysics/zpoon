#!/usr/bin/env python3
"""Supplied component cases only. Compare every local update to a fresh SDK tree from the empty prefix."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from historical_note_tree_reference import EMPTY_ROOT, observation_request
from review_transport import require, unique


def cases():
    for pool, a in [('orchard', 11), ('ironwood', 17)]:
        leaves = []
        for batch in ([], [a], [7], [a], [a], [], [23, 7, a], [31], [a], []):
            leaves.extend(batch)
            yield pool, batch, observation_request(leaves)


def wire(value):
    return (json.dumps(value, separators=(',', ':'), sort_keys=True) + '\n').encode()


def capture(data, native):
    with ((data / 'native.stdin').open('xb') as sent, (data / 'native.stdout').open('xb') as observed,
          (data / 'native.stderr').open('xb') as error):
        for _, _, req in cases():
            sent.write(wire(req))
            subprocess.run([native, '--observe-note-tree'], input=wire(req), stdout=observed, stderr=error,
                           check=True, timeout=30)


def verify(data):
    for engine in ('lean', 'native'):
        require(not (data / (engine + '.stderr')).read_bytes(), f'{engine} component diagnostics')
    sent, local, native = [(data / p).read_bytes().splitlines(keepends=True)
                           for p in ('native.stdin', 'lean.stdout', 'native.stdout')]
    return check_prefixes(cases(), sent, local, native)


def check_prefixes(schedule, sent, local, native):
    previous = {}
    observed = {}
    for (pool, batch, req), original, row, answer in zip(schedule, sent, local, native, strict=True):
        label = f"{pool} update to {len(req['leaves'])} leaves"
        require(original == wire(req), label + ' source')
        whole = json.loads(answer, object_pairs_hook=unique)
        size = len(req['leaves'])
        require(set(whole) == {'position', 'frontier', 'count', 'root'} and
                wire(whole.pop('position')) == wire(size - 1 if size else None) and
                wire(whole['count']) == wire(size), label + ' SDK observation')
        if not size:
            require([whole['root'], whole['frontier']] == [EMPTY_ROOT, '00'], label + ' empty root')
        require(wire(json.loads(row, object_pairs_hook=unique)) == wire({'pool': pool, 'batch': batch, **whole}),
                label + ' local construction differs')
        state = (size, whole['frontier'], whole['root'])
        if not batch and pool in previous:
            require(state == previous[pool], label + ' empty batch changed state')
        # Both pools use the same SDK operation. Its input, not a row number
        # or a pool label, determines the result even across separate runs.
        require(observed.setdefault(original, state) == state, label + ' inconsistent repeated input')
        previous[pool] = state
    return len(local)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('--native', type=Path, help='capture fresh comparisons; otherwise reconsume')
    args = parser.parse_args()
    if args.native:
        capture(args.data, args.native)
    print(verify(args.data), 'compared prefixes')
