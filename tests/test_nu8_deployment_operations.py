"""Detached faults: leave the successful child, original bytes and producer alone."""
from copy import deepcopy
import json
import os
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_deployment_driver as driver
from nu8_acceptance_exact import exact


H502 = 'd0c309e31e72d09542ea0e09f3561d532e75e4339cf57e8d2be5247e34de5a33'
ZERO = '00' * 32
LEGACY = 'deployment legacy trace'
EQ = 'deployment Equihash record'
TREE = 'deployment tree trace: '


def faults(a):
    legacy, = a['transparent']['legacy']
    verify, = [e for e in legacy['events'] if e['kind'] == 'verify']
    exact([a['scope']['fingerprint'], a['height'], legacy['occurrence'], legacy['outcome'], verify['result']],
          [H502, 502, 1, 'ok', True], 'missing original signed H502')
    # The first eight controls are the second review's unchanged faults.
    yield 'missing-legacy', LEGACY, 'transparent.legacy', []
    yield 'false-checksig', LEGACY, 'transparent.legacy.0.events.2.result', False
    yield 'foreign-digest', LEGACY, 'transparent.legacy.0.events.2.digest', ZERO
    yield 'foreign-occurrence', LEGACY, 'transparent.legacy.0.occurrence', 0
    yield 'script-error', LEGACY, 'transparent.legacy.0.outcome', 'error'
    yield 'missing-equihash', EQ, 'equihash', None
    yield 'missing-sapling', TREE + 'missing trace round', 'sapling', []
    yield 'missing-action', TREE + 'missing trace round', 'action', []
    yield 'duplicate-legacy', LEGACY, 'transparent.legacy', [legacy, legacy]
    yield 'duplicate-event', LEGACY, 'transparent.legacy.0.events.1', legacy['events'][0]
    yield 'mistyped-result', LEGACY, 'transparent.legacy.0.events.2.result', 1
    yield 'foreign-input', LEGACY, 'transparent.legacy.0.index', 1
    yield 'foreign-lock', LEGACY, 'transparent.legacy.0.lock', '51'
    yield 'foreign-unlock', LEGACY, 'transparent.legacy.0.unlock', ''
    yield 'foreign-sequence', LEGACY, 'transparent.legacy.0.sequence', 0
    yield 'foreign-time', LEGACY, 'transparent.legacy.0.lockTime', 1
    yield 'extra-pq', 'deployment PQ trace', 'transparent.pq', [legacy]
    yield 'extra-old', 'deployment old script trace', 'old', [legacy]
    yield 'foreign-job', EQ, 'equihash.request.job', 1
    yield 'foreign-header', EQ, 'equihash.request.raw', ZERO
    yield 'false-equihash', EQ, 'equihash.valid', False
    yield 'mistyped-equihash', EQ, 'equihash.valid', 1
    yield 'duplicate-round', TREE + 'trace request', 'sapling.1', a['sapling'][0]
    yield 'foreign-tree-job', TREE + 'trace request', 'action.0.request.job', 2
    yield 'mistyped-round', TREE + 'trace request', 'action.0.request.round', False
    yield 'foreign-tree-echo', TREE + 'trace echo', 'sapling.0.replies.0.request.candidate', ZERO
    yield 'foreign-primitive', TREE + 'trace primitive', 'action.0.replies.0.result', ZERO
    yield 'missing-reply', TREE + 'trace replies', 'action.1.replies', []
    yield 'foreign-history', 'deployment history record', 'history.root', ZERO
    yield 'mistyped-history', 'deployment history record', 'history.nodes', '4'
    yield 'foreign-context', 'resolution parent', 'resolution.parent.context.parentId', ZERO
    yield 'foreign-session', 'resolution owner', 'resolution.id', '0:2'
    yield 'omitted-row', 'resolution rows', 'resolution.rows', a['resolution']['rows'][:1]
    yield 'foreign-spend', 'resolution row spent', 'resolution.rows.1.spent.0.value', '0'
    yield 'foreign-signing-job', 'resolution row signing', 'resolution.rows.1.signing.job', '1'
    yield 'foreign-inventory', 'resolution inventory', 'resolution.inventory', []
    yield 'foreign-reserve', 'resolution summary childReserve', 'resolution.childReserve', '0'
    yield 'foreign-deposit', 'resolution deposits', 'fdldf', 1
    yield 'mistyped-charge', 'deployment charges', 'charges.total', False
    yield 'extra-shielded', 'deployment shielded', 'shielded', [{}]
    yield 'extra-recovery', 'deployment recovery', 'recovery', [{}]


def challenge(root, name):
    transcript = json.loads((root / name / 'transcript.json').read_bytes())
    profile = (root / 'funded-profiles/funding-after.json').read_bytes()
    steps = json.loads((root / 'funded-successors/cases.json').read_bytes())['steps']
    initial, records = transcript['initial'], transcript['records']
    driver.check_trace(profile, steps, initial, records)
    last = records[-1]
    attempt, = last['response']['attempts']
    rejected = {}
    for label, expected, path, value in faults(attempt):
        changed = deepcopy(attempt)
        target = changed
        *parents, field = path.split('.')
        for part in parents:
            target = target[int(part) if isinstance(target, list) else part]
        target[int(field) if isinstance(target, list) else field] = value
        altered = dict(last, response=dict(last['response'], attempts=[changed]))
        try:
            driver.check_trace(profile, steps, initial, [*records[:-1], altered])
        except ValueError as exc:
            if str(exc) != expected:
                raise AssertionError(f'{name} {label}: wrong boundary: {exc}') from exc
            rejected[label] = str(exc)
        else:
            raise AssertionError(f'{name} {label}: accepted corrupt operation record')
    return rejected


class OperationControls(unittest.TestCase):
    def test_signed_sessions(self):
        root = os.environ.get('NU8_DEPLOYMENTS')
        if not root:
            self.skipTest('set NU8_DEPLOYMENTS to the retained deployments directory')
        for name in ('extended', 'cold'):
            with self.subTest(session=name):
                rejected = challenge(Path(root), name)
                print(json.dumps({name: rejected}, sort_keys=True))


if __name__ == '__main__':
    unittest.main()
