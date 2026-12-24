import json
import os
from copy import deepcopy
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import nu8_generated_acceptance as acceptance
import nu8_acceptance_identity as identity
import nu8_acceptance_projection as projection
import nu8_acceptance_stages as stages
import nu8_acceptance_trees as trees
import nu8_selection_observations as selection


class GeneratedAcceptance(unittest.TestCase):
    def test_selection_checks_retained_consumed_parent(self):
        histories = os.environ.get('NU8_GENERATED_HISTORIES')
        inputs = os.environ.get('NU8_TRANSITION_INPUTS')
        if not histories or not inputs:
            self.skipTest('retained generated histories and prerequisite are not configured')
        retained = Path(histories)
        lane = next(x for x in json.loads((retained / 'plan.json').read_text())['lanes']
                    if x['id'] == 'second')
        frame = lane['steps'][0]['frame']
        folder = retained / 'sessions' / 'second' / 'native'
        previous = json.loads((folder / '0.json').read_text())
        reply = json.loads((folder / '1.json').read_text())
        attempt = reply['attempts'][0]
        parent = previous['observed']
        profile = parent['historical']['profile']['profileSha256']
        records = trees.transcript(Path(inputs))
        def check(trace):
            selection.attempt(trace, bytes.fromhex(frame['sourceHex']), frame['receivedAt'],
                              reply['session'], 0, 600, profile, 'checked', '', 'h600', [], parent, records)
        check(attempt)
        bad = deepcopy(attempt)
        bad['resolution']['parent']['reserve'] = '26003'
        with self.assertRaisesRegex(ValueError, 'resolution parent'):
            check(bad)

 
    def test_retained_deployment_resolutions(self):
        inputs = os.environ.get('NU8_TRANSITION_INPUTS')
        if not inputs:
            self.skipTest('retained transition prerequisite is not configured')
        campaign = Path(inputs) / 'Campaign'
        for prior, current, funded in (
                ('a500-00-a500-unknown-anchors', 'a500-01-a500-original', True),
                ('a642-02-a642-local-future', 'a642-03-a642-original', False),
                ('a642-03-a642-original', 'a642-04-a643-original', False)):
            with self.subTest(case=current):
                previous = json.loads((campaign / (prior + '.json')).read_text())
                reply = json.loads((campaign / (current + '.json')).read_text())
                request = json.loads((campaign / (current + '.request.json')).read_text())
                raw = bytes.fromhex(request['blocks'][0]['sourceHex'])
                parent = previous['observed']
                state = parent['historical']['snapshot'][0]['state']
                height = state['height'] + 1
                cut = {'profile': parent['historical']['profile']['profileSha256'],
                       'parentId': raw[4:36].hex(), 'parent': str(height - 1), 'height': str(height),
                       'activation': str(parent['nu8Activation']), 'maxSubsidy': '1250000000',
                       'revision': 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'}
                q = {'id': f"{previous['session']}:{previous['generation']}",
                     'epoch': str(projection.BRANCH), 'job': str(previous['generation']), 'budget': '2000000'}
                parsed = projection._parsed(raw)
                _, frames, _, _ = projection._project_transactions(parent['entries'], parsed, height)
                additional = (state['nsmValueBalance'] * (6_931_680_000 // 864) + 9_999_999_999) // 10_000_000_000
                subsidy = (1_250_000_000 // 2 // 3) // (1 << ((1458 + height - 480) // 864)) + additional
                locks = (subsidy * 12 // 100, subsidy * 8 // 100) if funded else (0, 0)
                resolution = reply['attempts'][0]['resolution']
                stages.check_resolution(current, resolution, parent, cut, parsed['occurrences'], frames, raw, q, locks)
                bad = deepcopy(resolution)
                bad['parent']['reserve'] = str(state['nsmValueBalance'] + 1)
                with self.assertRaisesRegex(ValueError, 'resolution parent'):
                    stages.check_resolution(current, bad, parent, cut, parsed['occurrences'], frames, raw, q, locks)

 
    def test_retained_economic_lanes(self):
        histories = os.environ.get('NU8_GENERATED_HISTORIES')
        inputs = os.environ.get('NU8_TRANSITION_INPUTS')
        if not histories or not inputs:
            self.skipTest('retained generated histories and prerequisite are not configured')
        retained = Path(histories)
        lanes = json.loads((retained / 'plan.json').read_text())['lanes']
        for lane in lanes:
            if lane['id'] not in ('first', 'second', 'mixed', 'older', 'funded', 'live'):
                continue
            for mode in ('native', 'local'):
                with self.subTest(lane=lane['id'], mode=mode):
                    folder = retained / 'sessions' / lane['id'] / mode
                    command = json.loads((folder / 'command.json').read_text())
                    acceptance.check(inputs, lane, command['programs'], mode, folder)

    def test_common_mode_retained_stream_poison(self):
        histories = os.environ.get('NU8_GENERATED_HISTORIES')
        inputs = os.environ.get('NU8_TRANSITION_INPUTS')
        if not histories or not inputs:
            self.skipTest('retained generated histories and prerequisite are not configured')
        retained = Path(histories)
        lane = next(x for x in json.loads((retained / 'plan.json').read_text())['lanes']
                    if x['id'] == 'second')
        changes = [
            ('resolution parent', lambda r: r['parent'].__setitem__('reserve', '26003')),
            ('resolution parent', lambda r: r['parent']['balances'].__setitem__(2, '0')),
            ('resolution parent', lambda r: r['parent']['entries'][0]['coin'].__setitem__('version', '6')),
            ('resolution afterFees', lambda r: r.__setitem__('afterFees', '25982')),
        ]
        with tempfile.TemporaryDirectory() as td:
            folders = {}
            originals = {}
            commands = {}
            for mode in ('native', 'local'):
                folder = Path(td) / mode
                shutil.copytree(retained / 'sessions' / 'second' / mode, folder)
                folders[mode] = folder
                originals[mode] = json.loads((folder / '1.json').read_text())
                commands[mode] = json.loads((folder / 'command.json').read_text())
                acceptance.check(inputs, lane, commands[mode]['programs'], mode, folder)
            acceptance.compare(folders['native'], folders['local'], lane)
            for diagnostic, mutate in changes:
                for mode, folder in folders.items():
                    reply = deepcopy(originals[mode])
                    mutate(reply['attempts'][0]['resolution'])
                    self.assertEqual(reply['observed'], originals[mode]['observed'])
                    data = (json.dumps(reply, separators=(',', ':'), sort_keys=True) + '\n').encode()
                    (folder / '1.json').write_bytes(data)
                    (folder / 'stdout.jsonl').write_bytes((folder / '0.json').read_bytes() + data)
                    result = json.loads((folder / 'result.json').read_text())
                    result['stdout'] = identity.info(folder / 'stdout.jsonl')
                    (folder / 'result.json').write_text(json.dumps(result))
                acceptance.compare(folders['native'], folders['local'], lane)
                for mode, folder in folders.items():
                    with self.subTest(diagnostic=diagnostic, mode=mode):
                        with self.assertRaisesRegex(ValueError, diagnostic):
                            acceptance.check(inputs, lane, commands[mode]['programs'], mode, folder)

 
    def test_retained_consumed_parent_and_economic_trace(self):
        histories = os.environ.get('NU8_GENERATED_HISTORIES')
        inputs = os.environ.get('NU8_TRANSITION_INPUTS')
        if not histories or not inputs:
            self.skipTest('retained generated histories and prerequisite are not configured')
        root = Path(inputs)
        retained = Path(histories)
        lane = next(x for x in json.loads((retained / 'plan.json').read_text())['lanes']
                    if x['id'] == 'second')
        frame = lane['steps'][0]['frame']
        history = projection._history(root, 'h600', lineage_frames=[lane['steps'][0]])
        changes = [
            ('resolution parent', lambda r: r['parent'].__setitem__('reserve', '26003')),
            *[('resolution parent', lambda r, i=i: r['parent']['balances'].__setitem__(
                i, str(int(r['parent']['balances'][i]) + 1))) for i in range(7)],
            ('resolution parent', lambda r: r['parent']['entries'][0]['coin'].__setitem__('created', '266')),
            ('resolution parent', lambda r: r['parent']['entries'][0]['coin'].__setitem__('script', '00')),
            ('resolution inventory', lambda r: r['inventory'][0].__setitem__('coinbase', False)),
            ('resolution row 0', lambda r: r['rows'][0].__setitem__('grossOut', '0')),
            *[('resolution ' + key, lambda r, key=key: r.__setitem__(key, str(int(r[key]) + 1)))
              for key in ('grossFees', 'voluntary', 'mandatory', 'miner', 'scheduled', 'additional',
                          'subsidy', 'deposits', 'afterPayout', 'afterFees', 'childReserve',
                          'physicalDelta', 'issuedDelta', 'reserveDelta')],
            ('resolution balances', lambda r: r['balances'].__setitem__(0, '0')),
        ]
        for mode in ('native', 'local'):
            folder = retained / 'sessions' / 'second' / mode
            previous = json.loads((folder / '0.json').read_text())
            reply = json.loads((folder / '1.json').read_text())
            attempt = reply['attempts'][0]
            profile = previous['observed']['historical']['profile']['profileSha256']
            def check(a):
                stages.operation_check('h600', a, frame, reply['session'], 0, True, root=root,
                                       profile=profile, parent=previous['observed'], history=history)
            check(attempt)
            for diagnostic, mutate in changes:
                with self.subTest(mode=mode, diagnostic=diagnostic):
                    poisoned = deepcopy(attempt)
                    mutate(poisoned['resolution'])
                    with self.assertRaisesRegex(ValueError, diagnostic):
                        check(poisoned)

 
    def test_reconsider_submits_exact_detached_frame(self):
        previous = {'session': 17, 'generation': 8, 'issued': [4]}
        detached = {'case': 'h600', 'frame': {'sourceHex': 'abcd', 'receivedAt': 123}, 'role': 'generated'}
        request = acceptance._request({'case': 'reconsider', 'frame': None}, previous, detached)
        self.assertEqual(request, {'session': 17, 'generation': 8, 'op': 'switch',
                                   'detach': [], 'blocks': [detached['frame']]})
        with self.assertRaisesRegex(ValueError, 'no frame'):
            acceptance._request({'case': 'reconsider', 'frame': None}, previous, None)

    def test_counts_only_actual_verifier_sites(self):
        attempt = {
            'old': [{'transaction': 2, 'input': 0, 'events': []}],
            'transparent': {
                'legacy': [{'events': [{'kind': 'verify', 'result': True},
                                       {'kind': 'verify', 'result': False},
                                       {'kind': 'push'}]}],
                'pq': [{'events': [{'operation': 'verify', 'accepted': False}]}],
            },
            'shielded': [{'request': {'pool': 'ironwood'}, 'response': {'calls': [
                {'accepted': True}, {'accepted': False}]}}],
        }
        counts = acceptance._site_counts(attempt)
        self.assertEqual(counts['legacy'], {'success': 1, 'rejection': 1})
        self.assertEqual(counts['pq'], {'success': 0, 'rejection': 1})
        self.assertEqual(counts['ironwood'], {'success': 1, 'rejection': 1})
        self.assertEqual(counts['old'], {'success': 1, 'rejection': 0})
        self.assertEqual(counts['sapling'], {'success': 0, 'rejection': 0})

    def test_generated_tree_requires_original_parent_and_effects(self):
        parent = {'count': 0, 'frontier': [], 'root': '00' * 32}
        child = {'count': 1, 'frontier': ['ab'], 'root': '11' * 32}
        row = {'sha256': 'other block', 'parent': parent, 'child': child,
               'commitmentsWire': ['leaf'], 'nullifiersWire': ['nullifier'],
               'nativeWholeTree': {'count': 1, 'frontier': ['ab'], 'root': '11' * 32}}
        class Oracle:
            def __init__(self, **kwargs):
                pass
            def __enter__(self):
                return self
            def __exit__(self, *args):
                return False
            def append(self, pool, before, leaves):
                return child
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / 'ShieldedFixtures').mkdir()
            (root / 'ShieldedFixtures/h602-ironwood.json').write_text(
                json.dumps({'blocks': [row], 'compressionCalls': []}))
            with patch.object(projection.trees, 'Trees', Oracle):
                self.assertEqual(projection._tree(root, 'h602', b'new block', parent, ['leaf'],
                                                  ['nullifier'], generated=True), child)
                for before, leaves, nullifiers in [({**parent, 'count': 1}, ['leaf'], ['nullifier']),
                                                    (parent, ['different'], ['nullifier']),
                                                    (parent, ['leaf'], ['different'])]:
                    with self.assertRaisesRegex(ValueError, 'missing source-bound tree evidence'):
                        projection._tree(root, 'h602', b'new block', before, leaves, nullifiers, generated=True)


if __name__ == '__main__':
    unittest.main()
