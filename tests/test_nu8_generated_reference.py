"""Single-poison checks against the retained production observations."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import nu8_generated_reference as generated
import nu8_transition_compare as compare
import nu8_transition_operations as operations
import nu8_transition as transition
import nu8_transition_fixtures as extras
import nu8_acceptance_identity as identity
from review_transport import load


INPUTS = Path(os.environ.get('NU8_TRANSITION_INPUTS',
    Path(__file__).resolve().parents[1] / 'artifacts/transition-queries/worker'))
HISTORIES = Path(os.environ.get('NU8_GENERATED_HISTORIES', 'missing-generated-histories'))


@unittest.skipUnless((INPUTS/'Proofs/Zebra/expired-boot.json').is_file(), 'retained transition corpus unavailable')
class RetainedReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = INPUTS/'Proofs/Zebra'
        cls.boot = load(folder/'expired-boot.request.json')
        cls.observed = load(folder/'expired-boot.json')['observed']
        cls.plan = generated._plan(INPUTS, {'funded':False}, cls.boot)
        cls.plan.check(cls.observed)

    def test_missing_and_extra_query_are_not_agreement(self):
        rows = self.observed['footprint']['utxos']
        self.assertTrue(rows)
        for altered in (rows[1:], rows + [dict(rows[0], hash='ff'*32)]):
            mutant = dict(self.observed, footprint=dict(self.observed['footprint'], utxos=altered))
            with self.assertRaises(ValueError):
                self.plan.check(mutant)

    def test_codec_has_no_identity_but_untraced_early_refusal_requires_it(self):
        folder = INPUTS/'Proofs/Zebra'
        codec = 'expired-00-h600-noncanonical-count'
        frame = load(folder/(codec+'.request.json'))
        reply = load(folder/(codec+'.json'))
        compare.refusal(extras.STRUCTURE, frame, self.observed, reply)
        with self.assertRaisesRegex(ValueError, 'unparsed source identity'):
            compare.refusal(extras.STRUCTURE, frame, self.observed, dict(reply, identity=None))

        case = 'h600-invalid-equihash'
        frame = load(folder/f'untraced-00-{case}.request.json')
        reply = load(folder/f'untraced-00-{case}.json')
        parent = load(folder/'untraced-boot.json')['observed']
        compare.refusal(case, frame, parent, reply, trace=False)
        reply['identity']['transactions'][0]['removalBalance'] = False
        with self.assertRaisesRegex(ValueError, 'refusal decoded identity'):
            compare.refusal(case, frame, parent, reply, trace=False)

    def test_untraced_ordered_removals_across_versions(self):
        folder = INPUTS/'Proofs/Zebra'
        case = 'h601-bad-legacy-auth'
        frame = load(folder/f'untraced-03-{case}.request.json')
        reply = load(folder/f'untraced-03-{case}.json')
        parent = load(folder/'untraced-02-h600.json')['observed']
        compare.refusal(case, frame, parent, reply, trace=False)
        txs = reply['identity']['transactions']
        self.assertEqual([(tx['version'],tx['removalBalance']) for tx in txs], [(6,0),(7,0),(5,0),(7,-3)])
        for tx in txs:
            with self.subTest(ordinal=tx['ordinal']):
                tx['removalBalance'] += 1
                with self.assertRaisesRegex(ValueError, 'refusal decoded identity'):
                    compare.refusal(case, frame, parent, reply, trace=False)
                tx['removalBalance'] -= 1

    def test_unrelated_early_refusal_is_not_median(self):
        folder = INPUTS/'Proofs/Zebra'
        frame = load(folder/'expired-03-h600-median.request.json')
        frame = {k:frame[k] for k in ('sourceHex','receivedAt')}
        reply = load(folder/'expired-03-h600-median.json')
        compare.refusal('h600-median', frame, self.observed, reply)
        poisoned = dict(reply, stage='equihash')
        with self.assertRaisesRegex(ValueError, 'reference attribution'):
            compare.refusal('h600-median', frame, self.observed, poisoned)


@unittest.skipUnless((INPUTS/'Proofs/Zebra/expired-boot.json').is_file() and
                     (HISTORIES/'plan.json').is_file(), 'retained generated histories unavailable')
class RetainedRefusalControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lanes = {lane['id']: lane for lane in load(HISTORIES/'plan.json')['lanes']}
        for name in ('mixed', 'live'):
            cls.check(name, HISTORIES/'sessions'/name/'zebra')

    @classmethod
    def check(cls, name, out, **kwargs):
        command = load(out/'command.json')
        ids = {'zebra': dict(command['binary'], path=command['argv'][0])}
        return generated.check(INPUTS, cls.lanes[name], ids, out,
                               HISTORIES/'sessions'/name/'native', **kwargs)

    def mutated(self, name, index, change, error):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td)/'zebra'
            shutil.copytree(HISTORIES/'sessions'/name/'zebra', out)
            row = load(out/f'{index}.json')
            change(row)
            raw = (json.dumps(row, separators=(',', ':')) + '\n').encode()
            (out/f'{index}.json').write_bytes(raw)
            lines = (out/'stdout.jsonl').read_bytes().splitlines(keepends=True)
            lines[index] = raw
            (out/'stdout.jsonl').write_bytes(b''.join(lines))
            run = load(out/'run.json')
            run['records'][index]['response'] = sha256(raw).hexdigest()
            run['stdout'] = identity.info(out/'stdout.jsonl')
            (out/'run.json').write_text(json.dumps(run))
            with self.assertRaisesRegex(ValueError, error):
                self.check(name, out)

    def test_source_messages_and_required_failure(self):
        def message(role):
            def change(row):
                event = next(e for e in row['operations'] if e.get('role') == role)
                event['message'] = '00'*32
            return change
        self.mutated('mixed', 5, message('actionSignature'), 'wrong pool dispatch')
        self.mutated('mixed', 5, message('binding'), 'wrong pool dispatch')
        self.mutated('live', 4, message('shared'), 'wrong pool dispatch')
        self.mutated('live', 4, lambda row: row.update(
            operations=[e for e in row['operations'] if e['pool'] != 'Ironwood']),
            'missing required failed refusal site')

    def test_direct_refusal_rejects_contradictory_decoded_identity(self):
        base = HISTORIES/'sessions/mixed'
        raw = bytes.fromhex(self.lanes['mixed']['steps'][4]['frame']['sourceHex'])
        attempt = load(base/'native/5.json')['attempts'][0]
        before = load(base/'native/4.json')['observed']
        prior = [load(base/f'zebra/{n}.json') for n in range(1, 5)]
        row = load(base/'zebra/5.json')
        groups = operations.refusal(row, raw, attempt, prior, before)
        operations.target('h602-bad-pq-signature', groups)
        block = row['identity']
        for target, key, wrong in ((block, 'branch', 0), (block['transactions'][1], 'removalBalance', 999)):
            with self.subTest(key=key):
                original = target[key]
                target[key] = wrong
                with self.assertRaisesRegex(ValueError, 'refusal decoded identity'):
                    operations.refusal(row, raw, attempt, prior, before)
                target[key] = original

    def test_callback_and_cancelled_sibling(self):
        def poison(row):
            next(e for e in row['operations'] if e['event'] == 'bonsai')['message'] = '00'*32
        self.mutated('mixed', 5, poison, 'refusal callback binding')
        base = HISTORIES/'sessions/mixed'
        lane = self.lanes['mixed']
        row = load(base/'zebra/5.json')
        row['operations'] = [e for e in row['operations'] if e['pool'] != 'Ironwood']
        prior = [{k: r[k] for k in ('requestId','status','identity','operations')}
                 for r in (load(base/f'zebra/{n}.json') for n in (1, 2, 3, 4))]
        attempt = load(base/'native/5.json')['attempts'][0]
        groups = operations.refusal(row, bytes.fromhex(lane['steps'][4]['frame']['sourceHex']),
                                   attempt, prior, load(base/'native/4.json')['observed'])
        operations.target('h602-bad-pq-signature', groups)
        altered = deepcopy(attempt)
        altered['resolution']['rows'][1]['spent'][0]['value'] = '0'
        with self.assertRaisesRegex(ValueError, 'refusal typed predecessor coins'):
            operations.refusal(row, bytes.fromhex(lane['steps'][4]['frame']['sourceHex']),
                               altered, prior, load(base/'native/4.json')['observed'])
        partial = load(base/'zebra/5.json')
        partial['operations'] = [e for e in partial['operations']
                                 if e['pool'] != 'Ironwood' or e.get('role') == 'actionSignature' and e['index'] == 0]
        groups = operations.refusal(partial, bytes.fromhex(lane['steps'][4]['frame']['sourceHex']),
                                   attempt, prior, load(base/'native/4.json')['observed'])
        operations.target('h602-bad-pq-signature', groups)

    def test_cache_hit_requires_exact_source_bound_insertion(self):
        base = HISTORIES/'sessions/mixed'
        row = load(base/'zebra/3.json')
        prior = [{k: r[k] for k in ('requestId','status','identity','operations')}
                 for r in (load(base/'zebra/1.json'), load(base/'zebra/2.json'))]
        attempt = load(base/'native/3.json')['attempts'][0]
        raw = bytes.fromhex(self.lanes['mixed']['steps'][2]['frame']['sourceHex'])
        before = load(base/'native/2.json')['observed']
        operations.refusal(row, raw, attempt, prior, before)
        altered = deepcopy(prior)
        next(e for e in altered[1]['operations']
             if e.get('pool') == 'Ironwood' and e.get('role') == 'actionSignature')['message'] = '00'*32
        with self.assertRaisesRegex(ValueError, 'cache hit without successful exact insertion'):
            operations.refusal(row, raw, attempt, altered, before)

    def test_spent_coin_provenance_from_checked_earlier_predecessors(self):
        lane = next(lane for lane in transition.ALL if lane.name == 'isolates')
        prior, coins, previous, checked = [], {}, None, []
        for key, case in lane.sequence():
            candidate = load(INPUTS/'Campaign'/f'{key}.json')
            row = load(INPUTS/'Proofs/Zebra'/f'{key}.json')
            if case in ('h603-spent-pq', 'h603-spent-pq-distinct'):
                raw = bytes.fromhex(transition.frame(INPUTS, lane, case)['sourceHex'])
                operations.refusal(row, raw, candidate['attempts'][0], prior, previous['observed'], coins)
                with self.assertRaisesRegex(ValueError, 'refusal unavailable predecessor coins'):
                    operations.refusal(row, raw, candidate['attempts'][0], prior, previous['observed'])
                checked.append(case)
            if case not in (None, transition.DETACH, transition.RESTORE, 'stale', extras.STRUCTURE):
                prior.append({k: row[k] for k in ('requestId','status','identity','operations')})
            operations.remember(coins, candidate['observed'])
            previous = candidate
        self.assertEqual(checked, ['h603-spent-pq', 'h603-spent-pq-distinct'])

    def test_observer_receives_real_comparators(self):
        seen = []
        def observe(family, index, comparator, observed):
            seen.append((family, index))
            return comparator(observed)
        self.check('mixed', HISTORIES/'sessions/mixed/zebra', observe=observe)
        self.assertEqual(seen, [('authorization', 5), ('continuation', 6)])


if __name__ == '__main__':
    unittest.main()
