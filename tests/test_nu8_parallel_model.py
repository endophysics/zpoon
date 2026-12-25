"""No-native model controls; set ZPOON_NU8_CAMPAIGN to the retained Campaign directory."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))

import historical_script_reference as fixture_signing
import nu8_acceptance_projection as originals
from nu8_parallel_model import plan, project
from nu8_resource_old import jobs as old_trials
from nu8_suffix import old_coinbase, old_input, old_transaction, transparent_projection
import typed_coin_reference as coins
import v7_legacy_reference as legacy
from v7_legacy_cases import push
from v7_reference import SOURCE, compact
from v7_transparent_cases import legacy as output
import zip229_reference as v6

CAMPAIGN = Path(os.environ.get('ZPOON_NU8_CAMPAIGN',
                              ROOT / 'artifacts' / 'transition-queries' / 'worker' / 'Campaign'))
R0, R1, R2, R3 = ('expired-07-h600', 'expired-09-h601', 'expired-14-h602', 'expired-16-h603')


def load(stem):
    return json.loads((CAMPAIGN / (stem + '.json')).read_bytes())


def retained(parent, candidate):
    frame, = load(candidate + '.request')['blocks']
    attempt, = load(candidate)['attempts']
    return frame, load(parent)['observed'], attempt


def close_fixture():
    """Independent original V5/V6 Script fixture, never an accepted header or worker receipt."""
    wire_parent = 'ee' * 32
    profile = 'aa' * 32
    height, branch = 600, originals.BRANCH
    cb = old_coinbase(5, branch, height, [output(10, b'\x51')])
    # The rightmost key is tried first and fails. The other signs the first spend.
    lock = b'\x51' + push(fixture_signing.pub(2)) + push(fixture_signing.pub(1)) + b'\x52\xae'
    # The first branch is skipped. The active CHECKSIG gets an empty signature:
    # it makes a local attempt but no crypto call, and OP_NOT makes it succeed.
    key = push(fixture_signing.pub(2))
    empty = b'\x00\x63' + key + b'\xad\x68' + key + b'\xac\x91'
    first_point = bytes.fromhex('bb' * 32)
    opts = [output(18, empty), output(18, empty)]
    unsigned = old_transaction(6, branch, height, [old_input(first_point, 0)], opts)
    ctx = {'target': 'transparent', 'inputIndex': 0, 'hashType': 1,
           'previousOutputs': [{'value': 40, 'scriptPubKey': lock.hex()}]}
    msg = v6.signature_tree(v6.parse(unsigned), ctx)['digest']
    sig = fixture_signing.sign(bytes.fromhex(msg), 2, 1)
    first = old_transaction(6, branch, height, [old_input(first_point, 0, b'\x00' + push(sig))], opts)
    point = bytes.fromhex(v6.txid_tree(v6.parse(first))['digest'])
    spend = [old_transaction(5, branch, height, [old_input(point, i, b'\x00')], [output(15, b'\x51')])
             for i in range(2)]
    parent = {'hash': first_point[::-1].hex(), 'index': 0, 'created': 550, 'coinbase': False,
              'version': 5, 'creator': None, 'payload': {'kind': 'legacy', 'value': 40, 'scriptPubKey': lock.hex()}}
    cut = {'profile': profile, 'parentId': wire_parent, 'parent': str(height - 1), 'height': str(height),
           'activation': str(height), 'maxSubsidy': '1250000000', 'revision': SOURCE}
    state = {'tip': wire_parent, 'height': height - 1, 'nsmValueBalance': 0,
             **{k + 'ValueBalance': 0 for k in ('sprout', 'sapling', 'orchard', 'ironwood', 'deferred')},
             'transparentValueBalance': 40}
    maps = {p + suffix: [] for p in originals.POOLS for suffix in ('Anchors', 'Nullifiers')}
    before = {'entries': [parent], 'decision': 'synthetic-control', 'fdldf': 0, 'stop': None,
              'historical': {'snapshot': [{'state': state}], 'maps': maps, 'profile': {
                  'profileSha256': profile, 'consensus': {'activations': {'nu8': height},
                      'subsidy': {'maxSubsidy': 1250000000, 'coinbaseMaturity': 100}}}}}
    transactions = [cb, first, *spend]
    header = (4).to_bytes(4, 'little') + bytes.fromhex(wire_parent) + bytes(104) + compact(1344) + bytes(1344)
    raw = header + compact(len(transactions)) + b''.join(transactions)
    frame = {'sourceHex': raw.hex(), 'receivedAt': 123}
    entry = {'key': {'hash': first_point.hex(), 'index': '0'}, 'coin': originals._coin(parent)}
    resolved = transparent_projection([entry], transactions, branch, height)
    rows = [dict(r, ordinal=str(i), version=str(r['version'])) for i, r in enumerate(resolved['rows'])]
    parsed = originals._parsed(raw)['occurrences']
    q = {'budget': '2000000', 'epoch': str(branch)}
    frames = [coins._frame(q, {'source': originals._source(b), 'selection': None}) for b in transactions]
    trace = old_trials(parsed, frames, rows)
    attempt = {'status': 'ok', 'profile': profile, 'generation': 12, 'parent': wire_parent, 'height': height,
               'receivedAt': 123, 'scope': {'session': 28, 'generation': 12, 'fingerprint': sha256(raw).hexdigest(),
                   'block': sha256(sha256(header).digest()).digest()[::-1].hex()},
               'resolution': {'id': '28:12', 'parent': {'context': cut, 'entries': [entry],
                   'balances': ['40'] + ['0'] * 6, 'reserve': '0'}, 'rows': rows},
               'stages': ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed'],
               'transparent': {'pq': [], 'legacy': []}, 'shielded': [], 'recovery': [],
               'old': [{k: r[k] for k in ('transaction', 'input', 'events')} for r in trace]}
    return frame, before, attempt


class OriginalScriptControl(unittest.TestCase):
    def test_false_multisig_empty_and_skipped_calls_on_original_occurrences(self):
        frame, before, attempt = close_fixture()
        projected = project(frame, before, attempt)
        jobs = projected['plan']['jobs']['oldScript']
        self.assertEqual([(j['occurrence'], j['index'], j['version']) for j in jobs],
                         [(1, 0, 6), (2, 0, 5), (3, 0, 5)])
        self.assertEqual(jobs[1]['script'], jobs[2]['script'])
        self.assertNotEqual(jobs[1]['scriptSpan'], jobs[2]['scriptSpan'])
        graph = projected['plan']['dependsOn']
        self.assertIn('resolve:1', graph['resolve:3'])
        self.assertNotIn(jobs[1]['id'], graph[jobs[2]['id']])
        old = projected['observed']['jobs']
        verifies = [c for c in old[jobs[0]['id']]['calls'] if c['role'] == 'verify']
        self.assertEqual([c['accepted'] for c in verifies], [False, True])
        self.assertEqual(verifies[0]['event']['digest'], verifies[1]['event']['digest'])
        self.assertTrue(all(c['digestFrontierInputBytes'] for c in verifies))
        for job in jobs[1:]:
            c, = old[job['id']]['calls']
            self.assertEqual((c['role'], c['event']['operand']), ('attempt', ''))
            self.assertNotIn('primitive', c)
        self.assertEqual(projected['observed']['callsByPrimitive'], {'ecdsaSecp256k1': 2})

    def test_equal_programs_cannot_reuse_an_old_slot_or_forge_its_message(self):
        frame, before, attempt = close_fixture()
        bad = deepcopy(attempt)
        bad['old'][2] = bad['old'][1]
        with self.assertRaisesRegex(ValueError, 'old job location'):
            project(frame, before, bad)
        attempt['old'][0]['events'][1]['digest'] = '00' * 32
        with self.assertRaisesRegex(ValueError, 'original-input sighash'):
            project(frame, before, attempt)


@unittest.skipUnless((CAMPAIGN / 'expired-boot.json').is_file(), 'retained NU8 Campaign corpus not installed')
class RetainedDemand(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = [retained(parent, name) for parent, name in zip(['expired-boot', R0, R1, R2], [R0, R1, R2, R3])]
        cls.h600, cls.h601, cls.h602, cls.h603 = [project(*args) for args in cls.cases]

    def test_formats_source_binding_and_absent_sites(self):
        zero, mixed, pq, old = (x['plan'] for x in (self.h600, self.h601, self.h602, self.h603))
        self.assertEqual(mixed, plan(*self.cases[1][:2]))
        self.assertEqual(mixed['binding']['sourceHex'], self.cases[1][0]['sourceHex'])
        self.assertEqual([t['version'] for t in mixed['occurrences']], [6, 7, 5, 7])
        self.assertEqual(zero['occurrences'][0]['pools']['ironwood']['presence'], 'empty')
        self.assertEqual(mixed['occurrences'][1]['pools']['ironwood']['presence'], 'absent')
        self.assertEqual(mixed['occurrences'][2]['pools']['ironwood']['presence'], 'not-in-format')
        self.assertEqual(mixed['occurrences'][2]['spent'][0]['creator'], '1')
        self.assertIn('resolve:1', mixed['dependsOn']['resolve:2'])
        self.assertEqual(mixed['dependsOn']['shielded:0'][0], 'transparentCheck')
        self.assertEqual(pq['dependsOn']['recovery:0'][0], 'shielded:drained')
        self.assertEqual(old['dependsOn']['shielded:drained'], ['shielded:0', 'shielded:1'])
        self.assertEqual(self.h600['observed']['callsByPrimitive'], {})
        self.assertEqual(self.h600['observed']['coverage'], 'complete')
        self.assertEqual(self.h601['observed']['jobs']['oldScript:0']['calls'], [])

    def test_fixed_widths_distinct_per_site_messages_and_density(self):
        jobs = self.h601['plan']['jobs']['shielded']
        ironwood, = jobs
        self.assertEqual((ironwood['actionCount'], ironwood['actionBytes']), (2, 1640))
        proof, *signatures = ironwood['calls']
        self.assertEqual((proof['proofBytes'], proof['instanceRows'], proof['instanceFields']), (7264, 2, 20))
        self.assertEqual([c['role'] for c in signatures], ['actionSignature', 'actionSignature', 'binding'])
        self.assertEqual([(c['messageBytes'], c['signatureBytes']) for c in signatures], [(32, 64)] * 3)
        self.assertEqual(len({c['args']['message'] for c in signatures}), 3)
        sapling, orchard = self.h603['plan']['jobs']['shielded']
        self.assertEqual([c['proofBytes'] for c in sapling['calls'] if c['proofBytes']], [192] * 3)
        self.assertEqual(len({c['args']['message'] for c in orchard['calls'] if c['signatureBytes']}), 1)
        self.assertEqual(self.h602['observed']['visibleInputs']['signatureBytes'], 7812 + 3 * 64)
        for x, actions in ((self.h600, 0), (self.h601, 2), (self.h602, 2), (self.h603, 2)):
            cost = x['costComparison']
            self.assertEqual(cost['density']['actions'], actions)
            base, future = cost['models'].values()
            self.assertEqual(base['visiblePrefix']['workUnits'] - future['visiblePrefix']['workUnits'],
                             30 + 8 * actions if actions else 0)
        base = self.h603['costComparison']['models']['individualIllustration']['visiblePrefix']
        self.assertLess(base['criticalPathUnits'], base['workUnits'])
        self.assertEqual(base['waveUnits']['1'], base['workUnits'])
        self.assertEqual(base['waveUnits']['2'], base['criticalPathUnits'])

    def test_refusals_do_not_erase_conditional_source_instances(self):
        legacy_bad = project(*retained(R0, 'expired-08-h601-bad-legacy-auth'))
        self.assertEqual(legacy_bad['observed']['jobs']['legacyV7:0']['calls'][-1]['accepted'], False)
        self.assertEqual(legacy_bad['observed']['jobs']['legacyV7:1']['state'], 'unobserved')
        self.assertEqual(legacy_bad['observed']['jobs']['shielded:0']['state'], 'unobserved')
        self.assertEqual(legacy_bad['instances']['fixedShieldedRoles']['ironwood:actionSignature'], 2)
        pq_bad = project(*retained('isolates-02-h601', 'isolates-03-h602-bad-pq-signature'))
        failed, = pq_bad['observed']['jobs']['pqV7:0']['calls']
        self.assertEqual((failed['primitive'], failed['accepted']), ('bonsai', False))
        self.assertEqual(pq_bad['observed']['jobs']['recovery:0']['state'], 'unobserved')
        self.assertIsNone(pq_bad['observed']['consensusCharges'])
        late = project(*retained(R2, 'expired-15-h603-bad-old-binding'))
        self.assertEqual(late['observed']['coverage'], 'complete')
        self.assertEqual(late['observed']['jobs']['shielded:1']['outcome'], 'false')

    def test_header_and_freshness_refusals_are_not_zero_work_acceptances(self):
        early = project(*retained('expired-boot', 'expired-01-h600-invalid-equihash'))
        self.assertEqual(early['observed']['coverage'], 'preflight')
        duplicate = project(*retained(R1, 'expired-13-h602-reused-nullifier'))
        self.assertEqual(duplicate['plan']['sourceProblem']['reason'], 'duplicate-nullifier')
        self.assertEqual(duplicate['instances']['jobsByFamily']['shielded'], 1)
        self.assertEqual(duplicate['observed']['jobs']['shielded:0']['state'], 'unobserved')
        missing = project(*retained(R1, 'expired-12-h602-reused-input'))
        self.assertFalse(missing['plan']['inventoryComplete'])
        self.assertEqual(missing['plan']['sourceProblem']['stage'], 'resolution')
        self.assertIsNone(missing['costComparison']['models']['individualIllustration']['sourceFloor'])

    def test_shared_roles_remain_bound_to_v7_sites_and_v6_recovery(self):
        modern = project(*retained('modern-spends-02-h602', 'modern-spends-05-h603-v7'))
        self.assertEqual([bundle['version'] for bundle in modern['plan']['jobs']['shielded']], [7, 7])
        orchard = modern['plan']['jobs']['shielded'][1]
        self.assertEqual(orchard['instanceScope']['key'], ['3', '0'])
        messages = [c['args']['message'] for c in orchard['calls'] if c['signatureBytes']]
        self.assertEqual(len(set(messages)), 3)
        v6_recovery = project(*retained('funded-02-live-h601', 'funded-03-live-h602-invalid-note'))
        recovery, = v6_recovery['plan']['jobs']['recovery']
        self.assertEqual((recovery['version'], recovery['actionCount']), (6, 2))
        self.assertEqual(v6_recovery['observed']['coverage'], 'censored')
        self.assertEqual(v6_recovery['observed']['jobs']['recovery:0']['state'], 'reply-without-calls')
        self.assertNotIn('recovery:note', v6_recovery['observed']['callsByPrimitive'])

    def test_receipt_identity_omission_and_substitution(self):
        frame, before, attempt = self.cases[2]
        missing = dict(attempt, recovery=[])
        with self.assertRaisesRegex(ValueError, 'recovery prefix cardinality'):
            project(frame, before, missing)
        foreign = deepcopy(attempt)
        foreign['shielded'][0]['response']['calls'][1]['args']['message'] = 'aa' * 32
        with self.assertRaisesRegex(ValueError, 'shielded primitive instance'):
            project(frame, before, foreign)
        with self.assertRaisesRegex(ValueError, 'candidate parent/profile/height/time'):
            project(frame, self.cases[1][1], attempt)
        with self.assertRaisesRegex(ValueError, 'candidate parent/profile/height/time'):
            project(dict(frame, receivedAt=frame['receivedAt'] + 1), before, attempt)


if __name__ == '__main__':
    unittest.main()
