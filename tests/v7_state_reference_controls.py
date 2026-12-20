"""Focused source/state controls for the independent state oracle."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v6_reference
import v7_block_cases
import v7_state_reference as reference


class Trees:
    """Deterministic local control: tree cryptography is tested by its owner."""
    def preflight(self, pool, tree, leaves):
        if tree['count'] + len(leaves) > 2**32:
            raise ValueError('capacity:' + pool)

    def append(self, pool, tree, leaves):
        return {**tree, 'count': tree['count'] + len(leaves)}


def request(ident):
    q = deepcopy(next(q for i, _, q in v7_block_cases.cases() if i == ident))
    q.pop('interpreted', None)
    resolver = q['resolver']
    pools = {p: {'balance': resolver['balances'][i + 2], 'active': True,
                 'root': '00' * 32, 'frontier': '', 'count': 0,
                 'anchors': [['00' * 32, '00' * 32]], 'nullifiers': []}
             for i, p in enumerate(reference.POOLS)}
    q['retained'] = {'height': int(resolver['context']['parent']),
        'tip': resolver['context']['parentId'],
        'history': bytes.fromhex(q['context']['history'])[::-1].hex(),
        'transparent': resolver['balances'][0], 'sprout': resolver['balances'][1],
        'deferred': resolver['balances'][5], 'reserve': resolver['reserve'], 'pools': pools}
    q['authorize'] = False
    return q


class StateReferenceControls(unittest.TestCase):
    def test_old_pool_fields_read_exact_intervals_and_order(self):
        spend = b'\x11' * 32 + b'\x22' * 32 + b'\x33' * 32
        output = b'\x44' * 32 + b'\x55' * 32 + b'\x66' * 692
        action = b'\x77' * 32 + b'\x88' * 32 + b'\x99' * 32 + b'\xaa' * 32 + b'\xbb' * 692
        tx = v6_reference.v6_bytes(spends=[spend], sapling_outputs=[output, output],
            sapling_anchor=b'\x12' * 32, spend_proofs=[bytes(192)], spend_signatures=[bytes(64)],
            output_proofs=[bytes(192)] * 2, sapling_binding=bytes(64),
            orchard_actions=[action], ironwood_actions=[action])
        # An independently encoded V5 tail has no Ironwood component.
        tx5 = bytes.fromhex('050000800a27a726') + v6_reference.v6_bytes(
            spends=[spend], sapling_outputs=[output, output], sapling_anchor=b'\x12' * 32,
            spend_proofs=[bytes(192)], spend_signatures=[bytes(64)],
            output_proofs=[bytes(192)] * 2, sapling_binding=bytes(64),
            orchard_actions=[action])[8:-1]
        prefix = b'prefix'
        raw = prefix + tx5 + tx
        occurrences = [{'format': 'v5', 'ordinal': 0, 'span': [len(prefix), len(prefix) + len(tx5)]},
                       {'format': 'v6', 'ordinal': 1, 'span': [len(prefix) + len(tx5), len(raw)]}]
        q = {'sourceHex': raw.hex(), 'retained': {'pools': {p: {'count': 7} for p in reference.POOLS}}}
        projected = reference.events(q, {'occurrences': occurrences,
            'resolver': {'rows': [{'coinbase': False}, {'coinbase': False}]}})
        for row in projected:
            for pool in reference.POOLS:
                bundle = row[pool]
                if bundle is None:
                    continue
                for field in bundle['nullifiers'] + bundle['commitments']:
                    self.assertEqual(raw[field[1]:field[2]].hex(), field[3])
                    self.assertEqual(field[2] - field[1], 32)
        self.assertEqual([x[4] for r in projected for x in r['sapling']['commitments']], [7, 8, 9, 10])
        self.assertEqual([x[3] for x in projected[0]['sapling']['commitments']], ['55' * 32] * 2)
        self.assertIsNone(projected[0]['ironwood'])
        self.assertEqual(projected[1]['ironwood']['nullifiers'][0][3], '88' * 32)

    def test_mixed_inventory_and_positions_are_original_fields(self):
        q = request('resolver-mixed-v5-v7-v6')
        result = reference.expected(q, Trees())
        self.assertEqual([r['version'] for r in result['events']], [7, 5, 7, 6])
        self.assertEqual(result['obligations'], [[1, 5], [3, 6]])
        self.assertEqual(result['retained'], q['retained'])
        self.assertEqual(result['scope'], 'contextual')

    def test_action_intervals_freshness_and_capacity(self):
        q = request('resolver-shielded-single')
        result = reference.expected(q, Trees())
        self.assertNotIn('error', result)
        action = result['events'][1]['orchard']
        raw = bytes.fromhex(q['sourceHex'])
        for field in (action['nullifiers'][0], action['commitments'][0]):
            self.assertEqual(raw[field[1]:field[2]].hex(), field[3])
            self.assertEqual(field[2] - field[1], 32)
        self.assertEqual(action['commitments'][0][4], 0)
        nf = action['nullifiers'][0][3]
        self.assertIn([nf, nf], result['pools']['orchard']['nullifiers'])
        duplicate = deepcopy(q)
        duplicate['retained']['pools']['orchard']['nullifiers'] = [[nf, nf]]
        self.assertEqual(reference.expected(duplicate, Trees())['error'], 'duplicate:orchard')
        full = deepcopy(q)
        full['retained']['pools']['orchard']['count'] = 2**32
        self.assertEqual(reference.expected(full, Trees())['error'], 'capacity:orchard')
        self.assertEqual(reference.expected(q, Trees()), result)

    def test_parent_and_anchor_failure_preserve_retained(self):
        q = request('resolver-shielded-single')
        nf = reference.expected(q, Trees())['events'][1]['orchard']['nullifiers'][0][3]
        q['retained']['pools']['orchard']['nullifiers'] = [[nf, nf]]
        q['retained']['pools']['orchard']['anchors'] = []
        self.assertEqual(reference.expected(q, Trees()),
                         {'id': q['id'], 'retained': q['retained'], 'error': 'anchor:orchard', 'native': [],
                          'detail': {'category': 'rule', 'stage': 'inventory', 'pool': 'orchard'}})
        q['retained']['tip'] = 'ff' * 32
        self.assertEqual(reference.expected(q, Trees())['error'], 'parent')

    def test_matched_budgets_and_mode_are_not_rules(self):
        q = request('resolver-shielded-single')
        self.assertIn('pools', reference.expected(q, Trees()))
        q['context']['mode'] = 'other'
        self.assertEqual(reference.expected(q, Trees())['detail'],
                         {'category': 'unsupported', 'stage': 'header'})
        q['budget'], q['resolver']['budget'] = 1, '1'
        self.assertEqual(reference.expected(q, Trees())['detail'],
                         {'category': 'resource', 'stage': 'block', 'ordinal': 0})
        q['countBudget'] = 0
        self.assertEqual(reference.expected(q, Trees())['detail'],
                         {'category': 'resource', 'stage': 'block'})

    def test_failed_observation_checks_all_fields_and_empty_traces(self):
        q = request('resolver-shielded-single')
        q['retained']['pools']['orchard']['anchors'] = []
        observation = {**reference.expected(q, Trees()), 'saplingTrace': [], 'actionTrace': []}
        self.assertTrue(reference.verify_observation(q, observation, Trees(), job=3, transcript=[]))
        changed = deepcopy(observation)
        changed['actionTrace'] = [{'fabricated': True}]
        with self.assertRaises(ValueError):
            reference.verify_observation(q, changed, Trees(), job=3, transcript=[])
        changed = deepcopy(observation)
        changed['retained']['height'] += 1
        with self.assertRaises(ValueError):
            reference.verify_observation(q, changed, Trees(), job=3, transcript=[])
        changed = deepcopy(observation)
        del changed['saplingTrace']
        with self.assertRaises(ValueError):
            reference.verify_observation(q, changed, Trees(), job=3, transcript=[])


if __name__ == '__main__':
    unittest.main()
