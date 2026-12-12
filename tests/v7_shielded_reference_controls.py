"""Literal, cross-owner, framing and inventory controls for the shielded oracle."""
import hashlib
import json
import sys
import unittest
from copy import deepcopy
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v7_shielded_cases as corpus
import v7_shielded_reference as ref


class V7ShieldedReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = {r['id']: r for r in corpus.cases()}

    def observe(self, name):
        return ref.observe(self.rows[name]['request'])

    def test_literal_empty_and_reconstruction(self):
        self.assertEqual(corpus.HEADER, ['2147483655', '2273813280', '933566043', '0'])
        self.assertEqual(bytes.fromhex('0700008020a387875b16a53700000000'),
                         b''.join(int(n).to_bytes(4, 'little') for n in corpus.HEADER))
        self.assertEqual(self.observe('absent'), {
            'start': '0', 'stop': '19',
            'pools': [{'type': str(t), 'variant': None, 'status': 'absent'} for t in (2,3,4)],
            'opaque': [], 'reconstructed': '0700008020a387875b16a53700000000000000'})
        for name in ('all-pools', 'twins', 'distinct', 'output-only', 'unknown-info', 'disabled', 'bounded'):
            request = self.rows[name]['request']
            result = self.observe(name)
            self.assertEqual(result['reconstructed'], request['bytes'][2*int(request['start']):2*int(request['limit'])])

    def test_literal_failures_and_positive_companions(self):
        failures = {'empty-sapling': ('shape','empty'), 'empty-actions': ('shape','empty'),
                    'short-proof': ('shape','proofSize'), 'long-proof': ('shape','proofSize'),
                    'zero-proof': ('shape','proofSize'), 'short-signature': ('auth','truncated'),
                    'trailing-effect': ('effect','trailingBytes'), 'output-anchor': ('auth','truncated'),
                    'zero-extra': ('auth','nonCanonical'), 'empty-info': ('auth','nonCanonical'),
                    'orchard-cross': ('shape','flags'), 'reserved-flags': ('shape','flags'),
                    'effect-anchor': ('effect','trailingBytes'), 'missing-auth': ('pair','missingCounterpart'),
                    'wrong-variant': ('envelope','nonCanonical'),
                    'repeated-count': ('auth','truncated'), 'interleaved': ('auth','truncated'),
                    'delta-only': ('pair','missingCounterpart'), 'short-adjacent': ('effect','truncated'),
                    'nested-noncanonical-count': ('effect','nonCanonical'),
                    'huge-count-32': ('effect','truncated'), 'huge-count-64': ('effect','truncated'),
                    'count-2pow32': ('effect','truncated'),
                    'huge-info-32': ('auth','truncated'), 'huge-info-64': ('auth','truncated'),
                    'info-2pow32': ('auth','truncated'), 'proof-2pow32': ('auth','truncated'),
                    'noncanonical-info': ('auth','nonCanonical'), 'noncanonical-proof-size': ('auth','nonCanonical'),
                    'items-refused': ('effect','resourceRefused')}
        for name, (stage, error) in failures.items():
            with self.subTest(name=name):
                got = self.observe(name)
                self.assertEqual((got['stage'],got['error']), (stage,error))
        for name in ('spend-only','output-only','orchard-one','ironwood-cross','items-exact'):
            self.assertNotIn('error',self.observe(name))

    def test_source_identity_and_fields(self):
        pools = self.observe('all-pools')['pools']
        self.assertEqual([p['balance'] for p in pools], ['-12','23','-34'])
        self.assertEqual([p['effect'][0] for p in pools], ['1','2','3'])
        self.assertEqual([p['auth'][0] for p in pools], ['0','1','2'])
        self.assertEqual([p['delta'][0] for p in pools], ['2','3','4'])
        self.assertEqual([len(p['signatures']) for p in pools], [2,1,2])
        self.assertEqual(pools[0]['spends'][0][1][0][2][:16], '0a2f54799ec3e80d')
        self.assertEqual(pools[0]['spendCount'][2], '02')
        self.assertEqual(pools[0]['outputCount'][2], '03')
        self.assertEqual(pools[0]['signatures'][0]['context'], '0000')
        self.assertEqual(pools[0]['binding']['context'], '')
        self.assertIsNone(self.observe('output-only')['pools'][0]['anchor'])
        self.assertEqual(self.observe('unknown-info')['pools'][0]['signatures'][0]['associatedData'][2], '00fe')
        self.assertIsNone(self.observe('unknown-info')['pools'][0]['signatures'][0]['context'])
        disabled = self.observe('disabled')['pools'][1]
        self.assertFalse(disabled['enableSpends'])
        self.assertEqual([f[2] for f in disabled['actions'][0][1]], [f[2] for f in disabled['actions'][1][1]])
        self.assertEqual(len(disabled['signatures']), 2)
        self.assertEqual([p['balance'] for p in self.observe('signed-extremes')['pools'][:2]], ['-9223372036854775808','9223372036854775807'])

    def test_strict_comparator_and_owner_poison(self):
        result = self.observe('distinct')
        for mutate in ('balance', 'anchor', 'proof', 'signatures', 'effect', 'auth'):
            poison = deepcopy(result)
            poison['pools'][1][mutate], poison['pools'][2][mutate] = poison['pools'][2][mutate], poison['pools'][1][mutate]
            self.assertFalse(ref.compare(result, poison), mutate)
        poison = deepcopy(result)
        poison['pools'][1]['enableSpends'] = 1
        self.assertFalse(ref.compare(result, poison))
        poison = deepcopy(result); poison['opaque'].append([])
        self.assertFalse(ref.compare(result, poison))

    def test_inventory_and_generated_distributions(self):
        rows = list(self.rows.values())
        self.assertEqual(len(corpus.validate_inventory(rows)), len(rows))
        self.assertEqual(corpus.distributions(rows)['actions'], {'1': 6, '2': 6})
        with self.assertRaises(ValueError):
            corpus.validate_inventory(rows[1:])
        poisoned = deepcopy(rows); poisoned[0]['request']['bytes'] += '00'
        with self.assertRaises(ValueError):
            corpus.validate_inventory(poisoned)
        poisoned = deepcopy(rows); poisoned[0]['shape']['bytes'] += 1
        with self.assertRaises(ValueError):
            corpus.validate_inventory(poisoned)
        for row in rows:
            if row['family'] == 'generated':
                self.assertNotIn('error', ref.observe(row['request']))

    def test_expanded_nested_and_pair_controls(self):
        for kind in ('spends','outputs','actions','proof','info'):
            for width in (3,5,9):
                got = self.observe(f'noncanonical-{kind}-{width}')
                self.assertEqual(got['error'], 'nonCanonical', (kind,width))
                self.assertEqual(got['stage'], 'auth' if kind in ('proof','info') else 'effect')
        for n in (252,253):
            result = self.observe(f'spends-{n}')['pools'][0]
            self.assertEqual(len(result['spends']), n)
            self.assertEqual(result['spendCount'][2], 'fc' if n == 252 else 'fdfd00')
            self.assertEqual(result['signatures'][-1]['context'], (n-1).to_bytes(2,'little').hex())
        for name, stage, error in (
                ('missing-spend-proof','auth','truncated'),
                ('missing-spend-signature','auth','truncated'),
                ('surplus-proof','auth','trailingBytes'),
                ('surplus-signature','auth','trailingBytes'),
                ('trailing-auth','auth','trailingBytes'),
                ('short-auth-adjacent','auth','truncated'),
                ('borrowed-count-auth','auth','trailingBytes'),
                ('cross-items-short','effect','resourceRefused'),
                ('payload-budget-short','envelope','resourceRefused')):
            got = self.observe(name)
            self.assertEqual((got['stage'],got['error']), (stage,error), name)
        for name in ('alternate-signers','cross-items-exact','payload-budget-fit',
                     'bounded-corrupt-outside','opaque-with-known'):
            self.assertNotIn('error',self.observe(name),name)
        self.assertEqual([p['balance'] for p in self.observe('swapped-balances')['pools'][1:]], ['-29','19'])
        for typ in (3,4):
            p = self.observe(f'pool-{typ}-unknown-info')['pools'][typ-2]
            self.assertEqual(p['signatures'][0]['sighashVariant'],'128')
            self.assertEqual(p['signatures'][0]['associatedData'][2],'01ff')
        records = self.observe('different-records')['pools'][1]['signatures']
        self.assertEqual([s['info'][2] for s in records], ['01aa','02bbcc'])
        self.assertEqual(self.observe('opaque-with-known')['pools'][1]['status'], 'opaque')

    def test_frozen_boundary_inventory(self):
        old = json.loads(corpus.REQUESTS.read_bytes())
        new = {f'outputs-{n}': 'output-count-boundary' for n in (252, 253)}
        for pool in ('orchard', 'ironwood'):
            for n in (252, 253):
                new[f'{pool}-actions-{n}'] = 'action-count-boundary'
            for n in (27, 28):
                new[f'{pool}-proof-{n}'] = 'proof-length-boundary'
                for delta in ('short', 'long'):
                    new[f'{pool}-proof-{n}-{delta}'] = 'proof-length-neighbor'
            new[f'{pool}-proof-28-wrapped'] = 'proof-length-wrapped'
        for name, family in new.items():
            self.assertEqual(old['requests'].pop(name)['family'], family)
            self.assertEqual(self.rows[name]['family'], family)
        # Reconstitute the actual pre-review inventory, including shapes and all
        # 97 request hashes, rather than accepting a new total in its place.
        previous = (json.dumps(old, sort_keys=True, indent=2) + '\n').encode()
        self.assertEqual(hashlib.sha256(previous).hexdigest(),
                         'e65d3eae2cc9448de583c498945e2327bdb7d2a1e62edea42b831b33ffbbab2d')

    def test_proof_length_transition(self):
        for name, typ, seed in (('orchard', '3', 120), ('ironwood', '4', 180)):
            for n, length, prefix, effect_end, auth_start, stop in (
                    (27, 64064, 'fd40fa', 22165, 22173, 88120),
                    (28, 66336, 'fe20030100', 22985, 22993, 91280)):
                case = f'{name}-proof-{n}'
                obs = self.observe(case)
                raw = self.rows[case]['request']['bytes']
                self.assertEqual((obs['start'], obs['stop'], obs['reconstructed']), ('0', str(stop), raw))
                self.assertEqual(len(raw), 2 * stop)
                pool, = [p for p in obs['pools'] if p['status'] == 'projected']
                self.assertEqual((pool['type'], pool['variant'], pool['delta']), (typ, '0', None))
                self.assertEqual(pool['effect'], ['0', ['18', str(effect_end)], ['20','23'], ['23', str(effect_end)]])
                self.assertEqual(pool['auth'], ['0', [str(effect_end+1), str(stop)],
                                                [str(effect_end+3), str(auth_start)], [str(auth_start), str(stop)]])
                start = auth_start + 32 + len(prefix)//2
                end = start + length
                self.assertEqual(pool['proofSize'], [str(auth_start+32), str(start), prefix])
                proof = bytes((seed + 37*j + j//251) % 256 for j in range(length)).hex()
                self.assertEqual(pool['proof'], [str(start), str(end), proof])
                self.assertEqual(raw[2*start:2*end], proof)
                self.assertEqual((len(pool['actions']), len(pool['signatures'])), (n, n))
                for i, site in enumerate([*pool['signatures'], pool['binding']]):
                    a = end + 66*i
                    self.assertEqual(site['record'], [str(a), str(a+66)])
                    self.assertEqual(site['signature'], [str(a+2), str(a+66), raw[2*(a+2):2*(a+66)]])
                    self.assertEqual((site['type'], site['variant']), (typ, '0'))
                    if i < n:
                        self.assertEqual((site['role'], site['index'], site['context']),
                                         ('action', str(i), i.to_bytes(2, 'little').hex()))
                        self.assertEqual(site['proof'], [str(start), str(end)])
                        self.assertEqual(site['effect'], pool['actions'][i][0])
                    else:
                        self.assertEqual((site['role'], site['index'], site['proof'], site['context']),
                                         ('binding', None, None, ''))
                        self.assertEqual(a+66, stop)
                for suffix, size in [('short', length-1), ('long', length+1)] + ([('wrapped', 800)] if n == 28 else []):
                    bad = f'{case}-{suffix}'
                    self.assertEqual(self.observe(bad), {'pool': typ, 'stage': 'shape', 'error': 'proofSize'})
                    altered = bytes.fromhex(self.rows[bad]['request']['bytes'])
                    # Even the 800-byte wrapped proof is complete, including
                    # every signature. Only its outer auth length shrinks to CS3.
                    p = auth_start + 32 - (2 if suffix == 'wrapped' else 0)
                    cs = b'\xfd' + size.to_bytes(2, 'little') if size < 65536 else b'\xfe' + size.to_bytes(4, 'little')
                    self.assertEqual(altered[p:p+len(cs)], cs)
                    self.assertEqual(altered[p+len(cs)+size:], bytes.fromhex(raw[2*end:]))

    def test_output_action_count_transition(self):
        for n, prefix, length, proof_cs in ((252, 'fc', 575264, 'fe20c70800'),
                                            (253, 'fdfd00', 577536, 'fe00d00800')):
            case = f'outputs-{n}'
            obs = self.observe(case)
            s = obs['pools'][0]
            self.assertEqual(s['outputCount'][2], prefix)
            self.assertEqual((s['spends'], s['anchor'], len(s['outputs']), len(s['outputProofs'])), ([], None, n, n))
            self.assertEqual(s['outputProofs'][-1][1], s['binding']['record'][0])
            self.assertEqual(obs['reconstructed'], self.rows[case]['request']['bytes'])
            for name, typ in (('orchard', '3'), ('ironwood', '4')):
                case = f'{name}-actions-{n}'
                obs = self.observe(case)
                p, = [p for p in obs['pools'] if p['status'] == 'projected']
                self.assertEqual((p['type'], p['variant'], p['actionCount'][2]), (typ, '0', prefix))
                self.assertEqual((len(p['actions']), len(p['signatures'])), (n, n))
                self.assertEqual((p['proofSize'][2], len(p['proof'][2])//2), (proof_cs, length))
                self.assertEqual(p['signatures'][-1]['context'], (n-1).to_bytes(2, 'little').hex())
                self.assertEqual(p['signatures'][-1]['record'][1], p['binding']['record'][0])
                self.assertEqual(p['binding']['record'][1], obs['stop'])
                self.assertEqual(obs['reconstructed'], self.rows[case]['request']['bytes'])

    def test_encoding_uses_materialized_fields(self):
        p = deepcopy(self.observe('spend-only')['pools'][0])
        effect, auth = ref.encode_payloads(p)
        p['spends'][0][1][0][2] = 'ff' * 32
        modified, same_auth = ref.encode_payloads(p)
        self.assertNotEqual(effect, modified)
        self.assertEqual(auth, same_auth)
        p['signatures'][0]['info'][2] = '01abcd'
        _, changed_auth = ref.encode_payloads(p)
        self.assertNotEqual(auth, changed_auth)
        self.assertIn(bytes.fromhex('0301abcd'), changed_auth)
        p['signatures'][0]['effect'] = ['0','0']
        with self.assertRaises(ValueError):
            ref.encode_payloads(p)

    def test_compact_boundaries_and_opaque(self):
        for n in (252,253,65535,65536):
            result = self.observe(f'info-{n}')
            signature = result['pools'][0]['signatures'][0]
            self.assertEqual(len(signature['info'][2]),2*n)
            self.assertEqual(signature['length'][2], {252:'fc',253:'fdfd00',65535:'fdffff',65536:'fe00000100'}[n])
        opaque = self.observe('unknown-variant')
        self.assertEqual(opaque['pools'][1], {'type':'3','variant':'9','status':'opaque'})
        self.assertEqual([x[0] for x in opaque['opaque']], ['delta','effect','auth'])


if __name__ == '__main__':
    unittest.main()
