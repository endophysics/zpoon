"""Challenge the independent observer before comparing any candidate output."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import fees_cases as cases
import fees_reference as ref
import fees_transparent as boundary
from observations import canonical_hash


class ReferenceControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        rows = cases.cases()
        cases.validate_inventory(rows)
        cls.rows = {r['id']: r for r in rows}
        cls.ordered = rows
        cls.start, cls.batch = boundary.sequence(rows)
        cls.queries = boundary.queries(rows)
        cls.projected = [boundary.oracle.observe(q) for q in cls.queries]
        cls.replies = [row['expected'] for row in rows]
        cls.frozen = {r['id']: r['expectedHash'] for r in json.loads(cases.FIXTURE.read_bytes())['requests']}

    def observe(self, name, observer=ref.observe):
        return observer(self.rows[name]['request'])

    def test_transparent_sequence(self):
        observations = boundary.check(self.ordered, self.queries, self.projected, self.replies)
        self.assertEqual([o['outcome'] for o in observations],
                         ['transparent'] * len(boundary.SHAPES) + ['conditional-accounting'])
        for missing in [set(boundary.SHAPES), *({name} for name in boundary.SHAPES)]:
            with self.subTest(missing=missing), self.assertRaisesRegex(ValueError, 'missing or reordered'):
                boundary.queries([row for row in self.ordered if row['id'] not in missing])
        without = [r for r in self.ordered if r['id'] != boundary.HEALTHY]
        reordered = without[:self.start] + [self.batch[-1]] + without[self.start:]
        for rows in (without, reordered):
            with self.assertRaisesRegex(ValueError, 'missing adjacent healthy'):
                boundary.queries(rows)

    def test_transparent_projection(self):
        source = self.rows['bound-transparent-unresolved']['request']['transactions'][1]['source']
        self.assertEqual(ref.declared(source)['effects'][0], '')
        for replacement in (source, dict(self.queries[0], start='1'), self.queries[1]):
            changed = [dict(self.queries[0], **replacement), *self.queries[1:]]
            with self.assertRaisesRegex(ValueError, 'different transparent source window'):
                boundary.check(self.ordered, changed, self.projected, self.replies)
        for replacement in (self.projected[1], {'stage': 'effect', 'error': 'resourceRefused'},
                            {'stage': 'auth', 'error': 'nonCanonical'}):
            with self.assertRaisesRegex(ValueError, 'incorrect transparent projection'):
                boundary.check(self.ordered, self.queries, [replacement, *self.projected[1:]], self.replies)

    def test_transparent_refusal_and_recovery(self):
        altered = self.replies.copy()
        for stage in ('framing', 'direction', 'funding', 'transport', 'shielded', 'balance'):
            altered[self.start] = {'error': stage}
            with self.assertRaisesRegex(ValueError, 'expected transparent refusal'):
                boundary.check(self.ordered, self.queries, self.projected, altered)
        end = self.start + len(boundary.SHAPES)
        altered = self.replies.copy()
        altered[end] = dict(altered[end], childReserve='114')
        with self.assertRaisesRegex(ValueError, 'wrong healthy fee continuation'):
            boundary.check(self.ordered, self.queries, self.projected, altered)

    def test_present_zero_bundle(self):
        for pool, disabled in (('orchard', 0), ('ironwood', 0), ('ironwood', 4)):
            index = 1 if pool == 'orchard' else 2
            buffers = []
            for flag in (disabled, disabled + 2):
                name = f'{pool}-zero-flags-{flag}'
                cursor = self.rows[name]['request']['transactions'][1]['source']
                buffers.append(bytes.fromhex(cursor['bytes']))
                projection = ref.shielded.observe({**cursor, 'budget': cases.shielded.BUDGET})
                target, other = (projection['pools'][i] for i in (index, 3 - index))
                self.assertEqual((target['status'], target['delta'], target['balance'],
                                  len(target['actions']), int(target['flags'][2], 16)),
                                 ('projected', None, '0', 1, flag))
                self.assertEqual((other['balance'], other['enableSpends'], other['enableOutputs']),
                                 ('1', True, True))
                reply = self.observe(name)
                if flag == disabled:
                    self.assertEqual(reply, {'error': 'direction'})
                else:
                    self.assertEqual(reply['scope'], 'conditional-accounting')
            self.assertEqual(sum(a != b for a, b in zip(*buffers, strict=True)), 1)

    def test_legacy_modes(self):
        for v in (5, 6):
            self.assertEqual(self.observe(f'v{v}-cb-no-spends')['scope'], 'conditional-accounting')
            self.assertEqual(self.observe(f'v{v}-cb-sapling-output'), {'error': 'zip219'})
            self.assertEqual(self.observe(f'legacy-v{v}-sapling-output')['scope'], 'legacy-observation')
            self.assertEqual(self.observe(f'legacy-v{v}-sapling-spend'), {'error': 'previous'})
            self.assertEqual(self.observe(f'v{v}-cb-sapling-spend'), {'error': 'previous'})
            for pool in (('orchard',) if v == 5 else ('orchard', 'ironwood')):
                self.assertEqual(self.observe(f'v{v}-cb-{pool}-2')['childReserve'], '112')
                self.assertEqual(self.observe(f'v{v}-cb-{pool}-3'), {'error': 'previous'})

    def test_transport_boundaries(self):
        for name, row in self.rows.items():
            if row['family'] == 'nested-transport':
                self.assertEqual(self.observe(name), {'error': 'transport'}, name)
        for text, bits, signed in (('4294967295', 32, False), ('18446744073709551615', 64, False),
                                   ('-9223372036854775808', 64, True), ('9223372036854775807', 64, True)):
            ref._number(text, signed, bits)
            with self.assertRaises(ref.Invalid):
                ref._number(str(int(text) + (-1 if text.startswith('-') else 1)), signed, bits)
        for bad in ('-0', '00', '+1', '1.0', ' 0', '', True, 0, None):
            with self.assertRaises(ref.Invalid):
                ref._number(bad, signed=True)

    def test_funding_priority(self):
        for name in ('over', 'negative'):
            self.assertEqual(self.observe('funding-expected-' + name), {'error': 'funding'})
        for name in ('bound-reserve-one-over', 'bound-excess-reserve', 'reserve-before-funding'):
            self.assertEqual(self.observe(name), {'error': 'reserve'})
        self.assertEqual(self.observe('bound-reserve-exact')['childReserve'], str(ref.MAX_MONEY))

    def fault(self, before, after, control, witnesses, wrong):
        # Compile just the independent Python reader, with one controlled edit.
        text = Path(ref.__file__).read_text()
        self.assertEqual(text.count(before), 1)
        namespace = {}
        exec(compile(text.replace(before, after), ref.__file__, 'exec'), namespace)
        changed = namespace['observe']
        positive = self.observe(control, changed)
        self.assertEqual(positive['scope'], 'conditional-accounting')
        self.assertEqual(canonical_hash(positive), self.frozen[control])
        for name in witnesses:
            reply = self.observe(name, changed)
            self.assertEqual(reply.get('scope') or reply.get('error'), wrong, name)
            self.assertNotEqual(canonical_hash(reply), self.frozen[name], name)

    def test_dropped_no_spends(self):
        self.fault(' or (cb and _coinbase_spends(view, version))', '', 'v6-cb-ironwood-2',
                   ('v6-cb-ironwood-3', 'v6-cb-orchard-3', 'v5-cb-orchard-3',
                    'v5-cb-sapling-spend', 'v6-cb-sapling-spend'), 'conditional-accounting')

    def test_relaxed_nested_objects(self):
        self.fault('value.keys() != keys', 'not keys <= value.keys()', 'bound-witness-a',
                   ('transport-extra-cuts', 'transport-extra-funding', 'transport-extra-occurrence',
                    'transport-extra-previous'), 'conditional-accounting')

    def test_conflated_funding_stage(self):
        self.fault('account = _reserve(fees, voluntary, parent, additional, scheduled)',
                   "account = accounting([fees], [voluntary], parent, additional, scheduled, "
                   "sum(int(v) for _, v in funding['deposits']))", 'bound-witness-a',
                   ('funding-expected-over', 'funding-expected-negative'), 'reserve')


if __name__ == '__main__':
    unittest.main()
