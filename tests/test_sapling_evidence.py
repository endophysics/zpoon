import copy
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from hashlib import sha256

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_reference as ref
from historical_v5_bytes import _strict_equal

class SaplingEvidenceTests(unittest.TestCase):
    def test_jubjub_group_and_encoding(self):
        g = ref.VALUE_BASE
        self.assertEqual(ref.point(bytes.fromhex(ref.encode(g)), non_small=True), g)
        self.assertEqual(ref.add(g, ref.scale(g, -1)), ref.IDENTITY)
        self.assertEqual(ref.scale(g, ref.R), ref.IDENTITY)
        with self.assertRaises(ref.ReferenceError):
            ref.point(bytes.fromhex(ref.encode(ref.IDENTITY)), non_small=True)
        with self.assertRaises(ref.ReferenceError):
            ref.point((ref.Q).to_bytes(32, 'little'))
        with self.assertRaises(ref.ReferenceError):
            ref.point(((1 << 255) | 1).to_bytes(32, 'little'))

    def test_explicit_input_layout_and_boundaries(self):
        g = bytes.fromhex(ref.encode(ref.VALUE_BASE))
        a = (ref.Q - 1).to_bytes(32, 'little')
        n = ((3 << 254) | 17).to_bytes(32, 'little')
        spend = ref.spend_inputs(g, g, a, n)
        self.assertEqual(len(spend), 7)
        self.assertEqual(spend[-2:], [ref.le32(17), ref.le32(3)])
        self.assertEqual(len(ref.output_inputs(g, a, g)), 5)
        with self.assertRaises(ref.ReferenceError):
            ref.spend_inputs(g, g, ref.Q.to_bytes(32, 'little'), n)
        with self.assertRaises(ref.ReferenceError):
            ref.output_inputs(g, ref.Q.to_bytes(32, 'little'), g)
        for high in (1, 2):
            self.assertEqual(ref.spend_inputs(g, g, a, (high << 254).to_bytes(32, 'little'))[-1], ref.le32(high))

    def test_binding_signs_and_multiplicity(self):
        g = ref.VALUE_BASE
        self.assertEqual(ref.binding_key([g], [g], 0), ref.encode(ref.IDENTITY))
        self.assertEqual(ref.binding_key([g, g], [g], 0), ref.encode(g))
        self.assertEqual(ref.binding_key([g], [], 1), ref.encode(ref.IDENTITY))
        self.assertNotEqual(ref.binding_key([g], [g], 1), ref.binding_key([g], [], 1))
        self.assertNotEqual(ref.binding_key([g], [], -1), ref.binding_key([g], [], 1))

    def test_strict_receipt_inventory_and_coupled_mutation(self):
        obs = {'spends': [{'proof': 'a'}], 'outputs': [{'proof': 'b'}], 'sighash': 'original'}
        job = {'kind': 6, 'txIndex': 1, 'height': 9, 'previousOutputs': []}
        bundle = ref.BundleExpectation(job, obs, {})
        row = {'job': job.copy(), 'ok': True, 'code': 'ok', 'proofs': 2, 'spendSignatures': 1,
               'bindingSignatures': 1, 'saplingAuthorization': copy.deepcopy(obs)}
        ref.match_receipts([bundle], [row])
        for bad in ([], [row, row]):
            with self.assertRaises(ValueError):
                ref.match_receipts([bundle], bad)
        for mutate in ('sighash', 'proof', 'context'):
            bad = copy.deepcopy(row)
            if mutate == 'sighash': bad['saplingAuthorization']['sighash'] = 'other'
            if mutate == 'proof': bad['saplingAuthorization']['outputs'][0]['proof'] = 'a'
            if mutate == 'context': bad['job']['previousOutputs'] = [{'value': 0}]
            with self.assertRaises(ValueError):
                ref.match_receipts([bundle], [bad])
        bad = copy.deepcopy(row)
        bad['saplingAuthorization']['spends'][0]['proof'] = 'changed'
        self.assertNotEqual(obs, bad['saplingAuthorization'])
        with self.assertRaises(ValueError):
            ref.match_receipts([bundle], [bad])

    def test_bundle_shapes_and_cross_transaction_substitution(self):
        def bundle(index, outputs):
            return ref.BundleExpectation({'kind': 6, 'txIndex': index}, {'spends': [], 'outputs': outputs}, {})
        a, b = bundle(0, [{'proof': 'x'}]), bundle(1, [{'proof': 'y'}])
        def row(x):
            return {'job': x.job, 'ok': True, 'code': 'ok', 'proofs': 1, 'spendSignatures': 0,
                    'bindingSignatures': 1, 'saplingAuthorization': copy.deepcopy(x.observation)}
        rows = [row(a), row(b)]
        ref.match_receipts([a, b], rows)
        rows[1]['saplingAuthorization'] = copy.deepcopy(rows[0]['saplingAuthorization'])
        with self.assertRaises(ValueError): ref.match_receipts([a, b], rows)
        with self.assertRaises(ValueError): ref.match_receipts([a, b], list(reversed(rows)))
        with self.assertRaises(ValueError): ref.match_receipts([a], [dict(row(a), bindingSignatures=0)])

    def test_independent_statement_clauses_and_domains(self):
        from sapling_relation_reference import spend_clauses, output_clauses
        class Ops:
            note = staticmethod(lambda gd, pk, v, r: ('note', gd, pk, v, r))
            output_note = note
            extract = staticmethod(lambda cm: ('extract', cm))
            path = staticmethod(lambda cm, pos, path, anchor: anchor == (cm, pos, tuple(path)))
            value_commit = staticmethod(lambda v, r: ('value', v, r))
            non_small = staticmethod(lambda p: p != 0)
            nk = staticmethod(lambda n: ('nk', n))
            mix = staticmethod(lambda cm, pos: ('mix', cm, pos))
            nullifier = staticmethod(lambda nk, mix: ('nf', nk, mix))
            randomize = staticmethod(lambda ak, alpha: ('rk', ak, alpha))
            ivk = staticmethod(lambda ak, nk: ('ivk', ak, nk))
            transmission = staticmethod(lambda gd, ivk: ('pk', gd, ivk))
            ephemeral = staticmethod(lambda gd, esk: ('epk', gd, esk))
        o = Ops()
        w = dict(gd=3, ak=4, nsk=5, position=6, value=7, rcm=8, rcv=9, alpha=10, path=[ref.Q + 1] * 32)
        w['pkd'] = o.transmission(w['gd'], o.ivk(w['ak'], o.nk(w['nsk'])))
        w['cm'] = o.note(w['gd'], w['pkd'], w['value'], w['rcm'])
        p = dict(anchor=(o.extract(w['cm']), w['position'], tuple(w['path'])),
                 cv=o.value_commit(w['value'], w['rcv']), rk=o.randomize(w['ak'], w['alpha']),
                 nullifier=o.nullifier(o.nk(w['nsk']), o.mix(w['cm'], w['position'])))
        self.assertTrue(all(spend_clauses(p, w, o).values()))
        for field, clause in (('anchor', 'path'), ('cv', 'value'), ('rk', 'authority'), ('nullifier', 'nullifier')):
            bad = p | {field: None}
            failures = [k for k, v in spend_clauses(bad, w, o).items() if not v]
            self.assertEqual(failures, [clause])
        bad = w | {'cm': None}
        self.assertFalse(spend_clauses(p, bad, o)['note'])
        zero = w | {'value': 0}
        self.assertTrue(spend_clauses(p, zero, o)['path'])
        self.assertFalse(spend_clauses(p, zero, o)['value'])
        with self.assertRaises(ValueError): spend_clauses(p, w | {'nsk': 1 << 252}, o)
        out = dict(gd=3, pkd_bytes=bytes([255]) * 32, value=(1 << 64)-1, rcm=ref.R, rcv=3, esk=4)
        pub = dict(cmu=o.extract(o.output_note(out['gd'], out['pkd_bytes'], out['value'], out['rcm'])),
                   cv=o.value_commit(out['value'], out['rcv']), epk=o.ephemeral(out['gd'], out['esk']))
        self.assertTrue(all(output_clauses(pub, out, o).values()))
        for field, clause in (('cmu', 'note'), ('cv', 'value'), ('epk', 'ephemeral')):
            self.assertEqual([k for k, v in output_clauses(pub | {field: None}, out, o).items() if not v], [clause])
        with self.assertRaises(ValueError): output_clauses(pub, out | {'value': 1 << 64}, o)


    def test_evidence_inventory_and_failure_stage(self):
        import sapling_evidence as evidence
        cases = [{'id': key, 'receiptLevel': value, 'executions': 1} for key, value in evidence._CASE_LEVELS.items()]
        evidence._inventory(cases)
        for bad in (cases[:-1], cases + [cases[0]], cases[:-1] + [dict(cases[-1], receiptLevel='genuine-native-accepted')]):
            with self.assertRaises(ValueError): evidence._inventory(bad)
        for index in range(len(cases)):
            with self.assertRaises(ValueError): evidence._inventory(cases[:index] + cases[index + 1:])
            with self.assertRaises(ValueError): evidence._inventory(cases + [cases[index]])
            forged = copy.deepcopy(cases)
            forged[index]['receiptLevel'] = 'structural-only'
            with self.assertRaises(ValueError): evidence._inventory(forged)
            forged = copy.deepcopy(cases)
            forged[index]['executions'] = 0
            with self.assertRaises(ValueError): evidence._inventory(forged)
        b = ref.BundleExpectation({'kind': 6, 'txIndex': 1}, {'spends': [{}], 'outputs': []}, {})
        row = {'job': b.job, 'ok': False, 'code': 'sapling', 'proofs': 0, 'spendSignatures': 0,
               'bindingSignatures': 0, 'saplingFailure': 'batch'}
        ref.match_receipts([b], [row], failed_tx=1)
        with self.assertRaises(ValueError): ref.match_receipts([b], [dict(row, saplingFailure='queue')], failed_tx=1)
        with self.assertRaises(ValueError): ref.match_receipts([b], [dict(row, saplingAuthorization={})], failed_tx=1)

    def test_multi_item_swaps_and_omissions(self):
        points = [bytes.fromhex(ref.encode(ref.scale(ref.VALUE_BASE, i))) for i in range(1, 5)]
        anchor = (7).to_bytes(32, 'little')
        spends = [{'proof': str(i), 'signature': str(i + 10),
                   'inputs': ref.spend_inputs(points[i], points[i + 1], anchor, (i << 254).to_bytes(32, 'little'))}
                  for i in range(2)]
        outputs = [{'proof': str(i + 20), 'inputs': ref.output_inputs(points[i], anchor, points[i + 2])}
                   for i in range(2)]
        observation = {'spends': spends, 'outputs': outputs, 'bindingKey': 'key-one', 'sighash': 'msg-one',
                       'spendKeySha256': ref.SPEND_KEY_SHA256, 'outputKeySha256': ref.OUTPUT_KEY_SHA256}
        bundle = ref.BundleExpectation({'kind': 6, 'txIndex': 1}, observation, {})
        row = {'job': bundle.job, 'ok': True, 'code': 'ok', 'proofs': 4, 'spendSignatures': 2,
               'bindingSignatures': 1, 'saplingAuthorization': copy.deepcopy(observation)}
        ref.match_receipts([bundle], [row])
        for mutation in ('proof', 'signature', 'instance', 'drop', 'key', 'message', 'role'):
            bad = copy.deepcopy(row)
            obs = bad['saplingAuthorization']
            if mutation == 'proof': obs['spends'][1]['proof'] = obs['spends'][0]['proof']
            if mutation == 'signature': obs['spends'][1]['signature'] = obs['spends'][0]['signature']
            if mutation == 'instance': obs['outputs'][1]['inputs'] = obs['outputs'][0]['inputs']
            if mutation == 'drop': obs['outputs'].pop()
            if mutation == 'key': obs['bindingKey'] = 'key-two'
            if mutation == 'message': obs['sighash'] = 'msg-two'
            if mutation == 'role': obs['spendKeySha256'], obs['outputKeySha256'] = obs['outputKeySha256'], obs['spendKeySha256']
            with self.assertRaises(ValueError, msg=mutation): ref.match_receipts([bundle], [bad])

    def test_retained_input_identity_rejects_stale_and_substituted(self):
        from observations import identity
        from orchard_action_evidence import _retained_raw
        with TemporaryDirectory() as work:
            root = Path(work)
            corpus = root / 'corpus'
            runtime = root / 'runtime'
            (corpus / 'blocks').mkdir(parents=True)
            (runtime / 'inputs/corpus/blocks').mkdir(parents=True)
            original = corpus / 'blocks/one.raw'
            retained = runtime / 'inputs/corpus/blocks/one.raw'
            original.write_bytes(b'original')
            retained.write_bytes(b'original')
            entry = {'path': 'blocks/one.raw', 'rawSha256': sha256(b'original').hexdigest()}
            path = 'inputs/corpus/blocks/one.raw'
            inventory = {path: {**identity(retained), 'path': path}}
            stage = SimpleNamespace(corpus=corpus, runtime=runtime)
            self.assertEqual(_retained_raw(stage, entry, 'test', inventory)[0], b'original')
            with self.assertRaises(ValueError): _retained_raw(stage, entry, 'test', {})
            altered = copy.deepcopy(inventory)
            altered[path]['sha256'] = '00' * 32
            with self.assertRaises(ValueError): _retained_raw(stage, entry, 'test', altered)
            retained.write_bytes(b'stale-copy')
            with self.assertRaises(ValueError): _retained_raw(stage, entry, 'test', inventory)
            retained.write_bytes(b'original')
            original.write_bytes(b'stale-original')
            with self.assertRaises(ValueError): _retained_raw(stage, entry, 'test', inventory)

if __name__ == '__main__':
    unittest.main()
