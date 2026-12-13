import copy
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_context as context
import sapling_balance_reference as balance
from sapling_omissions import compare
from sapling_reference import BundleExpectation
from utxo_provenance_reference import Block, Transaction, NULL
from qualification import QualificationError

class SaplingContextControls(unittest.TestCase):
    def test_context_variants(self):
        previous = [{'value': 12, 'scriptPubKey': '51'}, {'value': 35, 'scriptPubKey': '52'}]
        variants = context._variants(previous, 100)
        self.assertEqual(variants, {'amount': [{'value': 13, 'scriptPubKey': '51'}, previous[1]],
                                    'script': [{'value': 12, 'scriptPubKey': '52'}, previous[1]],
                                    'swap': previous[::-1], 'duplicate': [previous[0], previous[0]]})
        self.assertEqual(previous[0]['value'], 12)
        with self.assertRaises(QualificationError): context._variants([previous[0], previous[0]], 100)

    def test_generated_manifest(self):
        with TemporaryDirectory() as work:
            directory = Path(work)
            (directory / 'blocks').mkdir()
            raw = b'fixture'
            (directory / 'blocks/0000000429.raw').write_bytes(raw)
            manifest = {'schemaVersion': 1, 'parentHeight': 428, 'blocks': [{'height': 429,
                        'file': 'blocks/0000000429.raw', 'rawSha256': sha256(raw).hexdigest()}]}
            (directory / 'context.json').write_text(json.dumps(manifest))
            self.assertEqual(context._generated(directory)[0], raw)
            manifest['blocks'][0]['rawSha256'] = '00' * 32
            (directory / 'context.json').write_text(json.dumps(manifest))
            with self.assertRaises(QualificationError): context._generated(directory)

    def test_poison_matrix(self):
        observation = {'bindingKey': '11' * 32, 'sighash': '22' * 32, 'bindingSignature': '33' * 64,
                       'spendKeySha256': '44' * 32, 'outputKeySha256': '55' * 32,
                       'balance': 3, 'anchor': 'dd' * 32, 'queued': True, 'validated': True,
                       'spends': [{'proof': '66' * 192, 'signature': '77' * 64, 'inputs': ['88' * 32] * 7,
                                   'nullifier': 'aa' * 32, 'rk': 'bb' * 32}],
                       'outputs': [{'proof': '99' * 192, 'inputs': ['aa' * 32] * 5, 'cmu': 'ff' * 32},
                                   {'proof': 'bb' * 192, 'inputs': ['cc' * 32] * 5, 'cmu': 'ee' * 32}]}
        receipts = [{'job': {'kind': 6, 'txIndex': 2}, 'ok': True, 'proofs': 3,
                     'spendSignatures': 1, 'bindingSignatures': 1, 'saplingAuthorization': observation}]
        baseline = copy.deepcopy(receipts)
        poisoned = context._poisons(receipts, 2)
        self.assertEqual(set(poisoned), set(context._POISONS))
        self.assertEqual(receipts, baseline)
        for rows in poisoned.values():
            self.assertNotEqual(rows, baseline)
            self.assertEqual([x['job'] for x in rows], [x['job'] for x in baseline])
            self.assertEqual(rows[0]['proofs'], 3)
        with self.assertRaises(QualificationError): context._poisons(receipts, 1)

    def test_inventory(self):
        cases = [{'id': identifier, 'executions': 1} for identifier in context.CASE_IDS]
        context._inventory(cases)
        for changed in (cases[:-1], cases + [cases[0]], [dict(x, executions=0) for x in cases]):
            with self.assertRaises(QualificationError): context._inventory(changed)
        for index in range(len(cases)):
            with self.assertRaises(QualificationError): context._inventory(cases[:index] + cases[index + 1:])
            with self.assertRaises(QualificationError): context._inventory(cases + [cases[index]])

    def test_installed_inventory(self):
        # Model only. Two different occurrences share an opening, commitment
        # and balance. The third bundle is present at zero; the fourth is absent.
        txs = tuple(Transaction(str(i), 5, 'v5', (NULL,) if i == 0 else (), (), (i * 20, i * 20 + 20))
                    for i in range(4))
        block = Block('child', 'parent', 'model', txs)
        bundles, receipts, fixtures = [], [], []
        for i, value in enumerate((5, 5, 0)):
            cv = balance.encode(balance.commitment(value, 12))
            job = {**block.record(1), 'kind': 6, 'txIndex': i, 'previousOutputs': []}
            observation = {'format': 5, 'balance': -value, 'spends': [], 'outputs': [{'cv': cv}],
                           'bindingKey': balance.encode(balance.scale(balance.H, -12))}
            spans = {'transaction': list(txs[i].interval), 'balance': [i * 20 + 4, i * 20 + 12]}
            bundles.append(BundleExpectation(job, observation, spans))
            receipts.append({'job': job, 'ok': True, 'code': 'ok', 'proofs': 1, 'spendSignatures': 0,
                             'bindingSignatures': 1, 'saplingAuthorization': observation})
            fixtures.append((i, 'model', {'spends': [], 'outputs': [[value, (12).to_bytes(32, 'little').hex(), cv]]}))
        inv = balance.inventory(block, 1, bundles, receipts, fixtures)
        self.assertEqual([x['bundle']['net'] if x['bundle'] else None for x in inv['transactions']],
                         [-5, -5, 0, None])
        self.assertEqual(inv['blockNet'], -10)
        before = {'height': 0, 'tip': 'parent', 'saplingValueBalance': 14}
        after = {'height': 1, 'tip': 'child', 'saplingValueBalance': 24}
        self.assertEqual(balance.installation(inv, before, after, 'model'), {'before': 14, 'after': 24})
        with self.assertRaisesRegex(QualificationError, 'Sapling installed delta'):
            balance.installation(inv, before, dict(after, saplingValueBalance=19), 'model')
        with self.assertRaisesRegex(QualificationError, 'opening occurrence inventory'):
            balance.inventory(block, 1, bundles, receipts, fixtures[:-1])
        v4 = Block('child', 'parent', 'model', (*txs[:2], Transaction('2', 4, 'v4', (), (), txs[2].interval), txs[3]))
        with self.assertRaisesRegex(QualificationError, 'requires modern bundles'):
            balance.inventory(v4, 1, bundles, receipts, fixtures)
        expected = [{'cases': [], 'families': {}}, {'cases': [{'installation': inv}], 'families': {}}]
        for target, source in ((1, 0), (2, 3)):
            # Keep the outer cases, total and ordinals consistent with the bad submission.
            reports = copy.deepcopy(expected)
            cases = reports[1]['cases']
            sites = cases[0]['installation']['transactions']
            sites[target]['bundle'] = sites[source]['bundle']
            with self.assertRaisesRegex(QualificationError, 'installation.transactions'):
                compare(reports, expected, cases, {}, [], {})

    def test_checked_monetary_retention(self):
        tip, child = '11' * 32, '22' * 32
        profile = {'profileId': 'model', 'profileSha256': '33' * 32}
        initial = {'height': 0, 'tip': tip, 'saplingValueBalance': 100, **profile}
        stage = SimpleNamespace(states={0: initial}, manifest=profile, transitions={0: [None] * 5 + [{}]})
        parent = context._monetary_view(stage, 0, 'model')
        genesis = {'initialization': {}, 'installed': parent, 'modern': {}}
        frame = {'request': {'sourceHex': '00'}, 'receivedAt': 1, 'finalize': {'receipts': []}}
        attempts = [(1, ('provider', 'bad'), frame), (1, 'ok', frame)]
        common = {'provider': 'lean-staged', 'request': frame['request'], 'receivedAt': 1, 'before': parent, 'modern': {}}
        refusal = {**common, 'kind': 'provider', 'code': 'bad', 'status': 'refused', 'retained': True, 'installed': parent}
        accepted = {**common, 'status': 'ok', 'preparedJobs': [],
                    'installed': {**parent, 'height': 1, 'tip': child, 'saplingValueBalance': 96}}
        scope = {'height': 1, 'parentHash': tip, 'blockHash': child, 'rawSha256': sha256(b'\x00').hexdigest()}
        inventories = {1: {'scope': scope, 'blockNet': 4}}
        with TemporaryDirectory() as work:
            path = Path(work) / 'history.jsonl'

            def check(rejected, healthy):
                path.write_text(''.join(json.dumps(row) + '\n' for row in (genesis, rejected, healthy)))
                return context.check_history(stage, attempts, 'model', path, inventories)[1]

            self.assertEqual(check(refusal, accepted), {1: {'before': 100, 'after': 96}})
            with self.assertRaisesRegex(QualificationError, 'retained-saplingValueBalance'):
                check(dict(refusal, installed=dict(parent, saplingValueBalance=99)), accepted)
            for key in ('before', 'installed'):
                state = dict(accepted[key])
                del state['saplingValueBalance']
                with self.assertRaisesRegex(QualificationError, 'missing or untyped'):
                    check(refusal, {**accepted, key: state})
            for wrong in (100, 104, 97):
                with self.assertRaisesRegex(QualificationError, 'Sapling installed delta'):
                    check(refusal, dict(accepted, installed=dict(accepted['installed'], saplingValueBalance=wrong)))

    def test_exact_trace_scope_and_reply(self):
        from unittest.mock import patch
        node = {'stage': 'v6Signature', 'personalization': 'aa' * 16, 'input': 'ab', 'digest': 'cc' * 32, 'children': []}
        signing = {'target': 'shielded', 'inputIndex': None, 'hashType': None, 'previousOutputs': []}
        bundle = SimpleNamespace(job={'txIndex': 1, 'previousOutputs': []}, observation={'format': 6, 'sighash': node['digest']})
        source = SimpleNamespace(raw=b'block', transactions=[None, SimpleNamespace(interval=(2, 4))])
        request = {'job': 71, 'occurrence': 1, 'index': 0, 'request': 3, 'version': 6,
                   'stage': node['stage'], 'personalization': node['personalization'], 'input': node['input']}
        trace = [{'requests': [request], 'replies': [{**request, 'digest': node['digest']}]}]
        with patch.object(context, '_signing_tree', return_value=(node, signing)):
            context._signature_trace({'saplingTrace': trace}, source, [bundle], 71)
            for key, value in (('request', 2), ('occurrence', 0), ('version', 5), ('job', 72)):
                altered = copy.deepcopy(trace)
                altered[0]['requests'][0][key] = value
                with self.assertRaises(QualificationError): context._signature_trace({'saplingTrace': altered}, source, [bundle], 71)
            altered = copy.deepcopy(trace)
            altered[0]['replies'][0]['digest'] = '00' * 32
            with self.assertRaises(QualificationError): context._signature_trace({'saplingTrace': altered}, source, [bundle], 71)

if __name__ == '__main__':
    unittest.main()
