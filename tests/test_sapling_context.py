import copy
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_context as context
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

    def test_exact_trace_scope_and_reply(self):
        from types import SimpleNamespace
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
