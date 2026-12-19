#!/usr/bin/env python3
"""Consumer-visible controls for original-block qualification evidence."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v7_block_cases as corpus
import v7_block_qualification as qualification
import v7_block_reference as reference
from v7_digest_json import loads


class QualificationControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        selected = {'three-distinct-v7', 'same-width-substitution', 'pq-and-shielded', 'single-v1',
                    'resolver-cut-height', 'resolver-cut-successor', 'resolver-single-positive',
                    'resolver-frame-before-unsupported', 'resolver-signing-budget', 'resolver-shielded-finish',
                    'resolver-shielded-false-first-proof', 'resolver-forward-reference', 'resolver-mixed-v5-v7-v6',
                    'resolver-other-epoch'}
        cls.rows = [row for row in corpus.cases() if row[0] in selected or
                    row[1] in ('resolver-binding', 'resolver-representation')]
        cls.actual = [reference.expected(q) for _, _, q in cls.rows]

    def test_complete_comparison_rejects_manifest_substitution(self):
        qualification.compare(self.rows, self.actual)
        changed = deepcopy(self.actual)
        first = next(i for i, row in enumerate(self.rows) if row[0] == 'three-distinct-v7')
        other = next(i for i, row in enumerate(self.rows) if row[0] == 'same-width-substitution')
        changed[first]['occurrences'] = deepcopy(changed[other]['occurrences'])
        with self.assertRaises(ValueError):
            qualification.compare(self.rows, changed)
        controls = qualification.challenge(self.rows, self.actual)
        self.assertTrue({'manifest-omitted', 'manifest-surplus', 'manifest-reordered',
                         'same-width-manifest-substitution'} <= set(controls))

    def test_count_preserving_family_drop_is_rejected(self):
        root = Path(__file__).resolve().parents[1]
        rows = qualification.selection(root)
        rows += corpus.transport_cases(rows)
        controls = qualification.load(root / qualification.CONTROLS)
        qualification._check_cases(rows, controls)
        for omitted in ('typed', 'resolver-cut', 'resolver-transport', 'resolver-shielded', 'resolver-frame',
                        'resolver-signing', 'resolver-capability', 'shielded-preparation', 'shielded-decoding',
                        'resolver-binding', 'resolver-representation'):
            changed = [(i, 'grammar' if family == omitted else family, q) for i, family, q in rows]
            with self.assertRaisesRegex(ValueError, 'different selected cases or families'):
                qualification._check_cases(changed, controls)
        controls = qualification.challenge(self.rows, self.actual)
        self.assertIn('family-drop-count-preserving', controls)
        self.assertIn('cut-family-drop-count-preserving', controls)
        self.assertIn('omitted', controls)
        self.assertIn('extra', controls)
        self.assertIn('reordered', controls)

    def test_owner_and_decoder_substitutions(self):
        controls = qualification.challenge(self.rows, self.actual)
        for pool in ('orchard', 'ironwood'):
            self.assertIn(pool + '-coherent-as-association', controls)
            self.assertIn(pool + '-negative-as-covered', controls)
        self.assertTrue({'sapling-wrong-key-covered', 'orchard-epk-as-association',
                         'orchard-nf-covered', 'sapling-epk-covered'} <= set(controls))
        cases = {i: (q, actual) for (i, _, q), actual in zip(self.rows, self.actual, strict=True)}
        for pool in ('orchard', 'ironwood', 'sapling'):
            q, block = cases['resolver-' + pool + '-coherent']
            first = qualification._input_comparison(q, block)['jobs'][0]
            self.assertFalse(first['derivedMatches'])
            self.assertFalse(first['bindingMatches'])
            self.assertNotEqual(first['computedKey'], q['interpreted'][0]['derived'])
        self.assertEqual(qualification._input_comparison(*cases['resolver-orchard-identity-epk']),
                         {'sourceRepresentationError': 'encoding:identity:epk'})
        records = [dict(inputs, exit=1, stdout='', stderr=f'uncaught exception: {error}\n')
                   for inputs, error in qualification._transport_inputs(self.rows)]
        for label, wrong in [('rejected', 'cardinality'), ('empty', 'representation')]:
            changed = list(records)
            i = next(i for i, row in enumerate(records)
                     if row['id'] == 'pure-shielded-decode-orchard-identity-epk-' + label)
            changed[i] = dict(records[i], stderr=f'uncaught exception: {wrong}\n')
            with self.assertRaisesRegex(ValueError, 'wrong resolver transport'):
                qualification._check_transport(self.rows, changed)

    def test_resolver_transport_requires_exact_process_failure(self):
        records = [dict(inputs, exit=1, stdout='', stderr=f'uncaught exception: {error}\n')
                   for inputs, error in qualification._transport_inputs(self.rows)]
        qualification._check_transport(self.rows, records)
        for change in ({'exit': 0}, {'exit': True}, {'stdout': '{}\n'}, {'stderr': 'unrelated error\n'}):
            with self.assertRaisesRegex(ValueError, 'wrong resolver transport'):
                qualification._check_transport(self.rows, [dict(records[0], **change), *records[1:]])
        with self.assertRaisesRegex(ValueError, 'wrong resolver transport'):
            qualification._check_transport(self.rows, records[:-1])

        for family in ('block-shielded-preparation', 'block-shielded-decoding'):
            wrong = deepcopy(records)
            next(r for r in wrong if r['family'] == family)['stderr'] = records[0]['stderr']
            with self.assertRaisesRegex(ValueError, 'wrong resolver transport'):
                qualification._check_transport(self.rows, wrong)

    def test_stage_and_receipt_substitutions(self):
        controls = qualification.challenge(self.rows, self.actual)
        self.assertTrue({'unwrapped-frame-budget', 'later-unsupported', 'wrapped-signing-budget',
                         'negative-covered', 'negative-relocated', 'negative-as-transport'} <= set(controls))
        negative = next(row for row in self.rows if row[0] == 'resolver-shielded-false-first-proof')
        refused = dict(id=negative[0], job=negative[2]['job'], status='error', error='transport')
        with self.assertRaisesRegex(ValueError, 'independently derived block differs'):
            qualification.compare([negative], [refused])
        # Moving just the false bit must fail even though both attempts
        # would still report invalid and the proof bytes are identical.
        changed = deepcopy(reference.expected(negative[2]))
        a, b = changed['resolver']['shielded']['interpreted']
        a['calls'][0]['accepted'], b['calls'][0]['accepted'] = True, False
        with self.assertRaisesRegex(ValueError, 'independently derived block differs'):
            qualification.compare([negative], [changed])

    def test_strict_json_rejects_duplicate_fields(self):
        with self.assertRaises(ValueError):
            loads('{"status":"ok","status":"error"}')

    def test_audit_rejects_any_exchange(self):
        rows = corpus.cases()
        selected = qualification.audit_requests(rows)
        answers = [reference.expected(q) for _, _, q in selected]
        qualification.check_audit(rows, answers, b'')
        with self.assertRaises(ValueError):
            qualification.check_audit(rows, answers, b'SHA exchange\n')

    def test_false_digest_is_not_accepted_as_truth(self):
        rows = corpus.cases()
        requests = qualification.fault_requests(rows)
        answers = []
        for fault, request in zip(qualification.FAULTS, requests, strict=True):
            if fault == 'falseDigest':
                q = {k: v for k, v in request.items() if k not in ('shaRows', 'fault')}
                result = reference.expected(q)
                result['combinedCommitment'] = '00' * 32
                result['contextCheck'] = 'combined'
                result['referenceLayers']['combinedCommitment']['digest'] = '00' * 32
            else:
                code = ('wrongCardinality' if fault in ('missing', 'surplus') else
                        'digestWidth' if fault == 'width' else 'requestMismatch')
                result = {'id': request['id'], 'job': request['job'], 'status': 'error',
                          'error': {'kind': 'v7Provider' if fault in ('ordinal', 'role') else 'authorization',
                                    'code': ('Zcash.Transaction.Digest.V7.Staged.Error.transport'
                                             if fault in ('ordinal', 'role') else
                                             f'Zcash.Commitments.AuthorizationMerkle.Error.batch (Zcash.Primitives.Blake2b256.Batch.Error.{code})'),
                                    'ordinal': 1 if fault in ('ordinal', 'role') else None}}
            answers.append(result)
        qualification.check_faults(rows, answers)
        wrong = deepcopy(answers)
        wrong[0]['error']['code'] += ' (unrelated failure)'
        with self.assertRaises(ValueError):
            qualification.check_faults(rows, wrong)
        wrong = deepcopy(answers)
        wrong[-1]['contextCheck'] = 'ok'
        with self.assertRaises(ValueError):
            qualification.check_faults(rows, wrong)


if __name__ == '__main__':
    unittest.main()
