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
        selected = {'three-distinct-v7', 'same-width-substitution', 'pq-and-shielded', 'single-v1'}
        cls.rows = [row for row in corpus.cases() if row[0] in selected]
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
        changed = [(i, 'grammar' if family == 'typed' else family, q) for i, family, q in rows]
        with self.assertRaisesRegex(ValueError, 'different selected cases or families'):
            qualification._check_cases(changed, qualification.load(root / qualification.CONTROLS))
        controls = qualification.challenge(self.rows, self.actual)
        self.assertIn('family-drop-count-preserving', controls)
        self.assertIn('omitted', controls)
        self.assertIn('extra', controls)
        self.assertIn('reordered', controls)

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
