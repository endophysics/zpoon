import hashlib
import pathlib
import sys
import unittest
from collections import Counter
from unittest.mock import patch

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import concrete_sha_history as history


def inventory():
    return Counter({(stage, 80): 1 for stage in (
        'blockFingerprint', 'blockHeader:first', 'blockHeader:second',
        'transactions:first', 'transactions:second', 'merkle:0:first', 'merkle:0:second',
        'script:hash160', 'ecdsa')})


def event(algorithm, raw, context=None):
    return {'event': {'kind': 'hash', 'algorithm': algorithm, 'input': raw.hex()},
            'context': context or {}, 'job': 1}


def digest(algorithm, raw):
    first = hashlib.sha256(raw).digest()
    if algorithm == 'hash256':
        return hashlib.sha256(first).hexdigest()
    if algorithm == 'hash160':
        return hashlib.new('ripemd160', first).hexdigest()
    return first.hex()


class HistoryReaderControls(unittest.TestCase):
    def test_promised_families_and_explicit_absences(self):
        families = history.coverage(inventory())['installedState']
        for name in ('blockFingerprint', 'headerFirst', 'headerSecond', 'transactionFirst',
                     'transactionSecond', 'merkleFirst', 'merkleSecond', 'scriptHash160', 'ecdsa'):
            self.assertEqual(families[name], {'promised': True, 'count': 1})
        for name in ('scriptSha256', 'scriptHash256', 'legacySigning', 'scriptSha1', 'scriptRipemd160'):
            self.assertEqual(families[name], {'promised': False, 'count': 0})

    def test_sha1_only_missing_and_substituted_families_rejected(self):
        with self.assertRaises(ValueError):
            history.coverage(Counter({('script:sha1', 0): 1}))
        for missing in ('blockHeader:second', 'transactions:first', 'merkle:0:second', 'script:hash160', 'ecdsa'):
            counts = inventory()
            del counts[(missing, 80)]
            counts[('script:sha1', 0)] += 1
            counts[('script:ripemd160', 0)] += 1
            counts[('script:signing-v1', 80)] += 1
            with self.subTest(missing=missing), self.assertRaises(ValueError):
                history.coverage(counts)

    def test_signing_is_not_direct_opcode_coverage(self):
        pending = event('hash256', b'\x00\x80', {'trial': 0, 'version': 1})
        row = {'request': {'job': 1}, 'trace': [], 'scriptCheck': {'checked': [], 'batches': []}}
        counts = Counter()
        with patch.object(history.base, '_events', return_value=[(pending, digest('hash256', b'\x00\x80'))]):
            history.wire(row, 'local', iter([]), iter([]), counts)
        self.assertEqual(counts[('script:signing-v1', 2)], 1)
        self.assertEqual(counts[('script:hash256', 2)], 0)
        with self.assertRaisesRegex(ValueError, 'invalid legacy signing'):
            history.script_stage(event('sha1', b'', {'trial': 0, 'version': 1}))

    def test_sha_batch_digest_and_input_association(self):
        request = {'job': 1, 'stage': 'blockFingerprint', 'index': 0, 'input': '0080'}
        reply = dict(request, digest=hashlib.sha256(bytes.fromhex('0080')).hexdigest())
        row = {'request': {'job': 1}, 'trace': [{'requests': [request], 'replies': [reply]}], 'scriptCheck': None}
        history.wire(row, 'local', iter([]), iter([]), Counter())
        for alteration in (dict(reply, digest='00' * 32), dict(reply, input='0081')):
            bad = dict(row, trace=[{'requests': [request], 'replies': [alteration]}])
            with self.assertRaises(ValueError):
                history.wire(bad, 'local', iter([]), iter([]), Counter())
        with self.assertRaises(ValueError):
            history.wire(dict(row, trace=[{'requests': [request], 'replies': []}]),
                         'local', iter([]), iter([]), Counter())
        with self.assertRaises(ValueError):
            history.wire(row, 'native', iter([]), iter([]), Counter())

    def test_script_digest_input_and_provider_selection(self):
        raw = b'\x00\x80\xff'
        pending = event('hash160', raw)
        result = digest('hash160', raw)
        row = {'request': {'job': 1}, 'trace': [], 'scriptCheck': {'checked': [], 'batches': []}}
        expected = history.event_wire(pending, result, 'local')
        self.assertEqual(expected['requests'][0]['event']['algorithm'], 'ripemd160')
        self.assertEqual(expected['requests'][0]['event']['input'], hashlib.sha256(raw).hexdigest())
        with patch.object(history.base, '_events', return_value=[(pending, result)]):
            history.wire(row, 'local', iter([expected]), iter([]), Counter())
            with self.assertRaises(ValueError):
                history.wire(row, 'local', iter([]), iter([]), Counter())
            with self.assertRaises(ValueError):
                history.wire(row, 'local', iter([history.event_wire(pending, result, 'native')]), iter([]), Counter())
        with patch.object(history.base, '_events', return_value=[(pending, '00' * 20)]):
            with self.assertRaises(ValueError):
                history.wire(row, 'local', iter([expected]), iter([]), Counter())
        substituted = event('hash160', b'\x00\x80\xfe')
        with patch.object(history.base, '_events', return_value=[(substituted, result)]):
            with self.assertRaises(ValueError):
                history.wire(row, 'local', iter([expected]), iter([]), Counter())
        direct = event('sha256', raw)
        with patch.object(history.base, '_events', return_value=[(direct, digest('sha256', raw))]):
            history.wire(row, 'local', iter([]), iter([]), Counter())
            with self.assertRaises(ValueError):
                history.wire(row, 'native', iter([]), iter([]), Counter())

    def test_timing_classification_and_interval_controls(self):
        for status, classification in (('ok', 'accepted-replayed-published'),
                                       ('refused', 'staged-refused-retained')):
            row = {'status': status, 'stepNanos': 7, 'totalValidationNanos': 13,
                   'timingClassification': classification}
            history.check_timing(row)
            history.check_timing(dict(row, totalValidationNanos=7))
            for altered in (dict(row, totalValidationNanos=6), dict(row, totalValidationNanos=True),
                            dict(row, timingClassification='other')):
                with self.assertRaises(ValueError):
                    history.check_timing(altered)
            with self.assertRaises(ValueError):
                history.check_timing({'status': status, 'stepNanos': 7})


if __name__ == '__main__':
    unittest.main()
