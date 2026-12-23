"""Exercise the Linux reader on a private extraction, never the issuing machine."""
import argparse
from contextlib import contextmanager
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import linux_review as review


@contextmanager
def removed(path):
    hidden = path.rename(path.with_suffix('.withheld'))
    try:
        yield
    finally:
        hidden.rename(path)


class LinuxReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        args.destination = Path(temp.name).resolve() / 'issued'
        cls.handoff, cls.supplement = review._originals(args)
        review._unpack(args, cls.handoff, cls.supplement)
        cls.linux = args.destination / 'linux'
        cls.source = args.destination / 'source'
        cls.stages = cls.linux / 'run'

    def test_detached_positive(self):
        result = review.verify(self.linux, self.source, args.vendor, args.parameters, self.handoff, self.supplement)
        self.assertEqual(set(result['gates']), set(self.supplement['gates']))
        for name, result_row in result['gates'].items():
            reported = self.supplement['gates'][name]
            self.assertEqual(result_row['receiptSha256'], reported['receipt']['sha256'])
            self.assertEqual(result_row['executions'], reported['executions'])
        print(json.dumps(result, sort_keys=True))

    def test_missing_receipts_sessions_and_positives(self):
        for lane, reported in self.supplement['gates'].items():
            path = self.stages / lane / 'runtime' / Path(reported['receipt']['path']).name
            with self.subTest(lane=lane), removed(path), self.assertRaisesRegex(ValueError, 'missing or unexpected'):
                review._bindings(self.linux, args.parameters, self.supplement)
        cutoff = self.stages / review.cutoff.GATE / 'runtime'
        for role in ('projected-scheduled/logs/nu8-lean.stdout.raw', 'native/native-controls.json'):
            with self.subTest(role=role), removed(cutoff / role), self.assertRaisesRegex(ValueError, 'missing or unexpected'):
                review._bindings(self.linux, args.parameters, self.supplement)

    def test_foreign_source_or_contract(self):
        for key in ('sourceSha256', 'contractDigest'):
            handoff = deepcopy(self.handoff)
            handoff['candidate'][key] = '0' * 64
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'source or contract differs'):
                review._selection(self.linux, self.source, args.vendor, handoff, self.supplement)

    def test_original_membership_and_current_domain_rejected(self):
        import observations
        capsule = self.linux / 'sapling-capsule'
        pin = self.supplement['sha256']['sapling-capsule/manifest.json']
        with self.assertRaisesRegex(ValueError, 'source closure mismatch'):
            review.sapling_capsule.verify(self.source, capsule, pin, vendor=args.vendor)
        added = self.source / 'examples/public/lake-manifest.json'
        self.assertFalse(added.exists())
        added.parent.mkdir(parents=True, exist_ok=True)
        try:
            added.write_text('{}')
            with self.assertRaisesRegex(ValueError, 'Linux source or contract differs'):
                review._selection(self.linux, self.source, args.vendor, self.handoff, self.supplement)
            with self.assertRaisesRegex(ValueError, 'source closure mismatch'):
                review._sapling(self.source, capsule, pin, args.vendor)
        finally:
            added.unlink()
        current = observations.source_digest(observations.source_inventory(self.source, vendor=args.vendor))
        self.assertNotEqual(current, self.supplement['selection']['sourceSha256'])

    def test_resealed_sapling_manifest_cannot_replace_binding_or_inventory(self):
        import observations
        capsule = self.linux / 'sapling-capsule'
        path = capsule / 'manifest.json'
        original = path.read_bytes()
        current = observations.source_digest(observations.source_inventory(self.source, vendor=args.vendor))
        for key, value, reason in [('sourceSha256', '0' * 64, 'source closure mismatch'),
                                   ('sourceSha256', current, 'source closure mismatch'),
                                   ('requiredCases', [], 'Sapling manifest.requiredCases')]:
            altered = json.loads(original)
            altered[key] = value
            try:
                path.write_text(json.dumps(altered))
                with self.subTest(key=key, value=value), self.assertRaisesRegex(ValueError, reason):
                    review._sapling(self.source, capsule, review.digest(path), args.vendor)
            finally:
                path.write_bytes(original)

    def test_external_dependencies(self):
        missing = self.linux.parent / 'unavailable'
        with self.assertRaisesRegex(ValueError, 'unavailable or foreign external Zebra'):
            review._selection(self.linux, self.source, missing, self.handoff, self.supplement)
        with self.assertRaisesRegex(ValueError, 'missing or indirect dependency'):
            review._bindings(self.linux, missing, self.supplement)

    def test_substituted_profile_or_corpus(self):
        selection = self.supplement['selection']
        name, other = review.HISTORIES
        row = review.load(self.stages / name / 'stage-observation.json')
        receipt = review.load(self.stages / name / 'runtime/qualification.json')
        for key in ('document', 'corpus'):
            altered = deepcopy(selection)
            altered['profiles'][name][key] = selection['profiles'][other][key]
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, 'profile or runtime identities differ'):
                review._history(self.linux, self.source, altered, row, receipt, [], None)

    def test_same_count_duplicate_cutoff_case(self):
        gate = review.cutoff.GATE
        receipt = review.load(self.stages / gate / 'runtime/receipt.json')
        receipt['cases'][1] = receipt['cases'][0]
        with self.assertRaisesRegex(ValueError, 'executed case inventory differs'):
            review.cutoff.require_inventory(receipt['cases'], receipt['families'])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('delivery', 'parameters', 'vendor'):
        parser.add_argument('--' + flag, type=Path, required=True)
    for flag in ('handoff-sha256', 'supplement-sha256'):
        parser.add_argument('--' + flag, required=True)
    args, rest = parser.parse_known_args()
    unittest.main(argv=[sys.argv[0], *rest])
