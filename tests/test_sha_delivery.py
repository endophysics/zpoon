from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import sha_review as review


class ShaDeliveryTests(unittest.TestCase):
    def setUp(self):
        review.setup(ROOT)
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve()
        self.out = self.root / 'delivery'
        self.out.mkdir()
        self.payload = self.root / 'payload.txt'
        self.payload.write_text('small transport fixture\n')
        self.binding = {'sourceSha256': 'fixture', 'readerSha256': review.t.digest(review.HERE)}
        self.revision = 'trusted-revision'
        for name, value in [('source_binding', self.binding), ('trusted_revision', self.revision)]:
            patch = mock.patch.object(review, name, return_value=value)
            patch.start()
            self.addCleanup(patch.stop)
        self.artifacts = {}
        for scope in review.SCOPES:
            self.artifacts[scope] = self.archive(scope)
        self.expected = review.issue_index(self.out, self.revision, self.artifacts)

    def archive(self, scope, *, manifest_scope=None, revision=None, extra=False, missing=False,
                reader=None):
        files = {'sha_review.py': reader or review.HERE, 'payload.txt': self.payload}
        manifest = dict(scope=manifest_scope or scope, binding=self.binding,
                        revision=revision or self.revision,
                        files={k: review.id_file(v) for k, v in files.items()}, excluded='fixture')
        if extra:
            files['extra.txt'] = self.payload
        if missing:
            del files['payload.txt']
        archive = self.out / (scope + '.tar.xz')
        if archive.exists():
            archive.unlink()
        manifest_sha = review.t.pack(archive, files, review.MANIFEST, review.encoded(manifest))
        return dict(name=archive.name, manifestSha256=manifest_sha, **review.id_file(archive))

    def rebind(self, scope, **kwargs):
        index_path = self.out / review.INDEX
        index = review.t.load(index_path)
        index['archives'][scope] = self.archive(scope, **kwargs)
        index_path.write_bytes(review.encoded(index))
        self.expected = review.t.digest(index_path)

    def test_complete_distribution_and_separate_preflight(self):
        with mock.patch.object(review, 'review_realization', side_effect=AssertionError('semantic replay')):
            record = review.preflight(self.out, self.expected)
        self.assertEqual(set(record['archives']), set(review.SCOPES))
        self.assertEqual(record['revision'], self.revision)

    def test_missing_index_and_wrong_expected(self):
        with self.assertRaisesRegex(ValueError, 'untrusted distribution index'):
            review.preflight(self.out, '0' * 64)
        (self.out / review.INDEX).unlink()
        with self.assertRaises((ValueError, FileNotFoundError)):
            review.preflight(self.out, self.expected)

    def test_missing_or_substituted_archive(self):
        path = self.out / 'history.tar.xz'
        path.write_bytes(b'substituted')
        with self.assertRaisesRegex(ValueError, 'archive identity'):
            review.preflight(self.out, self.expected)
        path.unlink()
        with self.assertRaises((ValueError, FileNotFoundError)):
            review.preflight(self.out, self.expected)

    def test_wrong_scope_and_revision_in_archive(self):
        for change in ({'manifest_scope': 'source'}, {'revision': 'other'}):
            with self.subTest(change=change):
                self.rebind('history', **change)
                with self.assertRaisesRegex(ValueError, 'scope or dependency binding'):
                    review.preflight(self.out, self.expected)

    def test_missing_and_extra_members(self):
        for change in ({'missing': True}, {'extra': True}):
            with self.subTest(change=change):
                self.rebind('history', **change)
                with self.assertRaisesRegex(ValueError, 'missing or extra members'):
                    review.preflight(self.out, self.expected)

    def test_reader_and_checkout_binding(self):
        (self.out / 'sha_review.py').write_text('substitute')
        with self.assertRaisesRegex(ValueError, 'reader substitution'):
            review.preflight(self.out, self.expected)
        (self.out / 'sha_review.py').write_bytes(review.HERE.read_bytes())
        with mock.patch.object(review, 'trusted_revision', return_value='other'):
            with self.assertRaisesRegex(ValueError, 'revision mismatch'):
                review.preflight(self.out, self.expected)
        with mock.patch.object(review, 'source_binding', return_value={'sourceSha256': 'other'}):
            with self.assertRaisesRegex(ValueError, 'mismatch'):
                review.preflight(self.out, self.expected)

    def test_substituted_archived_reader_and_incomplete_index(self):
        fake = self.root / 'fake-reader.py'
        fake.write_text('substitute')
        self.rebind('history', reader=fake)
        with self.assertRaisesRegex(ValueError, 'reader substitution'):
            review.preflight(self.out, self.expected)
        self.rebind('history')
        index_path = self.out / review.INDEX
        index = review.t.load(index_path)
        del index['archives']['source']
        index_path.write_bytes(review.encoded(index))
        with self.assertRaisesRegex(ValueError, 'incomplete distribution'):
            review.preflight(self.out, review.t.digest(index_path))

    def test_issue_external_paths_and_reject_wrong_revision(self):
        other = self.root / 'other'
        other.mkdir()
        paths = {'sha_review.py': review.HERE, 'payload.txt': self.payload}
        issued = review.issue(other, 'realization', paths, self.revision)
        self.assertEqual(issued['sha256'], review.t.digest(other / 'realization.tar.xz'))
        with self.assertRaisesRegex(ValueError, 'revision'):
            review.issue(other, 'history', paths, 'other')
        with self.assertRaisesRegex(ValueError, 'revision or incomplete'):
            review.issue_index(other, self.revision, {'realization': issued})
        with self.assertRaisesRegex(ValueError, 'reader substitution'):
            review.issue(other, 'history', {'sha_review.py': self.payload}, self.revision)


if __name__ == '__main__':
    unittest.main()
