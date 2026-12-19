"""Small detached proof-evidence validation controls."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import v7_block_proofs as proofs


class ProofEvidenceControls(unittest.TestCase):
    def test_external_contract_is_not_self_selected(self):
        with self.assertRaisesRegex(ValueError, '^wrong external semantic contract$'):
            proofs._selection(Path(__file__).resolve().parents[1], '0' * 64)

    def test_audit_transcript_preserves_all_ordered_declarations(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            fixture = root / 'fixtures/v7-block/controls.json'
            fixture.parent.mkdir(parents=True)
            fixture.write_text(json.dumps({
                'audited': ['One', 'Two'],
                'dependencies': {'Two': ['First', 'Second'], 'One': ['Third']},
                'specifications': ['Independent'],
            }))
            self.assertEqual(proofs._audit_expected(root),
                             'v7-block: audited One\nv7-block: audited Two\n'
                             'v7-block: Two -> First\nv7-block: Two -> Second\n'
                             'v7-block: One -> Third\nv7-block: independent Independent\n')

    def test_sentinel_location_is_bound_to_owner_source(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            owner = root / 'lean' / proofs.Closure.relative(proofs.OWNER)
            owner.parent.mkdir(parents=True)
            owner.write_text('module\n\n')
            diagnostic = {'severity': 'error', 'data': f'Unknown identifier `{proofs.SENTINEL}`',
                          'pos': {'line': 4, 'column': 7},
                          'endPos': {'line': 4, 'column': 7 + len(proofs.SENTINEL)},
                          'fileName': '<artifact-root>/' + proofs.Closure.relative(proofs.OWNER)}
            self.assertTrue(proofs._sentinel_diagnostic(root, [diagnostic]))
            self.assertFalse(proofs._sentinel_diagnostic(root, [dict(diagnostic, fileName='unrelated.lean')]))
            self.assertFalse(proofs._sentinel_diagnostic(root, [diagnostic, diagnostic]))
            owner.write_text('module\n')
            self.assertFalse(proofs._sentinel_diagnostic(root, [diagnostic]))

    def test_missing_exported_module_is_rejected(self):
        root = Path(__file__).resolve().parents[1]
        export = {'schema': proofs.integrity.LEAN_EXPORT_SCHEMA, 'requested_modules': proofs._modules(root),
                  'owned_prefixes': ['Zcash'], 'toolchain': {}, 'modules': [], 'declarations': []}
        with self.assertRaisesRegex(ValueError, '^incomplete exported proof environment$'):
            proofs._validate_export(root, {'toolchain': {}, 'declarations': []}, export)


if __name__ == '__main__':
    unittest.main()
