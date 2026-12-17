"""Controls for mutation-unit module boundaries and cached-proof isolation."""
import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from lean_header import read_header
from v7_module_units import compose
import v7_mutation_audit as audit


class CompositionControls(unittest.TestCase):
    def test_header_and_sections_are_preserved(self):
        parts = {
            'A': '''module
public import External.API
@[expose] public section
namespace Owned
-- import Imaginary.Module
private def text := "import Not.A.Header"
end Owned
''',
            'B': '''module
import Owned.A
meta import Owned.A
public section Local
namespace Owned
public def b := 1
end Owned
end Local
''',
        }
        unit = compose(parts, ['A', 'B'], 'Owned.')
        header = read_header(unit)
        self.assertTrue(header.is_module)
        self.assertEqual({(i.module, i.meta) for i in header.imports},
                         {('External.API', False), ('External.API', True)})
        self.assertIn('-- import Imaginary.Module', unit)
        self.assertIn('"import Not.A.Header"', unit)
        self.assertIn('end Owned\n\nend\nend\nsection', unit)
        self.assertIn('end Local\n\nend', unit)

    def test_missing_or_late_owner_is_not_imported_from_cache(self):
        parts = {'A': 'module\nimport Owned.B\npublic def a := 1\n',
                 'B': 'module\npublic def b := 2\n'}
        with self.assertRaises(ValueError):
            compose(parts, ['A'], 'Owned.')
        with self.assertRaises(ValueError):
            compose(parts, ['A', 'B'], 'Owned.')

    def test_legacy_owner_is_not_a_module_experiment(self):
        with self.assertRaisesRegex(ValueError, 'module header required'):
            compose({'A': 'import External.API\nnamespace Owned\nend Owned\n'}, ['A'], 'Owned.')

    def test_phase_only_local_dependency_is_rejected(self):
        parts = {'A': 'module\npublic def a := 1\n',
                 'B': 'module\nmeta import Owned.A\npublic def b := 2\n'}
        with self.assertRaises(ValueError):
            compose(parts, ['A', 'B'], 'Owned.')

    def test_unclosed_namespace_rejected(self):
        with self.assertRaises(ValueError):
            compose({'A': 'module\nnamespace Owned\npublic def a := 1\n'}, ['A'], 'Owned.')

    def test_imported_or_omitted_equivalence_is_rejected(self):
        name = next(iter(audit.OUTER))
        audit_data = {'declarations': {name: {'kernel': {'typeHash': 'same',
                                                       'directTypeDependencies': []}}},
                      'allowedAxioms': []}
        row = {'name': name, 'typeHash': 'same', 'directTypeDependencies': [],
               'axioms': [], 'localKernelDependencies': [name]}
        with self.assertRaisesRegex(ValueError, 'missing or substituted local equivalences'):
            audit.check_declarations('baseline', [], audit_data)
        with self.assertRaisesRegex(ValueError, 'missing or substituted local equivalences'):
            audit.check_declarations('baseline', [row], audit_data)
        reports = [{'name': n, 'typeHash': 'same', 'directTypeDependencies': [],
                    'axioms': [], 'localKernelDependencies': [n]} for n in audit.OUTER]
        audit_data['declarations'] = {n: {'kernel': {'typeHash': 'same',
                                                     'directTypeDependencies': []}} for n in audit.OUTER}
        with self.assertRaisesRegex(ValueError, 'imported or missing local dependencies'):
            audit.check_declarations('baseline', reports, audit_data)


if __name__ == '__main__':
    unittest.main()
