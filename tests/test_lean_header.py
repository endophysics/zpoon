import sys
from pathlib import Path
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from lean_header import read_header


class HeaderControls(unittest.TestCase):
    def test_compiler_modifiers_and_command_boundary(self):
        body = '''
/-! import Not.A.Dependency -/
@[expose] public section
def text := "import Not.An.Import"
-- import Fake
'''
        source = '''/- copyright /- import Not.A.Module -/ -/
module
prelude
public /- documentation -/ import Zcash.Spec
public meta import Lean.Parser
import all Zcash.Exec
meta import all Tests.Audit
-- import Missing
import
  Zcash.Proofs''' + body
        h = read_header(source)
        self.assertTrue(h.is_module and h.prelude)
        self.assertEqual([(i.module,i.exported,i.meta,i.import_all) for i in h.imports], [
            ('Zcash.Spec',True,False,False), ('Lean.Parser',True,True,False),
            ('Zcash.Exec',False,False,True), ('Tests.Audit',False,True,True),
            ('Zcash.Proofs',False,False,False)])
        self.assertEqual(source[h.end:],body)
        self.assertEqual(source[h.imports[2].start:h.imports[2].end], 'import all Zcash.Exec')

    def test_keep_declaration_modifiers(self):
        for command in ('public meta def fn := 1', 'meta section', 'public section', 'def imports := 1'):
            text = 'module\nimport Std\n' + command
            self.assertEqual(text[read_header(text).end:], '\n' + command)

    def test_invalid_or_unsupported_header_blocks_experiment(self):
        for source in ('import all Foo', 'public import Foo', 'module\npublic import all Foo',
                       'module\nimport Foo.«Bar.Baz»', 'module\nimport A.B.', 'module\n/- bad'):
            with self.subTest(source=source), self.assertRaises(ValueError):
                read_header(source)

    def test_legacy_fixture_cannot_be_mistaken_for_module(self):
        h = read_header('-- module\nimport Foo\n')
        self.assertFalse(h.is_module)
        self.assertTrue(h.imports[0].exported)


if __name__ == '__main__':
    unittest.main()
