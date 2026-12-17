"""Controls for mutation inventory, bit expectations and evidence confinement."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import sapling_tree_mutations as mutations
from qualification import QualificationError


class SaplingTreeMutationEvidence(unittest.TestCase):
    def test_launch_provenance_rejects_corruption(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            case = root / 'full-tree-off-by-one'
            case.mkdir()
            source = root / 'lean' / mutations.EXEC
            source.parent.mkdir(parents=True)
            source.write_text('module\n')
            def artifact(name, content):
                path = case / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(content)
                return mutations._file(root, path)

            witness = artifact('witness', b'witness')
            mutant = artifact('mutant', b'mutant source')
            input_record = artifact('input', b'input')
            compiler = {'bytes': 5, 'sha256': 'a' * 64}
            stem = Path(mutations.EXEC).with_suffix('').as_posix()
            label = mutations._label(mutations.EXEC)
            suffixes = ('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')
            def group(prefix, content):
                return {suffix: artifact(prefix + stem + suffix, content + suffix.encode())
                        for suffix in suffixes}
            produced = group('rebuilt/', b'mutant')
            original = group('selected/original/', b'baseline')
            selected = group('selected/execute/', b'mutant')
            module_name = str(Path(mutations.EXEC).with_suffix('.olean'))
            def launch(argv, cwd, lean_path, source, selected, stdin=None):
                return {'argv': argv, 'cwd': cwd, 'executable': compiler.copy(),
                        'leanPath': [lean_path], 'source': source, 'selected': selected, 'stdin': stdin}
            def selection(role, group):
                return [{'module': module_name, 'role': role, 'artifacts': group}]
            row = {'id': 'full-tree-off-by-one', 'classification': 'behavioral',
                   'witness': witness, 'mutant': mutant, 'module': produced['.olean'], 'input': input_record,
                   'commands': [
                       {'label': 'original', 'launch': launch(
                           ['compiler', '--run', 'source/lean/' + mutations.WITNESS], 'source/lean',
                           'original-build', witness, selection('original-build', original), input_record)},
                       {'label': label, 'launch': launch(
                           ['compiler', '--root=sandbox/lean', '-o', 'overlay/' + module_name,
                            'sandbox/lean/' + mutations.EXEC], 'sandbox/lean', 'overlay', mutant, [])},
                       {'label': 'execute', 'launch': launch(
                           ['compiler', '--run', 'sandbox/lean/' + mutations.WITNESS], 'sandbox/lean',
                           'overlay', witness, selection('overlay', selected), input_record)}]}
            for record in row['commands']:
                name = record['label']
                record['launch']['source'] = artifact(name + '.source.lean',
                    b'mutant source' if name == label else b'witness')
                for stream in ('stdout', 'stderr'):
                    record[stream] = artifact(f'{name}.{stream}.log', b'')
            row['commands'][1]['launch']['produced'] = produced
            with patch.object(mutations, '_plan', return_value=([mutations.EXEC], mutations.WITNESS)):
                mutations._check_launches(root, row, compiler, root)
                corruptions = [
                    lambda x: x.pop('argv'),
                    lambda x: x.__setitem__('cwd', 'source/lean'),
                    lambda x: x.__setitem__('leanPath', ['original-build', 'overlay']),
                    lambda x: x['executable'].__setitem__('sha256', 'b' * 64),
                    lambda x: x.__setitem__('stdin', None),
                    lambda x: x.__setitem__('source', mutant),
                    lambda x: x['selected'][0]['artifacts'].pop('.olean.private'),
                    lambda x: x['selected'][0]['artifacts'].__setitem__('.ir', original['.ir']),
                    lambda x: x['selected'][0].__setitem__('role', 'original-build'),
                    lambda x: x.pop('selected'),
                ]
                for corrupt in corruptions:
                    changed = copy.deepcopy(row)
                    corrupt(changed['commands'][-1]['launch'])
                    with self.subTest(corrupt=corrupt), self.assertRaises(QualificationError):
                        mutations._check_launches(root, changed, compiler, root)
                changed = copy.deepcopy(row)
                record = changed['commands'][-1]['launch']['selected'][0]['artifacts']['.olean.private']
                path = root / record['relative']
                path.write_bytes(b'resealed baseline private body')
                record.update(mutations._file(root, path))
                with self.assertRaisesRegex(QualificationError, 'differs from retained'):
                    mutations._check_launches(root, changed, compiler, root)

    def test_exact_inventory_rejects_missing_and_equal_count_substitution(self):
        ids = list(mutations.IDS)
        variants = [ids[:-1], ids[:-1] + [ids[0]], ids[::-1]]
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)
            for names in variants:
                (out / 'report.json').write_text(json.dumps({
                    'schema': 3, 'cases': [{'id': name} for name in names]}))
                with self.assertRaises(QualificationError):
                    mutations.check_evidence(out, compiler={'bytes': 5, 'sha256': 'a' * 64})

    def test_frozen_parameter_expectations_distinguish_mutations(self):
        expected = mutations._parameter_expectation()
        self.assertEqual(len(expected['source']), 516)
        self.assertEqual(len(expected['packed']), 65)
        self.assertEqual(expected['packed'][-1] >> 4, 0)
        for name in mutations.PARAMETERS:
            self.assertNotEqual(expected, mutations._parameter_expectation(name))
        self.assertEqual(len(mutations._parameter_expectation('coupled-per-field-alignment')['source']), 520)

    def test_resealed_unrelated_patch_is_rejected(self):
        edit = mutations.CASES['full-tree-off-by-one'][0]
        before = ('def appendMany (\n'
                  '  if count + leaves.length ≤ capacity d then yes else no\n')
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            patch = root / 'mutation.diff'
            patch.write_text('unrelated change\\n')
            record = mutations._file(root, patch)
            with self.assertRaises(QualificationError):
                mutations._check_patch(root, record, (edit,), {edit.path: before})

    def test_evidence_reader_rejects_changed_or_escaping_file(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            evidence = root / 'evidence'
            evidence.mkdir()
            item = evidence / 'item'
            item.write_text('retained')
            record = mutations._file(evidence, item)
            self.assertEqual(mutations._read(evidence, record).read_text(), 'retained')
            item.write_text('replaced')
            with self.assertRaises(QualificationError):
                mutations._read(evidence, record)
            record['relative'] = '../outside'
            with self.assertRaises(QualificationError):
                mutations._read(evidence, record)
            outside = root / 'outside'
            outside.write_text('retained')
            item.unlink()
            item.symlink_to(outside)
            record['relative'] = 'item'
            with self.assertRaises(QualificationError):
                mutations._read(evidence, record)


if __name__ == '__main__':
    unittest.main()
