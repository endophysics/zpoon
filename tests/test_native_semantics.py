"""Source locator lint controls; these do not claim native execution coverage."""
import copy
import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import native_semantics as inventory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import historical_script_mutations as trace_mutations
import script_sigops_mutations as sigops_mutations
from historical_mutation import Edit, InvalidMutation, apply_edit
from lean_artifacts import module_files
from observations import identity


class SourceLocatorControls(unittest.TestCase):
    def check_source(self, text, *, name='adapter.cpp', marker='ProjectBlock(current)'):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / name).write_text(text, encoding='utf-8')
            inventory._validate_source_markers(root, [{'path': name, 'contains': [marker]}], 'route')

    def test_refactors_preserve_locator_but_change_identity(self):
        baseline = 'auto result = ProjectBlock(current);'
        for changed in ('// reviewed adapter\n' + baseline,
                        'auto result = ProjectBlock( current );',
                        'auto result = ProjectBlock(candidate);'):
            with self.subTest(changed=changed):
                self.check_source(changed)
                self.assertNotEqual(hashlib.sha256(baseline.encode()).digest(),
                                    hashlib.sha256(changed.encode()).digest())

    def test_comment_or_string_cannot_supply_a_locator(self):
        for text in ('// ProjectBlock(current)\n', '/* ProjectBlock(current) */',
                     '/* outer /* nested */ ProjectBlock(current) */',
                     'const char *s = "ProjectBlock(current)";',
                     'auto s = R"tag(ProjectBlock(current))tag";',
                     'let s = r#"ProjectBlock(current)"#;'):
            with self.subTest(text=text), self.assertRaises(inventory.NativeSemanticsError):
                self.check_source(text)

    def test_missing_operation_is_not_a_locator(self):
        with self.assertRaises(inventory.NativeSemanticsError):
            self.check_source('auto result = OtherBlock(current);')

    def test_locator_does_not_claim_argument_binding(self):
        # Even a wrong argument has the same declaration locator. The separate
        # native projection/input and receipt traces must catch this fault.
        self.check_source('auto result = ProjectBlock(wrong);')

    def test_real_projection_adapter_refactors(self):
        path = Path(__file__).resolve().parents[1] / 'crates/historical-native/eras/legacy_era_adapter.cpp'
        source = path.read_text(encoding='utf-8')
        original = 'ProjectBlock(current)'
        self.assertEqual(source.count(original), 1)
        for replacement in ('ProjectBlock( current )', 'ProjectBlock(/* selected */ current)',
                            'ProjectBlock(renamed_local)'):
            with self.subTest(replacement=replacement):
                self.check_source(source.replace(original, replacement))
        # The declaration still locates ProjectBlock even if the call changes;
        # only a compiled observation can establish that the call was made.
        self.check_source(source.replace(original, 'OtherProjection(current)'))

    def test_trace_outcomes_are_not_interchangeable(self):
        expected = {'id': 'witness', 'status': 'ok', 'events': [{'kind': 'hash'}, {'kind': 'verify'}]}
        unchanged = dict(expected)
        altered = dict(expected, status='hashType', events=expected['events'][:-1])
        trace_mutations.expected_mutant('refactor-comment', {}, expected, unchanged)
        trace_mutations.expected_mutant('selector', {'family': 'execution'}, expected, altered)
        for name, actual in (('refactor-comment', altered), ('selector', unchanged),
                             ('selector', {'id': 'witness', 'status': 'error', 'events': []})):
            with self.subTest(name=name, actual=actual), self.assertRaises(ValueError):
                trace_mutations.expected_mutant(name, {'family': 'execution'}, expected, actual)

    def test_unmatched_and_ambiguous_edits_are_invalid(self):
        source = 'def selected := 1\n'
        for before in ('missing', '1'):
            text = source if before == 'missing' else source + '-- 1\\n'
            with self.subTest(before=before), self.assertRaises(InvalidMutation):
                apply_edit(text, Edit('selected.lean', 'def selected ', before, '2'))

    def test_refactor_evidence_rejects_omission_and_substitution(self):
        # Synthetic files exercise only the evidence reader, not Lean execution.
        repository = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            out = root / 'evidence'
            out.mkdir()
            for rel in (sigops_mutations.BLOCK, sigops_mutations.WITNESS):
                target = root / 'lean' / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(repository / 'lean' / rel, target)
            source = (root / 'lean' / sigops_mutations.BLOCK).read_text()
            rows = []
            for name, edit in sigops_mutations.REFACTORS.items():
                case = out / ('refactor-' + name)
                case.mkdir()
                patch = case / 'mutation.diff'
                patch.write_text(name)
                selected = case / 'compiled' / Path(edit.path).with_suffix('.olean')
                selected.parent.mkdir(parents=True)
                for suffix, artifact in module_files(selected).items():
                    artifact.write_text(name + suffix)
                    shutil.copyfile(artifact, case / (selected.stem + suffix))
                stdout, stderr = case / 'execute.stdout', case / 'execute.stderr'
                stdout.write_text(json.dumps(sigops_mutations.WANTED))
                stderr.write_text('')
                compile_stdout, compile_stderr = case / 'compile.stdout', case / 'compile.stderr'
                compile_stdout.write_text('')
                compile_stderr.write_text('')
                sandbox = root.resolve() / ('sandbox-' + name)
                overlay = sandbox / '.lake/build/lib/lean'
                rows.append(dict(
                    id=name, compiler=identity(Path(sys.executable)),
                    witness=identity(root / 'lean' / sigops_mutations.WITNESS),
                    patch=identity(patch), module=identity(case / selected.name),
                    baselineLeanSha256='baseline', mutantLeanSha256='mutant',
                    changes=[dict(path='lean/' + edit.path,
                                  before=hashlib.sha256(source.encode()).hexdigest(),
                                  after=hashlib.sha256(apply_edit(source, edit).encode()).hexdigest())],
                    compiledArtifacts=[identity(p) for p in sorted((case / 'compiled').rglob('*')) if p.is_file()],
                    leanPath=str(overlay), actual=copy.deepcopy(sigops_mutations.WANTED),
                    launches=[dict(label='compile-' + Path(edit.path).with_suffix('').as_posix().replace('/', '-'),
                                   command=[sys.executable, f'--root={sandbox}', '-o',
                                            str(overlay / Path(edit.path).with_suffix('.olean')),
                                            str(sandbox / edit.path)], exitCode=0, timedOut=False,
                                   stdout=identity(compile_stdout), stderr=identity(compile_stderr)),
                              dict(label='execute', command=[sys.executable, '--run',
                                                            str(sandbox / sigops_mutations.WITNESS)],
                                   exitCode=0, timedOut=False,
                                   stdout=identity(stdout), stderr=identity(stderr))]))
            sigops_mutations.check_refactors(root, out, rows)
            variants = [rows[:-1], copy.deepcopy(rows), copy.deepcopy(rows), copy.deepcopy(rows),
                        copy.deepcopy(rows)]
            variants[1][0]['actual']['pushed'] = 1
            variants[2][0]['launches'][0]['timedOut'] = True
            variants[3][0]['changes'][0]['after'] = variants[3][0]['changes'][0]['before']
            variants[4][0]['launches'][0]['command'][-1] = 'pristine-source'
            for bad in variants:
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    sigops_mutations.check_refactors(root, out, bad)
            first = Path(rows[0]['compiledArtifacts'][0]['path'])
            first.write_text('substituted')
            with self.assertRaises(ValueError):
                sigops_mutations.check_refactors(root, out, rows)

    def test_toml_comments_and_quoted_hash(self):
        self.check_source('name = "#native" # operation\n', name='Cargo.toml', marker='name = "#native"')
        with self.assertRaises(inventory.NativeSemanticsError):
            self.check_source('# name = "native"\n', name='Cargo.toml', marker='name = "native"')

    def test_rust_attribute_is_not_a_comment(self):
        self.check_source('#[cfg(not(feature = "comparison-interpreter"))]\n    libzcash_script::CxxInterpreter',
                          name='adapter.rs',
                          marker='#[cfg(not(feature = "comparison-interpreter"))]\n libzcash_script::CxxInterpreter')


if __name__ == '__main__':
    unittest.main()
