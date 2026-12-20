#!/usr/bin/env python3
"""Consumer-visible qualification evidence refusal checks."""
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import seed_qualification as gate
from lean_artifacts import module_files
from observations import identity


class SeedEvidenceTests(unittest.TestCase):
    def test_missing_and_substituted_obligations_are_refused(self):
        observed = {name: {} for name in gate.histories.CASES}
        report = {'cases': [{'id': name} for name in gate.mutations.CASES]}
        gate._inventory(observed, report, gate.EVIDENCE_CASES)
        with self.assertRaises(ValueError):
            gate._inventory({k: v for k, v in observed.items() if k != gate.histories.CASES[0]},
                            report, gate.EVIDENCE_CASES)
        with self.assertRaises(ValueError):
            gate._inventory({**observed, 'foreign-case': {}}, report, gate.EVIDENCE_CASES)
        duplicated = {'cases': report['cases'][:-1] + report['cases'][:1]}
        with self.assertRaises(ValueError):
            gate._inventory(observed, duplicated, gate.EVIDENCE_CASES)
        for name in gate.BOUNDARY_HISTORIES:
            without = {k: v for k, v in observed.items() if k != name}
            for candidate in (without, {**without, 'later-reissuance': {}}):
                with self.subTest(case=name), self.assertRaises(ValueError):
                    gate._inventory(candidate, report, gate.EVIDENCE_CASES)
        for name in gate.BOUNDARY_MUTANTS:
            for replacement in ([], [{'id': 'double-seed'}]):
                cases = [row for item in report['cases'] for row in (replacement if item['id'] == name else [item])]
                with self.subTest(case=name), self.assertRaises(ValueError):
                    gate._inventory(observed, {'cases': cases}, gate.EVIDENCE_CASES)

    def test_resealed_audit_omission_is_refused(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp).resolve()
            deps = {'output': str(output), 'lean': {'path': '/compiler/lean'}}
            stdout = output / 'seed-dependencies.stdout.log'
            stderr = output / 'seed-dependencies.stderr.log'
            stderr.write_text('')
            proofs = ['SEED_PROOF Zcash.Chain.Historical.Seed.' + name +
                      ' 123 axioms [] needs []' for name in gate.AUDITED_CLAIMS]
            def seal(lines):
                stdout.write_text('\n'.join([*lines, 'SEED_GUARDS checked']) + '\n')
                launch = {'label': 'seed-dependencies', 'exitCode': 0, 'timedOut': False,
                          'command': ['/compiler/lean', 'Tests/SeedDependencies.lean'],
                          'stdout': identity(stdout), 'stderr': identity(stderr)}
                (output / 'audit.json').write_text(json.dumps(launch))
            seal(proofs)
            gate._audit(output, deps)
            seal([line for line in proofs if '.modeled_inclusive_supply ' not in line])
            with self.assertRaises(ValueError):
                gate._audit(output, deps)
            seal(proofs[:-1])
            with self.assertRaises(ValueError):
                gate._audit(output, deps)
            seal(proofs[:-1] + proofs[:1])
            with self.assertRaises(ValueError):
                gate._audit(output, deps)

    def test_complete_module_groups_refuse_missing_and_extra_members(self):
        with tempfile.TemporaryDirectory() as temp:
            output = Path(temp)
            directory = output / 'modules'
            for module in gate.MODULES:
                for path in module_files(module).values():
                    target = directory / path
                    target.parent.mkdir(parents=True, exist_ok=True)
                    target.write_bytes(str(path).encode())
            original = gate._modules(output)
            victim = next(iter(original))
            (directory / victim).unlink()
            with self.assertRaises((ValueError, FileNotFoundError)):
                gate._modules(output)
            (directory / victim).write_bytes(victim.encode())
            (directory / 'foreign.olean').write_bytes(b'foreign')
            with self.assertRaises(ValueError):
                gate._modules(output)


if __name__ == '__main__':
    unittest.main()
