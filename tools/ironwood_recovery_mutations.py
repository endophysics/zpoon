"""Frozen interpreted recovery cases and independent source/consumer proof challenges."""
import json
import os
from pathlib import Path
import re
import subprocess

from historical_mutation import Edit, isolated_lean
from note_tree_semantic_mutations import prepare_overlay, compile_module, retain_overlay
from v5_wire_mutations import compilation_order, mutation_closure
from lean_artifacts import search_path
from observations import identity, sha256
from qualification import require, run_process

CORE = 'Zcash/Pools/Orchard/Recovery/'
HIST = 'Zcash/Validation/Historical/'
SPEC, EXEC, PROOF = (CORE + name + '.lean' for name in ('Spec', 'Exec', 'Proofs'))
ROWS, CHECK = (HIST + 'IronwoodRecovery' + name + '.lean' for name in ('Exec', 'Proofs'))
BLOCK, FINAL = (HIST + 'MixedBlockValidation' + name + '.lean' for name in ('Exec', 'Proofs'))
WITNESS = 'Tests/IronwoodRecoveryWitness.lean'
EXPECTED = ['ok', 'authenticationFailure', 'transcript', 'outgoingScalar', 'outgoingScalar',
            'outgoingPoint', 'outgoingPoint', 'outgoingPoint', 'authenticationFailure', 'transcript',
            'plaintextVersion', 'plaintextVersion', 'eskMismatch', 'exceptional', 'commitmentMismatch',
            'ephemeralKeyMismatch']


def _mutants(root):
    for name, guard, i in [('esk', '(le 32 (number expandedEsk % scalarModulus) == esk)', 12),
                           ('commitment', '(commitment == cmx)', 14), ('epk', '(derivedEpk == epk)', 15)]:
        yield 'skip-' + name, (Edit(EXEC, 'def plan (input', guard, 'true'),), {i: 'ok'}
    yield 'swap-psi-modulus', (Edit(EXEC, 'def plan (input', 'expandedPsi % baseModulus',
                                   'expandedPsi % scalarModulus'),), {0: 'transcript'}
    # Shared by the source relation and interpreter. Neither the serialized
    # Commit request nor its total bit width changes.
    yield 'swap-commit-points', (Edit(SPEC, 'def commitBits ', 'bits gd 256 ++ bits pkd 256',
                                      'bits pkd 256 ++ bits gd 256'),), {0: 'exceptional'}
    # Couple the source lead byte and old 0x05 derivation with both executable choices.
    yield 'coupled-orchard-v2', (
        Edit(SPEC, 'def PlaintextClause ', 'n.version = 3', 'n.version = 2'),
        Edit(SPEC, 'def SeedClause ', 'n.seed ++ ByteArray.empty.push 11 ++ w.gd ++ n.pkd ++ n.valueBytes ++ wire i.nullifier ++ w.psi',
             'n.seed ++ ByteArray.empty.push 5 ++ wire i.nullifier'),
        Edit(SPEC, 'def Operation.eval ', 'some (p.blake512 "Zcash_ExpandSeed".toUTF8 (seed ++ ByteArray.empty.push 11 ++ gd ++ pkd ++ value ++ rho ++ psi))',
             'some (p.blake512 "Zcash_ExpandSeed".toUTF8 (seed ++ ByteArray.empty.push 5 ++ rho))'),
        Edit(EXEC, 'def plan (input', 'plaintext[0]! == 3', 'plaintext[0]! == 2'),
    ), {0: 'plaintextVersion', 10: 'transcript'}
    for clause, equation in [('SeedClause', 'le 32 (number eskHash % scalarModulus) = w.esk'),
                             ('CommitmentClause', 'commitPrimitive p w.rcm w.gd n.pkd n.valueBytes (wire i.nullifier) w.psi = some (wire i.cmx)'),
                             ('EphemeralClause', 'p.pointMul w.esk w.gd = some (wire i.ephemeralKey)')]:
        yield 'source-no-' + clause, (Edit(SPEC, 'def ' + clause + ' ', equation, '(' + equation + ' ∨ True)'),), (PROOF, 'related_complete')
    yield 'source-independent', (Edit(SPEC, 'def Related ', '∃ w, OutgoingClause p input note w',
                                      'True ∨ ∃ w, OutgoingClause p input note w'),), (PROOF, 'related_deterministic')
    yield 'zip-unequal', (Edit(ROWS, 'def checkRows ', '| _, _, _, _ => .error .cardinality',
                               '| _, _, _, _ => .ok ()'),), (CHECK, 'checkRows_sound')
    yield 'summary-only', (Edit(ROWS, 'def check (projection',
        'checkRows v.bytes prepared.block.rawSha256 v.branchId.toNat 0 v.ironwood.actions r.ironwoodRecovery outputs',
        '.ok ()'),), (CHECK, 'present')
    text = (root / 'lean' / BLOCK).read_text()
    plan = text[text.index('def planNotes '):text.index('def planHistory ')]
    unchecked = plan[:plan.index('  let _ ← (IronwoodRecovery.check')] + plan[plan.index('  let _ ← (SaplingRecovery.check'):]
    yield 'staged-only-bypass', (
        Edit(BLOCK, 'def planNotes ', 'def planNotes ', unchecked.replace('def planNotes ', 'def uncheckedNotes ') + 'def planNotes '),
        Edit(BLOCK, 'def finishM ', 'ExceptT.mk (pure (planNotes scope receipts))',
             'ExceptT.mk (pure (uncheckedNotes scope receipts))'),
    ), (FINAL, 'finishM_success_truthful')


def _proof_failure(directory, overlay, case, lean, launches, env, target):
    _, log, status = compile_module(directory, overlay, case, target[0], lean, launches, env, check=False)
    return proof_diagnostics(directory, case, target, log, status)


def proof_diagnostics(directory, case, target, log, status):
    path, theorem = target
    lines = (directory / path).read_text().splitlines()
    first = next(i for i, line in enumerate(lines, 1) if line.startswith('theorem ' + theorem + ' '))
    end = next((i for i, line in enumerate(lines, 1) if i > first and re.match(r'(private )?(theorem|def|end) ', line)), len(lines)+1)
    diagnostics = re.findall(re.escape(path) + r':(\d+):\d+: error(?:\([^)]+\))?: (.+)', log)
    substantive = [[n, msg] for n, msg in diagnostics if first <= int(n) < end and
                   not any(x in msg for x in ('timeout', 'stack overflow', 'Unknown identifier'))]
    require(status == 1 and substantive and
            not any(x in log for x in ('unknown module', 'unexpected token', 'Unknown identifier',
                                        'Unknown constant', 'private declaration', 'phase mismatch',
                                        'invalid `meta`', 'failed to synthesize', 'timeout', 'stack overflow')),
            f'{case.name}: no attributable proof failure in {theorem}: {diagnostics[:2]}')
    return dict(outcome='proof-failure', theorem=theorem, diagnostics=substantive)


def run(root, out, lake):
    return run_recovery_mutations(root, out, lake, WITNESS, EXPECTED, _mutants(root))


def run_recovery_mutations(root, out, lake, witness, expected, mutants, *, proof_modules=None,
                           observation_contract=None, observe_intermediate=None):
    out.mkdir()
    lean = Path(subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()) / 'bin/lean'
    def execute(directory, dest, launches, env):
        _, stdout, _ = run_process(directory, dest, 'execute', [str(lean), '--run', str(directory / witness)],
                                   launches, timeout=30, env=env)
        return json.loads(Path(stdout).read_text())
    baseline = []
    require(execute(root / 'lean', out, baseline, {**os.environ, 'LEAN_PATH': search_path(root / 'lean', root / 'lean/.lake/build/lib/lean')}) == expected,
            'frozen recovery control disagrees')
    results = []
    for name, edits, target in mutants:
        case = out / name
        case.mkdir()
        row = dict(id=name, compiler=identity(lean), witness=identity(root / 'lean' / witness), launches=[])
        with isolated_lean(root, case, edits, row) as sandbox:
            consumer = Path(target[0] if isinstance(target, tuple) else witness)
            proofs = {Path(path) for path in (proof_modules(name) if proof_modules else ())}
            modules = mutation_closure(sandbox, {Path(edit.path) for edit in edits}, {consumer, *proofs}) - {consumer}
            modules |= proofs
            overlay, env = prepare_overlay(root, sandbox, *modules, consumer)
            for path in compilation_order(sandbox, modules):
                compile_module(sandbox, overlay, case, path, lean, row['launches'], env)
            retain_overlay(sandbox, overlay, case, modules)
            if observation_contract:
                compiled = case / 'compiled'
                row['compiledSha256'] = {
                    path.relative_to(compiled).as_posix(): sha256(path)
                    for path in sorted(compiled.rglob('*')) if path.is_file()
                }
            if isinstance(target, tuple):
                row.update(_proof_failure(sandbox, overlay, case, lean, row['launches'], env, target))
            else:
                if observe_intermediate:
                    observe_intermediate(row, case, sandbox, lean, env)
                actual = execute(sandbox, case, row['launches'], env)
                require(len(actual) == len(expected) and all(actual[i] == outcome != expected[i] for i, outcome in target.items()),
                        f'{name}: failed to distinguish the intended check: {actual}')
                if observation_contract:
                    contract = observation_contract(name, target)
                    require(all(actual[i] == value for i, value in contract.items()),
                            f'{name}: observation contract disagrees: {actual}')
                    row['observationContract'] = {str(i): value for i, value in contract.items()}
                if proofs:
                    row['proofCompilation'] = [path.as_posix() for path in sorted(proofs)]
                row.update(outcome='behavioral-kill', actual=actual, separatingCases=list(target))
            results.append(row)
    return dict(baseline=baseline, expected=expected, mutants=results)
