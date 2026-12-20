"""Isolated Sapling source, consumer and behavioral challenges."""
import difflib
import hashlib
import re
from pathlib import Path

from historical_mutation import Edit, apply_edit
from ironwood_recovery_mutations import proof_diagnostics, run_recovery_mutations
from lean_artifacts import module_files
from observations import sha256
from qualification import run_process
from review_transport import archive_files, load, require
from v5_wire_mutations import compilation_order, mutation_closure

CORE = 'Zcash/Pools/Sapling/Recovery/'
HIST = 'Zcash/Validation/Historical/'
SPEC, EXEC, PROOF = (CORE + name + '.lean' for name in ('Spec', 'Exec', 'Proofs'))
ROWS, CHECK = (HIST + 'SaplingRecovery' + name + '.lean' for name in ('Exec', 'Proofs'))
BLOCK, FINAL = (HIST + 'MixedBlockValidation' + name + '.lean' for name in ('Exec', 'Proofs'))
WITNESS = 'Tests/SaplingRecoveryWitness.lean'
AUDIT = 'Tests/SaplingRecovery.lean'
CHAIN = 'Zcash/Chain/Historical/SaplingRecoveryProofs.lean'
EXPECTED = ['ok', 'authenticationFailure', 'transcript', 'outgoingScalar', 'ok', 'outgoingPoint', 'outgoingPoint',
            'authenticationFailure', 'transcript', 'plaintextVersion', 'transcript', 'eskMismatch', 'exceptional',
            'commitmentMismatch', 'ephemeralKeyMismatch']


def mutants(root):
    for name, guard, i in [('esk', '(le 32 (number expandedEsk % scalarModulus) == esk)', 11),
                           ('commitment', '(commitment == cmu)', 13), ('epk', '(derivedEpk == epk)', 14)]:
        yield 'skip-' + name, (Edit(EXEC, 'def plan (input', guard, 'true'),), {i: 'ok'}
    yield 'agreement-without-cofactor', (Edit(EXEC, 'def plan (input', '8 * number esk', 'number esk'),), {0: 'outgoingPoint'}
    # Change the mathematical and operational OCK and the echoed request together.
    # The independent fixed decryption key (in the unmodified witness) must not follow.
    edits = []
    for path, decl, before in [
        (SPEC, 'def Operation.input ', '"Zcash_Derive_ock".toUTF8 ++ zeros 32 ++ cv ++ cmu ++ epk'),
        (SPEC, 'def Operation.eval ', 'some (hash256 ockPersonal (zeros 32 ++ cv ++ cmu ++ epk))'),
        (SPEC, 'def OutgoingClause ', 'zeros 32 ++ wire i.cv ++ wire i.cmu ++ wire i.ephemeralKey'),
        (EXEC, 'def Operation.actual ', 'some (hash256Exec ockPersonal (zeros 32 ++ cv ++ cmu ++ epk))'),
        (EXEC, 'def Operation.localCheck ', 'out == hash256Exec ockPersonal (zeros 32 ++ cv ++ cmu ++ epk)')]:
        edits.append(Edit(path, decl, before, before.replace('cv ++ cmu', 'cmu ++ cv').replace(
            'wire i.cv ++ wire i.cmu', 'wire i.cmu ++ wire i.cv')))
    # Repair the local proof witness to describe the coupled semantics; theorem
    # statements and the independent decryption key remain unchanged.
    edits.append(Edit(PROOF, 'theorem run_sound ', 'zeros 32 ++ wire input.cv ++ wire input.cmu',
                      'zeros 32 ++ wire input.cmu ++ wire input.cv'))
    yield 'coupled-ock-preimage', tuple(edits), {0: 'authenticationFailure'}
    clause = 'p.commit w.rcm w.gd n.pkd n.valueBytes = some (wire i.cmu)'
    yield 'source-no-commitment', (Edit(SPEC, 'def CommitmentClause ', clause, '(' + clause + ' ∨ True)'),), (PROOF, 'related_complete')
    yield 'summary-only', (Edit(ROWS, 'def check (projection',
        'checkRows v prepared.block.rawSha256 0 (componentOf v).outputs r.saplingRecovery outputs', '.ok ()'),), (CHECK, 'present')
    text = (root / 'lean' / BLOCK).read_text()
    plan = text[text.index('def planNotes '):text.index('def planHistory ')]
    unchecked = plan[:plan.index('  let _ ← (SaplingRecovery.check')] + plan[plan.index('  pure ⟨selected, inputs, native⟩'):]
    yield 'staged-only-bypass', (
        Edit(BLOCK, 'def planNotes ', 'def planNotes ', unchecked.replace('def planNotes ', 'def uncheckedNotes ') + 'def planNotes '),
        Edit(BLOCK, 'def finishM ', 'ExceptT.mk (pure (planNotes scope receipts))',
             'ExceptT.mk (pure (uncheckedNotes scope receipts))'),
    ), (FINAL, 'finishM_success_truthful')
    funding = 'theorem AcceptedBundle.fundingAt (bundle : AcceptedBundle p raw result v r)'
    yield 'opaque-modern-premise', (Edit(CHAIN, funding, funding, funding + '''
    (native : HistoricalPrimitives)
    (_opaque : native.coinbaseRecovery
      (nextNativeContext raw result.prepared.before result.prepared.block result.prepared.era) 0 =
      some result.completion.recovered)'''),), (AUDIT, 'AcceptedBundle.fundingAt')
    guard = 'if nu8Preflight state then\n    pure (.error (.prepare (.unsupported .nu8)))'
    yield 'staged-cutoff-bypass', (Edit(BLOCK, 'def prepareExactM ', guard,
        guard.replace('nu8Preflight state', 'false')),), (BLOCK, 'prepareExactM_nu8')


def _diagnose(directory, case, target, log, status):
    if target[0] != AUDIT:
        return proof_diagnostics(directory, case, target, log, status)
    line, = [i for i, text in enumerate((directory / AUDIT).read_text().splitlines(), 1) if text == 'run_cmd do']
    errors = re.findall(re.escape(AUDIT) + r':(\d+):\d+: error(?:\([^)]+\))?: (.+)', log)
    expected = 'whole native premise reached: Zcash.Primitives.Historical.HistoricalPrimitives.coinbaseRecovery'
    require(status == 1 and errors == [(str(line), expected)] and log.count(': error') == 1,
            f'{case.name}: wrong private premise diagnostic: {errors[:2]}')
    return dict(outcome='integrity-detection', theorem=target[1], diagnostics=[[str(line), expected]])


def proof_modules(name):
    return (PROOF,) if name == 'coupled-ock-preimage' else ()


def observation_contract(name, target):
    if name == 'coupled-ock-preimage':
        return dict.fromkeys(range(len(EXPECTED)), 'authenticationFailure')
    if name == 'agreement-without-cofactor':
        # The first six negative cases fail before agreement, except zero,
        # whose cofactored and uncofactored scalars coincide.
        return {0: target[0], **{i: EXPECTED[i] for i in range(1, 7)}}
    return {i: target.get(i, value) for i, value in enumerate(EXPECTED)}


def observations_match(name, target, actual):
    contract = observation_contract(name, target)
    return (len(actual) == len(EXPECTED) and
            all(actual[i] == value for i, value in contract.items()) and
            all(actual[i] == value != EXPECTED[i] for i, value in target.items()))


# Same arguments as the independent witness, in an additional program. Ock
# is local: none of the external primitive callbacks should be consulted.
OCK_PROBE = '''import Lean.Data.Json
import Zcash.Pools.Sapling.Recovery.Exec
open Zcash.Pools.Sapling.Recovery Lean

def op : Operation := .Ock (le 32 1) (le 32 6) (le 32 8)
def p : Primitives where
  blake512 := fun _ _ => .empty
  aead := fun _ _ _ _ => none
  pkd := fun _ => none
  mul := fun _ _ => none
  diversify := fun _ => none
  commit := fun _ _ _ _ => none

def bytes (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat
def main : IO Unit := IO.println (toJson (bytes op.input, (op.actual p).map bytes)).compress
'''


def _ock(path):
    personal = b'Zcash_Derive_ock'
    ovk, cv, cmu, epk = (n.to_bytes(32, 'little') for n in (0, 1, 6, 8))
    def derive(msg):
        return hashlib.blake2b(msg, digest_size=32, person=personal).digest()
    wrong = ovk + cmu + cv + epk
    correct = derive(ovk + cv + cmu + epk)
    key = derive(wrong)
    require(key != correct and load(path) == [list(personal + wrong), list(key)], 'wrong OCK intermediate')
    return dict(personalization=personal.decode(), preimage=wrong.hex(), actual=key.hex(), expected=correct.hex())


def _observe(row, case, sandbox, lean, env):
    if row['id'] == 'coupled-ock-preimage':
        probe = case / 'ObserveOck.lean'
        probe.write_text(OCK_PROBE)
        launches = []
        _, log, _ = run_process(sandbox, case, 'ock', [str(lean), '--run', str(probe)], launches, timeout=30, env=env)
        row['intermediate'] = dict(launch=launches[0], observed=_ock(Path(log)))


def run(root, out, lake):
    return run_recovery_mutations(root, out, lake, WITNESS, EXPECTED, mutants(root),
                                  proof_modules=proof_modules, observation_contract=observation_contract,
                                  observe_intermediate=_observe, diagnose=_diagnose)


def check(root, directory, deps, report):
    """Re-derive every edit and classification. Never run retained code."""
    def launch(item, folder, status, sandbox, source=None, *, probe=False):
        if probe:
            label = 'ock'
            args = ['--run', str(Path(deps['output']) / 'mutations' / folder.name / 'ObserveOck.lean')]
        elif source is None:
            label = 'execute'
            args = ['--run', str(sandbox / WITNESS)]
        else:
            label = 'compile-' + source.with_suffix('').as_posix().replace('/', '-')
            args = [f'--root={sandbox}', '-o', str(sandbox / '.lake/build/lib/lean' / source.with_suffix('.olean')),
                    str(sandbox / source)]
        require(item['label'] == label and item['command'] == [deps['lean']['path'], *args] and
                item['timedOut'] is False and type(item['exitCode']) is int and item['exitCode'] == status,
                'wrong mutation command, exit or timeout')
        for stream in ('stdout', 'stderr'):
            path = folder / (label + '.' + stream + '.log')
            require(sha256(path) == item[stream]['sha256'], 'mutation log changed')
        return folder / (label + '.stdout.log')

    baseline, = report['baseline']
    live = Path(deps['root']) / 'lean'
    require(report['expected'] == EXPECTED == load(launch(baseline, directory, 0, live)), 'different recovery baseline')
    ids = []
    for (name, edits, target), item in zip(mutants(root), report['mutants'], strict=True):
        case = directory / name
        require(item['id'] == name and item['compiler'] == deps['lean'] and
                item['witness']['sha256'] == sha256(root / 'lean' / WITNESS), 'foreign mutant/witness')
        changed = {}
        for edit in edits:
            path = root / 'lean' / edit.path
            changed[path] = apply_edit(changed.get(path, path.read_text()), edit)
        patch = ''.join(line for path, text in changed.items() for line in difflib.unified_diff(
            path.read_text().splitlines(keepends=True), text.splitlines(keepends=True),
            f'a/{path.relative_to(root)}', f'b/{path.relative_to(root)}'))
        require(item['changes'] == [dict(path=p.relative_to(root).as_posix(), before=sha256(p),
                    after=hashlib.sha256(changed[p].encode()).hexdigest()) for p in sorted(changed)] and
                (case / 'mutation.diff').read_text() == patch and
                sha256(case / 'mutation.diff') == item['patch']['sha256'], 'substituted mutation')
        consumer = Path(target[0] if isinstance(target, tuple) else WITNESS)
        proofs = {Path(path) for path in proof_modules(name)}
        modules = mutation_closure(root / 'lean', {Path(edit.path) for edit in edits}, {consumer, *proofs}) - {consumer}
        modules |= proofs
        artifacts = {p.as_posix() for m in modules for p in module_files(m.with_suffix('.olean')).values()}
        compiled = case / 'compiled'
        # The cutoff guard and its theorem share one module. The only invocation
        # there must fail; no successfully compiled object may stand in for it.
        require((modules or name == 'staged-cutoff-bypass') and archive_files(compiled) == artifacts and
                item['compiledSha256'] == {p: sha256(compiled / p) for p in sorted(artifacts)},
                'incomplete or changed mutation module groups')
        *builds, last = item['launches']
        sandbox = Path(item['launches'][0]['command'][1].removeprefix('--root='))
        require(sandbox.is_absolute() and sandbox != live and sandbox.name == 'lean', 'not an isolated mutation')
        for build, module in zip(builds, compilation_order(root / 'lean', modules), strict=True):
            launch(build, case, 0, sandbox, module)
        if isinstance(target, tuple):
            log = launch(last, case, 1, sandbox, consumer).read_text()
            expected = _diagnose(root / 'lean', case, target, log, 1)
            require(all(item[k] == v for k, v in expected.items() if k != 'diagnostics') and
                    item['diagnostics'] == expected['diagnostics'],
                    'not an attributable proof failure: ' + name)
        else:
            if name == 'coupled-ock-preimage':
                require((case / 'ObserveOck.lean').read_text() == OCK_PROBE, 'changed OCK probe')
                intermediate = item['intermediate']
                observed = _ock(launch(intermediate['launch'], case, 0, sandbox, probe=True))
                require(observed == intermediate['observed'], 'different OCK observation')
            actual = load(launch(last, case, 0, sandbox))
            contract = observation_contract(name, target)
            require(item['outcome'] == 'behavioral-kill' and item['actual'] == actual and
                    item['separatingCases'] == list(target) and
                    item['observationContract'] == {str(i): value for i, value in contract.items()} and
                    observations_match(name, target, actual) and
                    (not proofs or item.get('proofCompilation') == [path.as_posix() for path in sorted(proofs)]),
                    'wrong separation: ' + name)
        ids.append(name)
    return ids
