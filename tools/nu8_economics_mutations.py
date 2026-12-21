"""Scoped NU8 economic mutation campaign against original Lean artifacts.

Only locally rebuilt modules are placed before the original private artifacts.
The executable experiments deliberately omit their correspondence proofs; proof
experiments compile unmodified independent laws separately. No mutant is used
as evidence about the unmodified system.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import nu8_economics_cases

PREFIX = 'Zcash.Experimental.NU8.'
EXEC = PREFIX + 'Economics.Exec'
STREAMS = PREFIX + 'Economics.Streams'
BATCH = PREFIX + 'Fees.BatchExec'
RECOVERY = PREFIX + 'Economics.Recovery'
RECOVERY_PROOFS = PREFIX + 'Economics.RecoveryProofs'
PROBE = 'Zcash.Runtime.NU8EconomicsProbe'


def _hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _path(module):
    return Path(*module.split('.')).with_suffix('.lean')


def _save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n')


def _replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError('mutation anchor is not unique: ' + old)
    return text.replace(old, new, 1)


def _run(command, cwd, env, payload=None):
    try:
        p = subprocess.run(command, cwd=cwd, env=env, input=payload, text=True,
                           capture_output=True, timeout=180)
        return {'returncode': p.returncode, 'stdout': p.stdout, 'stderr': p.stderr}
    except subprocess.TimeoutExpired:
        return {'returncode': None, 'stdout': '', 'stderr': '', 'timeout': True}
    except OSError as e:
        return {'returncode': None, 'stdout': '', 'stderr': type(e).__name__, 'operational': True}


def _decode(p, ids):
    if p.get('timeout'):
        return None, 'timeout'
    if p.get('operational') or p['returncode'] != 0:
        return None, 'operational_refusal'
    try:
        rows = [json.loads(line) for line in p['stdout'].splitlines()]
        if [r['id'] for r in rows] != ids:
            raise ValueError('wrong response identities')
        return rows, None
    except (ValueError, KeyError, TypeError):
        return None, 'operational_refusal'


def _targeted_error(diagnostic, filename, start, end):
    return any(filename + ':' + str(n) + ':' in line and 'error:' in line
               for line in diagnostic.splitlines() for n in range(start, end))


def run(root, directory):
    root, directory = Path(root).resolve(), Path(directory).absolute()
    directory.mkdir(parents=True, exist_ok=True)
    if any(directory.iterdir()):
        raise ValueError('mutation directory must be empty')
    leanroot = root / 'lean'
    probe = leanroot / '.lake/build/bin/nu8_economics_probe'
    native = root / 'artifacts/nu8-economics-native/pinned-production/debug/shielded-native'
    fixture = root / 'artifacts/nu8-economics-native/fixture.json'
    metadata = {'scope': 'experimental NU8; source, execution, coupled accounting and composition; no public promotion',
                'originalArtifacts': 'lean/.lake/build/lib/lean', 'probe': 'lean/.lake/build/bin/nu8_economics_probe',
                'native': 'artifacts/nu8-economics-native/pinned-production/debug/shielded-native',
                'fixture': 'artifacts/nu8-economics-native/fixture.json',
                'reuse': 'Unchanged imports use original private artifacts; only explicitly named targets are rebuilt. Native recovery is real.',
                'dependenciesByRole': {
                    'baseline': ['compiled nu8_economics_probe', 'pinned shielded-native', 'genuine fixture', 'independent cases'],
                    'source': ['original Streams source and future_eq law', 'original imported Lean artifacts'],
                    'execution': ['mutated BatchExec', 'original BatchSpec and occurrence credits', 'original imported Lean artifacts'],
                    'coupled_accounting': ['mutated BatchExec', 'original BatchSpec and independent coordinates and issued total', 'original imported Lean artifacts'],
                    'recovery_matching': ['mutated Recovery', 'original RecoveryProofs', 'original imported Lean artifacts'],
                    'composition': ['mutated Exec', 'original finish_iff law', 'original imported Lean artifacts']},
                'limits': 'Settlement execution uses a focused witness without rebuilding correspondence proofs; proof failures are separately classified, never treated as behavioral kills.'}
    for name, p in [('probeSha256', probe), ('nativeSha256', native), ('fixtureSha256', fixture)]:
        if not p.is_file():
            result = {'metadata': metadata,
                      'baseline': 'missing_native_input' if name in ('nativeSha256', 'fixtureSha256') else 'operational_refusal',
                      'results': [], 'missing': name}
            _save(directory / 'summary.json', result)
            return result
        metadata[name] = _hash(p)
    cases = {i: (q, expected) for i, _, q, expected in nu8_economics_cases.cases(json.loads(fixture.read_text()))}
    ids = ['economic-funded-v7', 'economic-direct-v7', 'economic-direct-missing',
           'economic-v7-genuine-ironwood', 'economic-recovery-commitment']
    payload = ''.join(json.dumps({'request': cases[i][0], 'mode': 'observed', 'reply': None}, separators=(',', ':')) + '\n' for i in ids)
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH')}
    original = _run([str(probe), str(native)], root, env, payload)
    baseline, problem = _decode(original, ids)
    if problem is None:
        for ident, observed in zip(ids, baseline):
            if observed['pure'] != cases[ident][1] or observed['staged'] != cases[ident][1]:
                problem = 'baseline_mismatch'
                break
    public_original = {k: (v.replace(str(root), '<root>') if isinstance(v, str) else v)
                       for k, v in original.items()}
    _save(directory / 'baseline.json', {'cases': ids, 'process': public_original,
                                        'classification': problem or 'reproduced'})
    if problem:
        result = {'metadata': metadata, 'baseline': problem, 'results': []}
        _save(directory / 'summary.json', result)
        return result
    results = []
    source_hashes = {m: _hash(leanroot / _path(m)) for m in (EXEC, STREAMS, BATCH, RECOVERY, RECOVERY_PROOFS, PROBE)}
    metadata['sourceSha256'] = source_hashes
    with tempfile.TemporaryDirectory(prefix='nu8-economics-mutants-') as tmp:
        temp = Path(tmp)
        overlay = temp / 'lean'
        shutil.copytree(leanroot / '.lake/build/lib/lean', overlay, copy_function=os.link)
        for rel in ('fixtures/nu8-economics/configured-regtest-nu8-funded.json',
                    'fixtures/nu8-economics/configured-regtest-nu8-direct.json'):
            dst = temp / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / rel, dst)
        path = str(overlay) + os.pathsep + str(leanroot / '.lake/build/lib/lean')
        env['LEAN_PATH'] = path
        lean_command = shutil.which('lean')
        lean = None
        if lean_command:
            prefix = _run([lean_command, '--print-prefix'], leanroot, env)
            if prefix['returncode'] == 0:
                lean = str(Path(prefix['stdout'].strip()) / 'bin/lean')
        if not lean:
            result = {'metadata': metadata, 'baseline': 'reproduced', 'results': [], 'error': 'missing Lean compiler'}
            _save(directory / 'summary.json', result)
            return result
        def restore(module):
            target = overlay / _path(module)
            original_base = leanroot / '.lake/build/lib/lean' / _path(module)
            for suffix in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean', '.c'):
                dst = target.with_suffix(suffix)
                dst.unlink(missing_ok=True)
                src = original_base.with_suffix(suffix)
                if src.is_file():
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    os.link(src, dst)

        def compile_module(module, text):
            target = overlay / _path(module)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
            for suffix in ('.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig', '.ilean', '.c'):
                target.with_suffix(suffix).unlink(missing_ok=True)
            return _run([lean, '-R', str(overlay), '-o', str(target.with_suffix('.olean')), str(target)], leanroot, env)
        def clean(p):
            return {k: (v.replace(str(temp), '<overlay>').replace(str(root), '<root>') if isinstance(v, str) else v)
                    for k, v in p.items()}
        # Check the real composition against its original finish_iff law.
        # This avoids pretending that a failure of the Lean interpreter to
        # load non-exposed native runtime functions is a mutation kill.
        exec_source = (leanroot / _path(EXEC)).read_text()
        pristine_compile = compile_module(EXEC, exec_source)
        _save(directory / 'composition-baseline.json',
              {'classification': 'reproduced' if pristine_compile['returncode'] == 0 else
               ('timeout' if pristine_compile.get('timeout') else 'baseline_mismatch'),
               'compile': clean(pristine_compile)})
        changed = _replace(exec_source,
                           'if paid c.schedule.required c.prepared.proposal.rows then return ⟨c,r⟩',
                           'if true then return ⟨c,r⟩')
        built = compile_module(EXEC, changed)
        diagnostic = built['stdout'] + built['stderr']
        start = next(i for i, line in enumerate(changed.splitlines(), 1) if line.startswith('theorem finish_iff'))
        end = next(i for i, line in enumerate(changed.splitlines(), 1) if line.startswith('theorem finish_complete'))
        if pristine_compile['returncode'] != 0:
            classification = 'baseline_mismatch'
        elif built.get('timeout'):
            classification = 'timeout'
        elif built['returncode'] == 0:
            classification = 'survived'
        elif _targeted_error(diagnostic, 'Exec.lean', start, end):
            classification = 'targeted_proof_kill'
        else:
            classification = 'unrelated_proof_or_compile_failure'
        record = {'id': 'composition-drop-payout', 'kind': 'composition',
                  'witness': 'original finish_iff payout satisfaction law',
                  'classification': classification, 'changedModule': EXEC, 'compile': clean(built)}
        (directory / record['id']).mkdir()
        _save(directory / record['id'] / 'result.json', record)
        results.append({k: record[k] for k in ('id', 'kind', 'witness', 'classification', 'changedModule')})
        restore(EXEC)
        # An independently evaluated settlement witness exercises the real
        # BatchExec definition, not an imitation of the accounting function.
        # The second value is calculated from the original deposit occurrence.
        test = overlay / 'SettlementWitness.lean'
        test.write_text('''import Zcash.Experimental.NU8.Fees.BatchExec
import Zcash.Runtime.Historical.Protocol
open Lean Zcash.Experimental.NU8.Fees Zcash.Accounting.PoolEffects
open Zcash.Runtime.Historical
def main : IO Unit := do
  let text ← IO.FS.readFile "fixtures/nu8-economics/configured-regtest-nu8-funded.json"
  let j ← IO.ofExcept (Json.parse text)
  let co ← IO.ofExcept (j.getObjVal? "consensus" >>= Protocol.decodeConsensus)
  let cut : Cut := ⟨"", "", none, 0, ByteArray.empty, 0, 0⟩
  let f : Funding := ⟨cut, 100, [(0, 10), (1, 8)]⟩
  let b : Balances := ⟨Deltas.zero, 20, 30⟩
  match settleBy co b f (fun (_ : Unit) => Deltas.zero) [] with
  | none => IO.println "refused"
  | some out =>
    IO.println s!"{out.deferred},{out.fdldf},{out.issued}"
''')
        def witness():
            return _run([lean, '-R', str(overlay), '--run', str(test)], root, env)
        unit_baseline = witness()
        unit_baseline_class = ('reproduced' if unit_baseline['returncode'] == 0 and
                               unit_baseline['stdout'].strip() == '30,38,68' else
                               ('timeout' if unit_baseline.get('timeout') else 'baseline_mismatch'))
        _save(directory / 'settlement-baseline.json',
              {'classification': unit_baseline_class, 'execution': clean(unit_baseline),
               'independentExpected': {'deferred': 30, 'fdldf': 38, 'issued': 68}})
        batch_source = (leanroot / _path(BATCH)).read_text()
        mutants = [
            ('execution-fdldf-credit-omitted', False),
            ('coupled-fdldf-and-narrowed-total', True),
        ]
        for name, coupled in mutants:
            dst = directory / name
            dst.mkdir()
            changed = _replace(batch_source, 'let other := credit f.deposits 1', 'let other := 0')
            if coupled:
                changed = _replace(changed, 'if f.total = d + other ∧ issuedOk co out',
                                   'if credit f.deposits 0 = d + other ∧ issuedOk co out')
            built = compile_module(BATCH, changed)
            observed = None
            if unit_baseline_class != 'reproduced':
                classification = unit_baseline_class
            elif built.get('timeout'):
                classification = 'timeout'
            elif built['returncode'] != 0:
                classification = 'unrelated_proof_or_compile_failure'
            else:
                observed = witness()
                if observed.get('timeout'):
                    classification = 'timeout'
                elif observed['returncode'] != 0:
                    classification = 'operational_refusal'
                elif observed['stdout'].strip() == '30,30,60':
                    classification = 'behavioral_kill'
                elif observed['stdout'].strip() == 'refused':
                    # Original valid positive was accepted; this is a semantic
                    # refusal, not an operational or provider failure.
                    classification = 'behavioral_kill'
                elif observed['stdout'].strip() == '30,38,68':
                    classification = 'survived'
                else:
                    classification = 'unexpected_observation'
            record = {'id': name, 'kind': 'coupled_accounting' if coupled else 'execution',
                      'witness': 'original occurrence credits (10,8), independent after coordinates and issued sum',
                      'classification': classification, 'changedModule': BATCH,
                      'compile': clean(built), 'execution': clean(observed) if observed else None}
            _save(dst / 'result.json', record)
            results.append({k: record[k] for k in ('id', 'kind', 'witness', 'classification', 'changedModule')})
        # Remove the mutant before any unrelated proof experiment.
        restore(BATCH)
        restore(EXEC)
        # Keep the original recovery theorem unchanged, and mutate the actual
        # action/ordinal matching in checkRows. An unrelated elaboration error
        # is deliberately not counted as a proof kill.
        recovery_proof_source = (leanroot / _path(RECOVERY_PROOFS)).read_text()
        recovery_baseline = compile_module(RECOVERY_PROOFS, recovery_proof_source)
        _save(directory / 'recovery-proof-baseline.json', {'compile': clean(recovery_baseline),
              'classification': 'reproduced' if recovery_baseline['returncode'] == 0 else
              ('timeout' if recovery_baseline.get('timeout') else 'baseline_mismatch')})
        recovery_source = (leanroot / _path(RECOVERY)).read_text()
        changed_recovery = _replace(recovery_source, 't.actionIndex = index ∧',
                                    't.actionIndex = t.actionIndex ∧')
        built = compile_module(RECOVERY, changed_recovery)
        proof_run = None
        if recovery_baseline['returncode'] != 0:
            classification = 'baseline_mismatch'
        elif built.get('timeout'):
            classification = 'timeout'
        elif built['returncode'] != 0:
            classification = 'unrelated_proof_or_compile_failure'
        else:
            proof_run = compile_module(RECOVERY_PROOFS, recovery_proof_source)
            diagnostic = proof_run['stdout'] + proof_run['stderr']
            if proof_run.get('timeout'):
                classification = 'timeout'
            elif proof_run['returncode'] == 0:
                classification = 'survived'
            else:
                classification = 'unrelated_proof_or_compile_failure'
                # The checkRows soundness proof extracts the original index.
                if _targeted_error(diagnostic, 'RecoveryProofs.lean', 60, 110):
                    classification = 'targeted_proof_kill'
        record = {'id': 'recovery-match-wrong-index', 'kind': 'recovery_matching',
                  'witness': 'original checkRows action-index source law',
                  'classification': classification, 'changedModule': RECOVERY,
                  'compile': clean(built), 'proof': clean(proof_run) if proof_run else None}
        (directory / record['id']).mkdir()
        _save(directory / record['id'] / 'result.json', record)
        results.append({k: record[k] for k in ('id', 'kind', 'witness', 'classification', 'changedModule')})
        for module in (RECOVERY, RECOVERY_PROOFS):
            restore(module)
        # Source relation itself is altered while its pre-existing independent
        # executable/source correspondence theorem is retained.
        name = 'source-future-omitted'
        dst = directory / name
        dst.mkdir()
        original_streams = (leanroot / _path(STREAMS)).read_text()
        source_baseline = compile_module(STREAMS, original_streams)
        _save(directory / 'source-proof-baseline.json',
              {'classification': 'reproduced' if source_baseline['returncode'] == 0 else
               ('timeout' if source_baseline.get('timeout') else 'baseline_mismatch'),
               'compile': clean(source_baseline)})
        changed = _replace(original_streams,
                           '(fun s => decide (Redirect co h s))).map\n    (sourceFundingShare subsidy)).sum',
                           '(fun s => decide (Redirect co h s))).map\n    (fun _ => 0)).sum')
        proof = compile_module(STREAMS, changed)
        diagnostic = proof['stdout'] + proof['stderr']
        if source_baseline['returncode'] != 0:
            classification = 'baseline_mismatch'
        elif proof.get('timeout'):
            classification = 'timeout'
        elif proof['returncode'] == 0:
            classification = 'survived'
        elif _targeted_error(diagnostic, 'Streams.lean',
                             next(i for i, line in enumerate(changed.splitlines(), 1)
                                  if 'theorem future_eq' in line),
                             next(i for i, line in enumerate(changed.splitlines(), 1)
                                  if 'theorem payments_eq' in line)):
            classification = 'targeted_proof_kill'
        else:
            classification = 'unrelated_proof_or_compile_failure'
        record = {'id': name, 'kind': 'source', 'witness': 'original future_eq source/executable law',
                  'classification': classification, 'changedModule': STREAMS, 'compile': clean(proof)}
        _save(dst / 'result.json', record)
        results.append({k: record[k] for k in ('id', 'kind', 'witness', 'classification', 'changedModule')})
    result = {'metadata': metadata, 'baseline': 'reproduced', 'results': results}
    _save(directory / 'summary.json', result)
    return result
