#!/usr/bin/env python3
"""Build isolated NU8 mutation challenges against the current source checkout.

Each case copies the complete source dependency cone and the five Lean 4.37.1
companion roles for unchanged imports into a private, single-entry LEAN_PATH.
The changed module and every reverse import in the chosen cone are rebuilt.
No checkout source or shared build artifact is modified. Results distinguish
baseline failures, mutant build failures, proof kills, and survivors.
"""
import argparse
import difflib
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import tomllib

from lean_artifacts import module_files, require_package
from mutation_module_closure import Closure, sysroot_digest

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'Zcash.Experimental.NU8.Acceptance.'
DOMAIN = PREFIX + 'Domain'
STATE = PREFIX + 'State'
ASSEMBLY = PREFIX + 'Assembly'
HEADER = PREFIX + 'Header'
HISTORY = PREFIX + 'History'
READY = PREFIX + 'Ready'
DISCRIMINATORS = {
    'reject-eligible-staged': ('EligibleReject.lean', None),
    'nested-impossible': ('PremiseImpossible.lean', 'impossible'),
    'nested-fixture-only': ('PremiseFixture.lean', 'fixture'),
    'nested-narrow-budget': ('PremiseBudget.lean', 'budget'),
    'nested-output-agreement': ('PremiseOutput.lean', 'outputAgreement'),
    'nested-hidden-validation': ('PremiseHidden.lean', 'hidden'),
}

# (id, changed module, root module, old, new, witness or None, theorem or None)
CASES = [
    ('fixture-only', DOMAIN, DOMAIN,
     'else if a ≤ height then .ok (.modern a) else .ok .historical',
     'else if a ≤ height ∧ height = 600 then .ok (.modern a) else .ok .historical', 'Select', None),
    ('paired-parameter-omission', DOMAIN, DOMAIN,
     'co.pow.maxAdjustDown < UInt32.size ∧ co.exceptions.localFutureSeconds < UInt32.size ∧',
     'co.exceptions.localFutureSeconds < UInt32.size ∧', 'Parameters', None),
    ('activation-cut', DOMAIN, DOMAIN,
     'def ActivationCut (s : State) : Prop := s.profile.consensus.activations.nu8 = some (s.height + 1)',
     'def ActivationCut (s : State) : Prop := s.profile.consensus.activations.nu8 = some s.height', 'Cut', None),
    ('successor-cutoff', DOMAIN, DOMAIN,
     'p.consensus.nu8Stop.all (fun stop => height < stop) = true',
     'p.consensus.nu8Stop.all (fun stop => height ≤ stop) = true', 'Cutoff', None),
    ('capability-as-rejection', DOMAIN, DOMAIN,
     'if enabled p a = false then .error (.deployment (exclusion p a))',
     'if enabled p a = false then .error (.rejected (.policy (.selection .unsupported)))', 'Capability', None),
    ('obsolete-seed', STATE, STATE,
     '0,s.nsmValueBalance,s.prefix⟩',
     '0,s.nsmValueBalance + (s.profile.consensus.nu7.map fun params => params.initialNsmValueBalance).getD 0,s.prefix⟩', 'Seed', None),
    ('dropped-pq-inventory', ASSEMBLY, ASSEMBLY,
     'entries := retainedEntries pool.prepared.proposal.inventory, sprout :=',
     'entries := (retainedEntries pool.prepared.proposal.inventory).filter (fun entry => match entry.2.payload with | .legacy _ => true | .pq _ => false), sprout :=', 'Writes', None),
    ('dropped-fdldf-write', ASSEMBLY, ASSEMBLY,
     'deferredValueBalance := x.balances.deferred, fdldf := x.balances.fdldf,',
     'deferredValueBalance := x.balances.deferred, fdldf := q.before.fdldf,', 'Writes', None),
    ('local-future-permanent', HEADER, PREFIX + 'HeaderProofs',
     '            else .error .timeDeferred',
     '            else .error (.rejected (.header (.context (.rejected .prepare .headerTime))))',
     None, 'Admissible.deferred'),
    ('premature-mmr-reset', HISTORY, PREFIX + 'HistoryProofs',
     'let base := if p.start = s.height + 1 then Frontier.empty else retained',
     'let base := Frontier.empty', None, 'construct_sound'),
    ('reject-all-pure', READY, PREFIX + 'Progress',
     'let _ ← admit q\n  let c ← Economics.prepare sha q',
     'let _ ← (Except.error (domainFailure q) : Except Failure Unit)\n  let c ← Economics.prepare sha q', None, 'issue_progress'),
    ('reject-all-staged', READY, PREFIX + 'Progress',
     'let .ok () := admit q | return .error (domainFailure q)\n  backend.milestone "admitted"',
     'let .ok () := (Except.error (domainFailure q) : Except Failure Unit) | return .error (domainFailure q)\n  backend.milestone "admitted"', None, 'PreparedSource.deferred'),
    ('reject-eligible-staged', READY, PREFIX + 'Progress',
     '| .ok w =>\n      backend.milestone "planned"',
     '| .ok w =>\n      let .ok () := (Except.error (.rejected .payout) : Except Failure Unit) | return .error (.rejected .payout)\n      backend.milestone "planned"', None, 'issue_progress'),
    ('nested-impossible', PREFIX + 'Progress', PREFIX + 'Progress',
     '  obligations : Obligations m q x plan build r\n',
     '  obligations : Obligations m q x plan build r\n  impossible : False\n', 'Premise', None),
    ('nested-fixture-only', PREFIX + 'Progress', PREFIX + 'Progress',
     '  obligations : Obligations m q x plan build r\n',
     '  obligations : Obligations m q x plan build r\n  fixture : q.before.height = 600\n', 'Premise', None),
    ('nested-narrow-budget', PREFIX + 'Progress', PREFIX + 'Progress',
     '  obligations : Obligations m q x plan build r\n',
     '  obligations : Obligations m q x plan build r\n  budget : q.input.job < 1\n', 'Premise', None),
    ('nested-output-agreement', PREFIX + 'Progress', PREFIX + 'Progress',
     '  obligations : Obligations m q x plan build r\n',
     '  obligations : Obligations m q x plan build r\n  outputAgreement : ∀ trees : TreesAt, trees = x.trees\n', 'Premise', None),
    ('nested-hidden-validation', PREFIX + 'Progress', PREFIX + 'Progress',
     'structure Admitted (m : Meaning) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan)\n    (build : Authorization.PQ.Build) (r : Answers) : Prop extends PreparedSource m q x where\n  construction : ConstructibleState m q x\n  obligations : Obligations m q x plan build r\n',
     'def HiddenValidation (q : Scope) : Prop := ∃ b : Backend Id, ∃ t : Ready q, validateM b q = .ok t\n\nstructure Admitted (m : Meaning) (q : Scope) (x : Prescription) (plan : MixedShielded.Plan)\n    (build : Authorization.PQ.Build) (r : Answers) : Prop extends PreparedSource m q x where\n  construction : ConstructibleState m q x\n  obligations : Obligations m q x plan build r\n  hidden : HiddenValidation q\n', 'Premise', None),
]


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


@lru_cache(maxsize=1)
def compiler_identity(prefix):
    return sysroot_digest(prefix)


def relative(module):
    return Path(*module.split('.')).with_suffix('.lean')


def soundness_tactic_repair(text, name):
    """Adapt only proofs whose successful stages the mutation makes unreachable."""
    def replace_proof(text, theorem, endpoint, proof):
        start = text.index('theorem ' + theorem + ' ')
        body = text.index(':= by\n', start) + len(':= by\n')
        finish = text.index(endpoint, body)
        return text[:body] + proof + text[finish:]
    if name == 'reject-all-pure':
        theorem = 'validateGuarded_steps'
        endpoint = '\ntheorem validate_steps'
        proof = '  simp [validateGuarded, bind, Except.bind] at ok\n'
    else:
        theorem = 'validateWithM_steps'
        endpoint = '\nprivate theorem mapped_ok'
        if name == 'reject-eligible-staged':
            proof = ('  simp only [validateWithM,bind,pure,Header.checkM_id] at ok\n'
                     '  split at ok <;> try contradiction\n'
                     '  split at ok <;> try contradiction\n'
                     '  split at ok <;> simp_all\n')
        else:
            proof = '  simp [validateWithM, bind, pure] at ok\n'
    text = replace_proof(text, theorem, endpoint, proof)
    if name == 'reject-all-pure':
        return text
    return replace_proof(text, 'validateM_authorization_agrees',
                         '\nend Zcash.Experimental.NU8.Acceptance',
                         '  simp only [validateBatchM,validateM,validateWithM,bind,pure]\n')


def repair_record(module, original, altered):
    return {'module': module, 'sha256': hashlib.sha256(altered.encode()).hexdigest(),
            'diff': ''.join(difflib.unified_diff(
                original.splitlines(keepends=True), altered.splitlines(keepends=True),
                fromfile=module + '.original', tofile=module + '.mutant'))}


def execute(command, cwd, env, timeout):
    try:
        p = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
        return {'returncode': p.returncode, 'stdout': p.stdout, 'stderr': p.stderr}
    except subprocess.TimeoutExpired as e:
        return {'returncode': None, 'timeout': True, 'stdout': (e.stdout or b'').decode(errors='replace') if isinstance(e.stdout, bytes) else (e.stdout or ''), 'stderr': (e.stderr or b'').decode(errors='replace') if isinstance(e.stderr, bytes) else (e.stderr or '')}


def proof_error(result, source, theorem):
    text = source.read_text()
    match = re.search(r'(?m)^(?:private )?theorem ' + re.escape(theorem) + r'\b', text)
    if not match:
        return False
    start = text.count('\n', 0, match.start()) + 1
    end_match = re.search(r'(?m)^(?:(?:private )?theorem |(?:private )?def |end )', text[match.end():])
    end = text.count('\n', 0, match.end() + end_match.start()) + 1 if end_match else len(text.splitlines()) + 1
    diagnostic = result['stdout'] + result['stderr']
    return any(re.search(r'(?m)^.*' + re.escape(source.name) + r':' + str(line) + r':\d+: error:', diagnostic)
               for line in range(start, end + 1))


def witness_error(result, witness, path):
    diagnostic = result['stdout'] + result['stderr']
    errors = re.findall(r'(?m)^.*' + re.escape(witness + '.lean') +
                        r':(\d+):\d+: error[^\n]*', diagnostic)
    if witness == 'Premise':
        lines = path.read_text().splitlines()
        line = next(i for i, text in enumerate(lines, 1)
                    if '⟨source, construction, obligations⟩' in text)
        return errors == [str(line)]
    return bool(errors)


def discriminator_baseline(name, baseline):
    diagnostic = baseline['stdout'] + baseline['stderr']
    filename, field = DISCRIMINATORS[name]
    errors = re.findall(r'(?m)^.*' + re.escape(filename) + r':\d+:\d+: error[^\n]*', diagnostic)
    expected = 'error: unsolved goals' if field is None else f'error(lean.invalidField): Invalid field `{field}`'
    if field is None and 'Except.error (Failure.rejected Rule.payout)' not in diagnostic:
        return False
    return (baseline['returncode'] not in (0, None) and len(errors) == 1
            and expected in errors[0])


def discriminator_valid(name, baseline, mutant):
    return discriminator_baseline(name, baseline) and mutant['returncode'] == 0


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + '\n')


def case_run(case, output, timeout):
    name, changed, root, old, new, witness, theorem = case
    out = output / name
    out.mkdir()
    record = {'id': name, 'changedModule': changed, 'rootModule': root,
              'witness': witness, 'theorem': theorem, 'classification': 'incomplete'}
    try:
        graph = Closure(ROOT, [root], None)
        affected = graph.affected([changed], [root])
        source = ROOT / 'lean' / relative(changed)
        original = source.read_text()
        if original.count(old) != 1:
            raise ValueError('mutation anchor missing or ambiguous')
        altered = original.replace(old, new, 1)
        repair_module = PREFIX + 'ReadyProofs' if name.startswith('reject-all-') or name == 'reject-eligible-staged' else None
        repair_original = (ROOT / 'lean' / relative(repair_module)).read_text() if repair_module else None
        repair_altered = soundness_tactic_repair(repair_original, name) if repair_module else None
        witness_path = ROOT / 'tests/nu8-deployment' / (witness + '.lean') if witness else None
        discriminator_name = DISCRIMINATORS[name][0] if name in DISCRIMINATORS else None
        discriminator_path = ROOT / 'tests/nu8-deployment' / discriminator_name if discriminator_name else None
        env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH')}
        env['LEAN_NUM_THREADS'] = '2'
        prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT / 'lean', env=env, text=True).strip())
        lean = prefix / 'bin/lean'
        version = subprocess.check_output([str(lean), '--version'], text=True).strip()
        pin = tomllib.loads((ROOT / 'toolchains.lock.toml').read_text())['lean']
        if (pin['release'].lstrip('v') not in version or pin['source_commit'] not in version or
                (ROOT / 'lean/lean-toolchain').read_text().strip() != pin['toolchain']):
            raise ValueError('Lean compiler does not match pinned toolchain')
        record.update({'compilerSha256': digest(lean), 'leanVersion': version,
                       'sysrootSha256': compiler_identity(prefix), 'host': platform.platform(),
                       'sourceSha256': graph.sources, 'affected': affected,
                       'witnessSha256': digest(witness_path) if witness else None,
                       'discriminatorSha256': digest(discriminator_path) if discriminator_path else None,
                       'mutation': {'before': old, 'after': new},
                       'mutatedSourceSha256': hashlib.sha256(altered.encode()).hexdigest(),
                       'soundnessProofTacticRepair': (repair_record(repair_module, repair_original, repair_altered)
                           if repair_module else None)})
        with tempfile.TemporaryDirectory(prefix='nu8-deployment-mutations-') as tmp:
            base = Path(tmp)
            artifact = base / 'closure'
            artifact.mkdir()
            artifact_hashes = {}
            require_package(ROOT / 'lean')
            for module in graph.order:
                cache = ROOT / 'lean/.lake/build/lib/lean'
                src = graph.source_files[module]
                dst = artifact / relative(module)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
                if digest(dst) != graph.sources[module]:
                    raise ValueError('source changed during snapshot: ' + module)
                if module not in affected:
                    artifact_hashes[module] = {}
                    for role, rel in module_files(relative(module).with_suffix('.olean')).items():
                        original_artifact = cache / rel
                        if not original_artifact.is_file():
                            raise ValueError('missing unchanged companion: ' + str(rel))
                        if original_artifact.stat().st_mtime_ns < src.stat().st_mtime_ns:
                            raise ValueError('unchanged companion predates current source: ' + str(rel))
                        dest = artifact / rel
                        shutil.copyfile(original_artifact, dest)
                        artifact_hashes[module][role] = digest(dest)
            for name_, expected in graph.inputs.items():
                dst = base / name_
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / name_, dst)
                if digest(dst) != expected:
                    raise ValueError('embedded input changed: ' + name_)
            record['borrowedCompanions'] = artifact_hashes
            record['embeddedInputs'] = graph.inputs
            env['LEAN_PATH'] = str(artifact)
            target = artifact / relative(changed)
            def build(mutated):
                target.write_text(altered if mutated else original)
                if repair_module:
                    (artifact / relative(repair_module)).write_text(repair_altered if mutated else repair_original)
                for module in affected:
                    for rel in module_files(relative(module).with_suffix('.olean')).values():
                        (artifact / rel).unlink(missing_ok=True)
                steps = []
                for module in affected:
                    src = artifact / relative(module)
                    argv = [str(lean), '-R', str(artifact), '-o', str(src.with_suffix('.olean')), str(src)]
                    result = execute(argv, artifact, env, timeout)
                    step = {'module': module, 'argv': ['<lean>', '-R', '<closure>', '-o', '<closure>/' + str(relative(module).with_suffix('.olean')), '<closure>/' + str(relative(module))], 'result': result}
                    steps.append(step)
                    if result['returncode'] != 0:
                        return steps
                    step['companionSha256'] = {
                        role: digest(artifact / rel)
                        for role, rel in module_files(relative(module).with_suffix('.olean')).items()
                    }
                if witness:
                    local = base / (witness + '.lean')
                    shutil.copyfile(witness_path, local)
                    result = execute([str(lean), str(local)], artifact, env, timeout)
                    steps.append({'module': '<witness>', 'argv': ['<lean>', '<witness>/' + local.name], 'result': result})
                return steps
            pristine = build(False)
            record['baseline'] = pristine
            if not pristine or pristine[-1]['result']['returncode'] != 0:
                record['classification'] = 'baseline-failed'
            else:
                if discriminator_path:
                    discriminator = base / discriminator_path.name
                    shutil.copyfile(discriminator_path, discriminator)
                    record['discriminatorBaseline'] = execute([str(lean), str(discriminator)], artifact, env, timeout)
                mutant = build(True)
                record['mutant'] = mutant
                last = mutant[-1]
                result = last['result']
                if result.get('timeout'):
                    record['classification'] = 'timeout'
                elif result['returncode'] == 0:
                    record['classification'] = 'survived'
                elif witness and last['module'] == '<witness>' and witness_error(result, witness, witness_path):
                    record['classification'] = 'structural-premise-drift' if name.startswith('nested-') else 'witness-proof-kill'
                elif theorem and last['module'] in affected and proof_error(result, artifact / relative(last['module']), theorem):
                    record['classification'] = 'targeted-proof-kill'
                else:
                    record['classification'] = 'unrelated-build-failure'
                if discriminator_path:
                    record['discriminatorMutant'] = execute([str(lean), str(discriminator)], artifact, env, timeout)
                    if not discriminator_valid(name, record['discriminatorBaseline'], record['discriminatorMutant']):
                        record['classification'] = 'discriminator-failed'
            # Diagnostics must not depend on the machine-specific temporary root.
            for key in ('discriminatorBaseline', 'discriminatorMutant'):
                for stream in ('stdout', 'stderr'):
                    if key in record:
                        record[key][stream] = record[key][stream].replace(str(base), '<temporary>').replace(str(ROOT), '<checkout>')
            for run in ('baseline', 'mutant'):
                for step in record.get(run, []):
                    for stream in ('stdout', 'stderr'):
                        step['result'][stream] = step['result'][stream].replace(str(base), '<temporary>').replace(str(ROOT), '<checkout>')
        # A concurrent checkout edit invalidates this source snapshot's claim.
        changed_sources = [m for m, h in graph.sources.items() if digest(ROOT / 'lean' / relative(m)) != h]
        if changed_sources:
            record['concurrentSourceChanges'] = changed_sources
            record['classification'] = 'source-changed-during-run'
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        record['classification'] = 'operational-failure'
        record['error'] = str(e)
    save(out / 'result.json', record)
    return {'id': name, 'classification': record['classification']}


def verify(output, selected):
    """Reconsume observations and current sources; this does not execute Lean."""
    summary = json.loads((output / 'summary.json').read_text())
    if summary['runnerSha256'] != digest(Path(__file__)):
        raise ValueError('runner identity changed')
    if [r['id'] for r in summary['cases']] != [c[0] for c in selected]:
        raise ValueError('missing, extra, or reordered cases')
    for case, row in zip(selected, summary['cases']):
        name, changed, root, old, new, witness, theorem = case
        record = json.loads((output / name / 'result.json').read_text())
        graph = Closure(ROOT, [root], None)
        affected = graph.affected([changed], [root])
        source = (ROOT / 'lean' / relative(changed)).read_text()
        if (record['id'] != name or record['changedModule'] != changed or record['rootModule'] != root
                or record['witness'] != witness or record['theorem'] != theorem
                or record['sourceSha256'] != graph.sources or record['affected'] != affected
                or record['mutation'] != {'before': old, 'after': new} or source.count(old) != 1
                or record['mutatedSourceSha256'] != hashlib.sha256(source.replace(old, new, 1).encode()).hexdigest()):
            raise ValueError('source, mutation or dependency mismatch: ' + name)
        repair_module = PREFIX + 'ReadyProofs' if name.startswith('reject-all-') or name == 'reject-eligible-staged' else None
        repair_original = (ROOT / 'lean' / relative(repair_module)).read_text() if repair_module else None
        expected_repair = (repair_record(repair_module, repair_original,
            soundness_tactic_repair(repair_original, name)) if repair_module else None)
        if record['soundnessProofTacticRepair'] != expected_repair:
            raise ValueError('soundness proof tactic repair mismatch: ' + name)
        if witness and record['witnessSha256'] != digest(ROOT / 'tests/nu8-deployment' / (witness + '.lean')):
            raise ValueError('witness changed: ' + name)
        discriminator_name = DISCRIMINATORS[name][0] if name in DISCRIMINATORS else None
        if discriminator_name:
            if (record['discriminatorSha256'] != digest(ROOT / 'tests/nu8-deployment' / discriminator_name)
                    or not discriminator_valid(name, record['discriminatorBaseline'], record['discriminatorMutant'])):
                raise ValueError('semantic discriminator failed: ' + name)
        borrowed = record['borrowedCompanions']
        if set(borrowed) != set(graph.order) - set(affected):
            raise ValueError('incomplete borrowed companions: ' + name)
        roles = set(module_files(Path('x.olean')))
        if any(set(group) != roles or any(not re.fullmatch('[0-9a-f]{64}', value) for value in group.values())
               for group in borrowed.values()):
            raise ValueError('malformed borrowed companion identity: ' + name)
        baseline = record['baseline']
        expected_baseline = affected + (['<witness>'] if witness else [])
        if ([step['module'] for step in baseline] != expected_baseline
                or any(step['result']['returncode'] != 0 for step in baseline)):
            raise ValueError('original did not pass: ' + name)
        mutant = record['mutant']
        last = mutant[-1]
        failed = last['result']['returncode'] not in (0, None)
        if witness:
            targeted = (last['module'] == '<witness>' and failed and
                        witness_error(last['result'], witness, ROOT / 'tests/nu8-deployment' / (witness + '.lean')))
            expected = 'structural-premise-drift' if name.startswith('nested-') else 'witness-proof-kill'
        else:
            targeted = (last['module'] in affected and failed and
                        proof_error(last['result'], ROOT / 'lean' / relative(last['module']), theorem))
            expected = 'targeted-proof-kill'
        if not targeted or record['classification'] != expected or row['classification'] != expected:
            raise ValueError('mutation did not produce its targeted proof failure: ' + name)
    print('Source and transcript identities checked; Lean and borrowed artifacts were not re-executed or requalified.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, required=True, help='new evidence directory outside checkout')
    p.add_argument('--case', action='append', choices=[case[0] for case in CASES], help='run only named case; repeatable')
    p.add_argument('--timeout', type=int, default=180, help='per Lean invocation seconds')
    p.add_argument('--verify', action='store_true', help='reconsume evidence without executing Lean')
    args = p.parse_args()
    output = args.output.resolve()
    if output == ROOT or ROOT in output.parents:
        p.error('evidence output must be outside the checkout')
    selected = [case for case in CASES if args.case is None or case[0] in args.case]
    if args.verify:
        verify(output, selected)
        return
    output.mkdir(parents=True, exist_ok=False)
    results = [case_run(case, output, args.timeout) for case in selected]
    save(output / 'summary.json', {'cases': results, 'runnerSha256': digest(Path(__file__)),
                                  'interpretation': 'proof challenge only; borrowed companion hashes do not independently establish source-to-artifact correspondence; not a native execution or completeness audit'})
    print(json.dumps(results, indent=2))
    if any(row['classification'] not in ('witness-proof-kill', 'targeted-proof-kill', 'structural-premise-drift') for row in results):
        raise SystemExit(1)


if __name__ == '__main__':
    main()
