"""Isolated, executable Script VM semantic mutation controls.

The VM unit cases use a deterministic primitive schedule. The separate
finisher controls replay an observed candidate with a local transcript fault.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from historical_mutation import Edit, apply_edit
from historical_v5_bytes import _strict_equal
from observations import identity, source_closure
from review_transport import archive_files, load, require
import script_caller_witness as witness

VM = 'Zcash/Pools/Transparent/Script/VM/'
EXEC = VM + 'Exec.lean'
SIGN = VM + 'SigningExec.lean'
SPEC = VM + 'Spec.lean'
DIGEST = 'Zcash/Validation/Historical/ScriptDigestSpec.lean'
WITNESS = 'Tests/ScriptVMMutationWitness.lean'
CALLER = 'Zcash/Validation/Historical/MixedBlockValidationExec.lean'
CALLER_PROOF = 'Zcash/Validation/Historical/MixedBlockValidationProofs.lean'
CALLERS = {
    'absent-interpreter-caller': Edit(CALLER, 'def finish ',
        'let _ ← (ScriptExecution.check blake scope.commitments.projection scope.prepared receipts).mapError .scriptExecution',
        'let _ := ()'),
    'absent-staged-interpreter-caller': Edit(CALLER, 'def finishM ',
        'let _ ← ExceptT.mk ((·.mapError Error.scriptExecution) <$>\n'
        '      ScriptExecution.checkM exchange job scope.commitments.projection scope.prepared receipts)',
        'let _ := ()'),
}
PRINCIPAL = 'Zcash/Chain/Historical/ScriptExecutionProofs.lean'
DEPENDENCIES = 'Tests/ScriptVMDependencies.lean'
PREMISE_ID = 'whole-script-premise'
PREMISE_EDIT = Edit(PRINCIPAL, 'theorem accepted_history ',
    'theorem accepted_history {blocks : List CheckedHistory.AcceptedOccurrence}',
    'theorem accepted_history {blocks : List CheckedHistory.AcceptedOccurrence}\n'
    '    (valid : Sigops.ScriptValidity) (nativeContext : NativeBlockContext)\n'
    '    (_whole : Sigops.ValidScriptReplies valid nativeContext accepted.receipts)')
PREFIX = 'Zcash.Pools.Transparent.Script.VM.Failure.'
EXPECTED = {
    'small-integer': '("ok", [])',
    'cltv': f'("{PREFIX}lockTime", [])',
    'p2sh-redeem': f'("{PREFIX}falseTop", [])',
    'false-result': f'("{PREFIX}falseTop", [(0, 0, 1)])',
    'multisig-order': f'("{PREFIX}falseTop", [(0, 0, 2), (0, 1, 1)])',
    'previous-script': '[[169, 20, 42, 135], [82]]',
    'signature-tag': '1',
    'unlock-tag': '[1]',
}
MUTANTS = {
    'skipped-p2sh': ([Edit(EXEC, 'def execute ', 'if Script.IsP2SH lock then', 'if false then')], 'p2sh-redeem', '("ok", [])'),
    'small-integer': ([Edit(EXEC, 'def advance ', 'encodeNumber (Int.ofNat (op - 80))', 'encodeNumber (Int.ofNat (op - 81))')], 'small-integer', f'("{PREFIX}falseTop", [])'),
    'ignored-false-result': ([Edit(SIGN, 'def signing ', 'finish site l.ops l.tail l.multi b', 'finish site l.ops l.tail l.multi true')], 'false-result', '("ok", [(0, 0, 1)])'),
    'omitted-cltv': ([Edit(EXEC, 'def advance ', 'if op == 177 then\n    match s.stack with', 'if op == 177 then return checked next\n  if false then\n    match s.stack with')], 'cltv', '("ok", [])'),
    'reordered-multisig': ([Edit(SIGN, 'def signingLayout ', 'rest.take nk, remaining.take ns', '(rest.take nk).reverse, remaining.take ns')], 'multisig-order', f'("{PREFIX}falseTop", [(0, 0, 1), (0, 1, 2)])'),
    'coupled-small-integer': ([Edit(EXEC, 'def advance ', 'encodeNumber (Int.ofNat (op - 80))', 'encodeNumber (Int.ofNat (op - 81))'),
                               Edit(SPEC, 'inductive InstructionEffect ', 'encodeNumber (Int.ofNat (ins.opcode - 80))', 'encodeNumber (Int.ofNat (ins.opcode - 81))')], 'small-integer', f'("{PREFIX}falseTop", [])'),
    'wrong-previous-script': ([Edit(DIGEST, 'def context ', '(.transparent input (Int.ofNat trial.tag.toNat)) previous',
        '(.transparent input (Int.ofNat trial.tag.toNat)) (previous.map fun output => { output with scriptPubKey := trial.candidate.site.program })')],
        'previous-script', '[[81], [81]]'),
    'last-byte-scriptsig-tag': ([Edit(SIGN, 'def checkCandidate ', '.verify trial (fun b => next (.ok b))',
        '.verify { trial with tag := c.site.program.data.back! } (fun b => next (.ok b))')],
        'unlock-tag', '[131]'),
}
IDS = (*MUTANTS, *CALLERS, PREMISE_ID)


def _command(cwd: Path, env: dict, args: list[str], out: Path, label: str, *, expected_exit: int = 0) -> dict:
    result = subprocess.run(args, cwd=cwd, env=env, text=True, capture_output=True, timeout=120)
    stdout, stderr = out / (label + '.stdout'), out / (label + '.stderr')
    stdout.write_text(result.stdout)
    stderr.write_text(result.stderr)
    if result.returncode != expected_exit:
        raise RuntimeError(f'{label} failed ({result.returncode}): {result.stdout}\n{result.stderr}')
    return {'argv': args, 'exit': result.returncode, 'stdout': identity(stdout), 'stderr': identity(stderr),
            'cwd': str(cwd), 'leanPath': env['LEAN_PATH']}


def _parse(text: str) -> dict:
    return dict(line.split(': ', 1) for line in text.splitlines())


def _diagnose_caller(diagnostic, edit):
    gate = 'ScriptExecution.checkM' if edit.declaration == 'def finishM ' else 'ScriptExecution.check'
    if ('error: unsolved goals' not in diagnostic or f'gate : {gate} ' not in diagnostic
            or '⊢ Except.error e = Except.ok ()' not in diagnostic):
        raise ValueError(f'caller proof did not fail at {gate}: {diagnostic}')


def _caller_control(lean_dir, out, lean, name, args):
    case = out / name
    case.mkdir()
    edit = CALLERS.get(name)
    original = lean_dir / CALLER
    proof = lean_dir / CALLER_PROOF
    with tempfile.TemporaryDirectory(prefix='script-caller-mutant-') as temp:
        sandbox = Path(temp)
        overlay = sandbox / 'lib'
        cache = lean_dir / '.lake/build/lib/lean'
        module = Path(CALLER).with_suffix('.olean')
        def exclude(directory, names):
            relative = Path(directory).relative_to(cache)
            return {name for name in names if relative == module.parent and name.startswith(module.name)}
        shutil.copytree(cache, overlay, copy_function=os.symlink, ignore=exclude)
        menv = {**os.environ, 'LEAN_PATH': str(overlay)}
        source = sandbox / CALLER
        source.parent.mkdir(parents=True, exist_ok=True)
        text = original.read_text()
        source.write_text(apply_edit(text, edit) if edit else text)
        shutil.copyfile(source, case / 'caller.lean')
        compiled = overlay / module
        compiled.parent.mkdir(parents=True, exist_ok=True)
        build = _command(sandbox, menv, [lean, f'--root={sandbox}', '-o', str(compiled), str(source)], case, 'compile')
        shutil.copyfile(compiled, case / 'caller.olean')
        theorem = _command(lean_dir, menv, [lean, str(proof)], case, 'proof', expected_exit=int(edit is not None))
        if edit:
            _diagnose_caller((case / 'proof.stdout').read_text() + (case / 'proof.stderr').read_text(), edit)
        observation = _command(lean_dir, menv, [lean, '--run', *args], case, 'observe')
        return {'id': name, 'overlay': str(overlay), 'classification': witness.classification(name),
                'commands': [build, theorem, observation]}


def run_callers(root, out, output, providers):
    """Run only the composition controls; never launch a path selected by an archive."""
    out.mkdir()
    original = source_closure(root)
    binding = witness.binding(output, original, root / witness.WITNESS)
    for role, path in zip(witness.PROVIDERS, providers, strict=True):
        require(identity(path, executable=True) == binding['providers'][role], 'different live provider: ' + role)
    frame, good, bad = witness.inputs(output)
    candidate = out / 'candidate.json'
    candidate.write_text(json.dumps(frame, separators=(',', ':')) + '\n')
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()
    compiler = identity(Path(prefix) / 'bin/lean', executable=True)
    args = [str(root / witness.WITNESS), *(binding['providers'][k]['path'] for k in witness.PROVIDERS),
            str(output / witness.PREFIX), str(candidate)]
    cases = []
    for name in (witness.BASELINE, *CALLERS):
        case = _caller_control(root / 'lean', out, compiler['path'], name, args)
        _strict_equal(load(out / name / 'observe.stdout'), witness.expected(good, bad, name), name)
        cases.append(case)
    require(source_closure(root) == original, 'source changed during caller controls')
    report = {**binding, 'compiler': compiler, 'origin': {'root': str(root), 'output': str(output), 'out': str(out)},
              'cases': cases, 'files': {name: identity(out / name) for name in sorted(archive_files(out))}}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')


def check_callers(out, root, output, source, *, changes=None):
    """Compare the fresh builds to the selected source and the actual retained history."""
    report = load(out / 'report.json')
    binding = witness.binding(output, source, (changes or root) / witness.WITNESS)
    _strict_equal({key: report[key] for key in binding}, binding, 'caller bindings')
    compiler = load(output / 'mutations/report.json')['compiler']
    _strict_equal(report['compiler'], compiler, 'caller compiler')
    origin = report['origin']
    original, campaign, destination = (Path(origin[k]) for k in ('root', 'output', 'out'))
    require(all(p.is_absolute() and '..' not in p.parts for p in (original, campaign, destination)), 'bad caller roots')
    names = (witness.BASELINE, *witness.TARGETS)
    files = {'candidate.json'} | {f'{name}/{file}' for name in names for file in (
        'caller.lean', 'caller.olean', 'compile.stdout', 'compile.stderr', 'proof.stdout', 'proof.stderr',
        'observe.stdout', 'observe.stderr')}
    require(archive_files(out) == files | {'report.json'} and report['files'].keys() == files,
            'incomplete caller evidence')
    for name in files:
        _strict_equal(report['files'][name], {**identity(out / name), 'path': str(destination / name)}, name)
    frame, good, bad = witness.inputs(output)
    _strict_equal(load(out / 'candidate.json'), frame, 'wrong caller candidate')
    require([row['id'] for row in report['cases']] == list(names), 'wrong caller inventory')
    lean = compiler['path']
    text = (root / 'lean' / CALLER).read_text()
    modules = set()
    for row in report['cases']:
        name = row['id']
        case = out / name
        edit = CALLERS.get(name)
        require((case / 'caller.lean').read_text() == (apply_edit(text, edit) if edit else text),
                'different caller edit')
        module = report['files'][name + '/caller.olean']
        require(module['bytes'] > 0 and module['sha256'] not in modules, 'missing or substituted caller module')
        modules.add(module['sha256'])
        overlay = Path(row['overlay'])
        require(overlay.is_absolute() and overlay.name == 'lib', 'wrong caller overlay')
        sandbox = overlay.parent
        commands = [('compile', 0, [lean, f'--root={sandbox}', '-o', str(overlay / Path(CALLER).with_suffix('.olean')),
                                    str(sandbox / CALLER)]),
                    ('proof', int(edit is not None), [lean, str(original / 'lean' / CALLER_PROOF)]),
                    ('observe', 0, [lean, '--run', str(original / witness.WITNESS),
                                    *(binding['providers'][k]['path'] for k in witness.PROVIDERS),
                                    str(campaign / witness.PREFIX), str(destination / 'candidate.json')])]
        _strict_equal(row['commands'], [dict(argv=argv, exit=code, **{
            stream: report['files'][f'{name}/{label}.{stream}'] for stream in ('stdout', 'stderr')})
            for label, code, argv in commands], 'wrong caller invocation')
        if edit:
            _diagnose_caller((case / 'proof.stdout').read_text() + (case / 'proof.stderr').read_text(), edit)
        _strict_equal(load(case / 'observe.stdout'), witness.expected(good, bad, name), name + ' behavior')
        _strict_equal(row['classification'], witness.classification(name), 'wrong caller classification')
    return {row['id']: row['classification'] for row in report['cases']}


def _plan(lean_dir, edits, witness):
    changed = {Path(edit.path) for edit in edits}
    consumer = Path(witness)
    affected = mutation_closure(lean_dir, changed, changed | {consumer})
    return compilation_order(lean_dir, affected - {consumer})


def _label(path):
    return 'compile-' + path.with_suffix('').as_posix().replace('/', '-')


def _group(source, module, destination):
    paths = module_files(module)
    required = paths if read_header(source.read_text()).is_module else {'.olean': module}
    records = {}
    for suffix, path in required.items():
        if not path.is_file() or path.is_symlink():
            raise ValueError(f'missing or stale module artifact: {path}')
        target = Path(str(destination) + suffix)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, target)
        records[suffix] = identity(target)
    return records


def _snapshots(lean_dir, root, paths, case, label, *, original=False):
    selected = []
    for path in paths:
        module = (root / path).with_suffix('.olean')
        suffixes = module_files(module)
        required = suffixes if read_header((lean_dir / path).read_text()).is_module else {'.olean': module}
        artifacts = {}
        for suffix, candidate in required.items():
            if not candidate.is_file() or (not original and candidate.is_symlink()):
                raise ValueError(f'missing or stale selected module artifact: {candidate}')
            destination = case / 'selected' / label / path.with_suffix('')
            dest = Path(str(destination) + suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(candidate, dest)
            artifacts[suffix] = identity(dest)
        selected.append({'module': path.as_posix(), 'role': 'original-build' if original else 'overlay',
                         'artifacts': artifacts})
    return selected


def _diagnosis(name, command):
    text = ''.join(Path(command[key]['path']).read_text() for key in ('stdout', 'stderr'))
    if name == CALLER_ID:
        return ('error: unsolved goals' in text and 'gate : ScriptExecution.check' in text
                and '⊢ Except.error e = Except.ok ()' in text)
    return 'error:' in text and 'depends on Zcash.Validation.Historical.Sigops.ValidScriptReplies' in text


def run(root: Path, output: Path) -> list[str]:
    root, output = root.resolve(), output.resolve()
    out = output / 'mutations'
    out.mkdir(parents=True, exist_ok=False)
    lean_dir = root / 'lean'
    cache = lean_dir / '.lake/build/lib/lean'
    lake = os.environ.get('ZPOON_LAKE', 'lake')
    prefix = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=lean_dir, text=True).strip()
    lean = str(Path(prefix) / 'bin/lean')
    env = {**os.environ, 'LEAN_PATH': str(cache)}
    baseline = _command(lean_dir, env, [lean, '--run', str(lean_dir / WITNESS)], out, 'baseline')
    if _parse(Path(baseline['stdout']['path']).read_text()) != EXPECTED:
        raise RuntimeError('baseline disagrees with hand-derived expectations')
    rows = []
    for name in IDS:
        edits, witness, target, changed = _spec(name)
        case = out / name
        case.mkdir()
        paths = _plan(lean_dir, edits, witness)
        guard = target is None
        baseline_selected = _snapshots(lean_dir, cache, paths, case, 'baseline', original=True)
        baseline_command = _command(lean_dir, env, [lean, *([] if guard else ['--run']),
                                                    str(lean_dir / witness)], case, 'baseline')
        with tempfile.TemporaryDirectory(prefix='script-vm-mutant-') as temp:
            sandbox = Path(temp)
            overlay = sandbox / 'lib'
            overlay.mkdir()
            seed_overlay(cache, overlay, {p.with_suffix('.olean') for p in paths} |
                         {Path(witness).with_suffix('.olean')})
            menv = {**env, 'LEAN_PATH': str(overlay)}
            modules, commands = [], [baseline_command]
            for path in paths:
                original = lean_dir / path
                text = original.read_text()
                for edit in edits:
                    if edit.path == path.as_posix():
                        text = apply_edit(text, edit)
                source = sandbox / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text(text)
                retained = case / 'source' / path
                retained.parent.mkdir(parents=True, exist_ok=True)
                retained.write_text(text)
                module = (overlay / path).with_suffix('.olean')
                module.parent.mkdir(parents=True, exist_ok=True)
                commands.append(_command(sandbox, menv, [lean, f'--root={sandbox}', '-o', str(module), str(source)], case, 'compile-' + Path(path).stem))
                saved_module = case / (Path(path).stem + '.olean')
                shutil.copyfile(module, saved_module)
                retained.append(identity(saved_module))
            commands.append(_command(sandbox, menv, [lean, '--run', str(lean_dir / WITNESS)], case, 'execute'))
            actual = _parse(Path(commands[-1]['stdout']['path']).read_text())
            if set(actual) != set(EXPECTED) or actual[target] != changed or actual[target] == EXPECTED[target]:
                raise RuntimeError(f'{name}: wrong behavioral result: {actual}')
            rows.append({'id': name, 'target': target, 'changed': changed, 'actual': actual,
                         'paths': ordered, 'originals': originals, 'retained': retained, 'commands': commands})
    programs = load(output / 'dependencies.json')['programs']
    run_callers(root, out / 'callers', output, [Path(programs[k]['path']) for k in witness.PROVIDERS])
    premise = _premise_control(lean_dir, out, lean, env)
    report = {'schema': 3, 'compiler': identity(Path(lean)), 'witness': identity(lean_dir / WITNESS), 'baseline': baseline,
              'expected': EXPECTED, 'cases': rows, 'callers': identity(out / 'callers/report.json'), 'premise': premise}
    (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    check(output)
    return list(IDS)


def _check_selected(entries, paths, case, label, modules, lean_dir, verify, *, original=False):
    if not isinstance(entries, list) or len(entries) != len(paths):
        raise ValueError('missing selected modules')
    for index, (entry, path) in enumerate(zip(entries, paths, strict=True)):
        if entry.get('module') != path.as_posix() or entry.get('role') != ('original-build' if original else 'overlay'):
            raise ValueError('wrong selected module role')
        required = module_files(Path('x.olean')) if read_header((lean_dir / path).read_text()).is_module else {'.olean': None}
        group = entry.get('artifacts')
        if not isinstance(group, dict) or set(group) != set(required):
            raise ValueError('missing selected module artifact roles')
        for suffix, record in group.items():
            verify(record, Path(str(case / 'selected' / label / path.with_suffix('')) + suffix))
            if not original:
                produced = modules[index]['artifacts'][suffix]
                if (record['sha256'], record['bytes']) != (produced['sha256'], produced['bytes']):
                    raise ValueError('selected artifact differs from rebuilt module')


def check(output: Path, resolve=lambda path: Path(path), *, compiler=None) -> list[str]:
    out = Path(output) / 'mutations'
    report = json.loads((out / 'report.json').read_text())
    if report['schema'] != 3 or report['expected'] != EXPECTED or [r['id'] for r in report['cases']] != list(MUTANTS):
        raise ValueError('mutation inventory or fixed expectations changed')

    def verify(record, at=None):
        path = Path(resolve(record['path']))
        current = identity(path)
        if current['sha256'] != record['sha256'] or current['bytes'] != record['bytes']:
            raise ValueError(f'mutation evidence changed: {path}')
    verify(report['compiler'])
    verify(report['witness'])
    for command in ([report['baseline']] + [c for row in report['cases'] for c in row['commands']]
                    + report['premise']['commands'][:2]):
        if command['exit'] != 0:
            raise ValueError('unsuccessful mutation command')
        verify(command['stdout']); verify(command['stderr'])
    if _parse(Path(resolve(report['baseline']['stdout']['path'])).read_text()) != EXPECTED:
        raise ValueError('baseline result changed')

    for row in report['cases']:
        name = row['id']
        edits, witness_path, target, changed = _spec(name)
        case = out / name
        paths = _plan(lean_dir, edits, witness_path)
        modules, commands = row['modules'], row['commands']
        if (row['target'], row['changed']) != (target, changed) or len(modules) != len(paths) or len(commands) != len(paths) + 2:
            raise ValueError('mutation source or command inventory changed')
        original_witness = verify(row['witness'])
        if original_witness != lean_dir / witness_path:
            raise ValueError('wrong mutation witness')
        _check_selected(row['baselineSelected'], paths, case, 'baseline', modules, lean_dir, verify, original=True)
        for index, (path, module) in enumerate(zip(paths, modules, strict=True)):
            if module['path'] != path.as_posix():
                raise ValueError('wrong rebuilt closure')
            original = verify(module['original'])
            if original != lean_dir / path:
                raise ValueError('wrong original module')
            text = original.read_text()
            for edit in edits:
                if edit.path == path.as_posix():
                    text = apply_edit(text, edit)
            if verify(module['source'], case / 'source' / path).read_text() != text:
                raise ValueError('retained mutant does not implement specified edit')
        if set(row['actual']) != set(EXPECTED):
            raise ValueError('mutant witness inventory changed')
    verify(report['callers'])
    require(Path(resolve(report['callers']['path'])) == out / 'callers/report.json', 'wrong caller report')
    deps = load(output / 'dependencies.json')
    source = Path(resolve(deps['files'][0]['path'])).parents[1]
    check_callers(out / 'callers', source, output, deps['sourceSha256'])
    premise = report['premise']
    if premise['id'] != PREMISE_ID or len(premise['commands']) != 3 or premise['commands'][2]['exit'] != 1:
        raise ValueError('whole-Script premise control missing')
    for record in (premise['original'], premise['guard'], premise['source'], premise['module'],
                   premise['commands'][2]['stdout'], premise['commands'][2]['stderr']):
        verify(record)
    if Path(resolve(premise['source']['path'])).read_text() != apply_edit(Path(resolve(premise['original']['path'])).read_text(), PREMISE_EDIT):
        raise ValueError('premise mutant differs from specified edit')
    diagnosis = ''.join(Path(resolve(premise['commands'][2][key]['path'])).read_text() for key in ('stdout', 'stderr'))
    if 'error:' not in diagnosis or 'depends on Zcash.Validation.Historical.Sigops.ValidScriptReplies' not in diagnosis:
        raise ValueError('whole-Script premise was not diagnosed')
    return list(IDS)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description='Supplement a retained Script run with fresh caller controls.')
    parser.add_argument('history_output', type=Path, help='original script-vm gate directory')
    parser.add_argument('destination', type=Path)
    for provider in witness.PROVIDERS:
        parser.add_argument('--' + provider, type=Path, required=True, help='live, independently selected binary')
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    output = args.history_output.resolve(strict=True)
    out = args.destination.resolve()
    run_callers(root, out, output, [getattr(args, name) for name in witness.PROVIDERS])
    print(json.dumps(check_callers(out, root, output, source_closure(root))))
