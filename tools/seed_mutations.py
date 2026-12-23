"""Isolated semantic faults for seed provenance and the retained observer.

The arithmetic controls are deliberately supplied records, not an assertion that
those records were accepted. Runtime controls use original-byte branch sessions.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from mutation_module_closure import Closure
from review_transport import load, require

WITNESS = 'Tests.SeedMutationWitness'
SPEC = 'Zcash.Chain.Historical.SeedSpec'
ACTOR = 'Zcash.Runtime.Historical.BranchMain'
EXEC = 'Zcash.Chain.Historical.SeedExec'
PROBE = 'Zcash.Runtime.Historical.BranchProbe'
CASES = ('loss-sign', 'loss-fees', 'loss-deferred', 'mandatory-removal',
         'unconditional-backing', 'audit-credit-double-report', 'nu7-seed-double-credit',
         'wrong-parent-at-coincidence', 'height-only-reuse',
         'global-accumulator', 'same-total-omission', 'audit-rejection')
NAMES = ('positive', 'claim', 'fee', 'deferred', 'removal', 'same-height-prefix', 'total-control', 'occurrences')
LOSS = ('e.prepared.totalSubsidy + sourceMinerFees e.before.profile.consensus\n'
        '    (e.before.height + 1) e.prepared.feeTotal - e.claim - e.prepared.deferredNetChange')
MUTANTS = {
    'loss-sign': (SPEC, LOSS, LOSS.replace('- e.claim', '+ e.claim'),
                  ('claim', 'fee', 'deferred', 'removal', 'same-height-prefix', 'total-control', 'occurrences')),
    'loss-fees': (SPEC, LOSS, 'e.prepared.totalSubsidy - e.claim - e.prepared.deferredNetChange',
                  ('claim', 'fee', 'deferred', 'removal', 'same-height-prefix', 'total-control', 'occurrences')),
    'loss-deferred': (SPEC, LOSS, LOSS.replace(' - e.prepared.deferredNetChange', ''),
                      ('claim', 'fee', 'deferred', 'removal', 'same-height-prefix', 'total-control', 'occurrences')),
    'mandatory-removal': (SPEC, LOSS, LOSS + ' + sourceNsmFeeContribution e.before.profile.consensus '
                          '(e.before.height + 1) e.prepared.feeTotal',
                          ('removal',)),
    'same-total-omission': (SPEC, 'xs.map Entry.loss', '[(xs.map Entry.loss).sum]', ('occurrences',)),
}


def _result(argv, cwd, env):
    result = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True, timeout=180)
    return {'code': result.returncode, 'stdout': result.stdout, 'stderr': result.stderr}


def _observations(result, failures=()):
    require(result['code'] == 0 and not result['stderr'], 'witness did not execute')
    require(result['stdout'].splitlines() == [name + (':false' if name in failures else ':true')
                                               for name in NAMES], 'incorrect source arithmetic witness')


def _changed(closure, directory, name, definitions):
    from historical_mutation import Edit, apply_edit
    module, old, *replacement = definitions[name]
    source = (directory / closure.relative(module)).read_text()
    if isinstance(old, Edit):
        return {module: apply_edit(source, old)}
    new = replacement[0]
    edits = [(old, new)]
    if isinstance(old, tuple):
        edits = list(old)
    for before, after in edits:
        require(source.count(before) == 1, name + ': mutation site missing or ambiguous')
        source = source.replace(before, after, 1)
    return {module: source}


def _overlay(root, closure, directory, name, definitions, terminal):
    changes = _changed(closure, closure.directory, name, definitions)
    affected = closure.affected(changes, [terminal])
    require(terminal in affected and not any(terminal in closure.graph[m] for m in affected),
            name + ': source-only terminal is not safely invalidated')
    modules = [module for module in affected if module != terminal]
    env, inventory = closure.overlay(directory, affected)
    for module, text in changes.items():
        (directory / closure.relative(module)).write_text(text)
    logs = []
    for module in modules:
        closure.check(directory, inventory, changes)
        path = directory / closure.relative(module)
        result = _result([str(closure.lean), '-R', str(directory), '-o',
                          str(path.with_suffix('.olean')), str(path)], root / 'lean', env)
        logs.append({'module': module, **result})
        require(result['code'] == 0, name + ': invalid mutant, not a semantic kill: ' +
                result['stdout'] + result['stderr'])
        closure.produced(directory, inventory, module)
    closure.check(directory, inventory, changes)
    return changes, modules, env, inventory, logs


def _source_cases(root, output, closure):
    baseline = _result([str(closure.lean), '-R', str(closure.directory), '--run',
                        str(closure.directory / closure.relative(WITNESS))], root / 'lean', closure.env)
    _observations(baseline)
    rows = []
    for name in MUTANTS:
        working = output / ('working-' + name)
        changes, modules, env, inventory, logs = _overlay(root, closure, working, name, MUTANTS, WITNESS)
        result = _result([str(closure.lean), '-R', str(working), '--run',
                          str(working / closure.relative(WITNESS))], root / 'lean', env)
        _observations(result, MUTANTS[name][3])
        closure.check(working, inventory, changes)
        closure.retain(working, output / name, modules, inventory, changes, WITNESS)
        shutil.rmtree(working)
        rows.append({'id': name, 'classification': 'behavioral-failure',
                     'scope': 'supplied-record source arithmetic, not accepted history',
                     'modules': modules, 'build': logs, 'result': result})
    return baseline, rows


def _check_sources(output, report, closure):
    _observations(report['baseline'])
    rows = report['sourceCases']
    require([r['id'] for r in rows] == list(MUTANTS), 'missing or duplicated source mutant')
    for row in rows:
        name = row['id']
        require(row['classification'] == 'behavioral-failure' and
                row['scope'] == 'supplied-record source arithmetic, not accepted history',
                name + ': wrong classification')
        changes = _changed(closure, output / 'pristine' / 'lean', name, MUTANTS)
        affected = closure.affected(changes, [WITNESS])
        modules = [m for m in affected if m != WITNESS]
        require(row['modules'] == modules and [x['module'] for x in row['build']] == modules and
                all(x['code'] == 0 for x in row['build']), name + ': incomplete rebuild')
        closure.verify_retained(output / name, modules, changes, report['compiler'], report['sysroot'], WITNESS)
        _observations(row['result'], MUTANTS[name][3])


def _actor_scope(name):
    if name == 'wrong-parent-at-coincidence':
        return 'profile-rebound retained actor, coincident activation and reissuance'
    if name == 'nu7-seed-double-credit':
        return 'original-byte retained actor, logical-parent seed installation'
    if name == 'audit-credit-double-report':
        return 'original-byte retained actor, audit presentation only'
    return 'fresh original-byte retained actor'


def run(root: Path, output: Path, inputs: Path):
    """Issue fresh source-built controls; no imported baseline artifact is used."""
    import branch_sessions
    import seed_mutation_runtime as runtime

    root, output, inputs = Path(root).resolve(), Path(output).resolve(), Path(inputs).resolve()
    require(inputs == output.parent / 'inputs', 'mutation inputs must be the staged sibling')
    output.mkdir(parents=True, exist_ok=False)
    closure = Closure(root, [WITNESS, ACTOR], output / 'pristine' / 'lean')
    baseline, source_cases = _source_cases(root, output, closure)
    binaries = {}
    providers = branch_sessions.executables(root)[1:]
    for path in providers:
        with path.open('rb') as stream:
            binaries[path.name] = hashlib.file_digest(stream, 'sha256').hexdigest()
    actor_cases = []
    for name in runtime.MUTANTS:
        scenarios = runtime.scenarios(inputs, name)
        baselines = {}
        for session, init, commands, entries in scenarios:
            folder = output / ('baseline-' + name + '-' + session)
            rows = runtime.run_session(root, folder, closure, closure.directory, closure.env,
                                       'native', init, commands)
            runtime.outcomes(name, session, init, entries, rows, False)
            if name == 'nu7-seed-double-credit':
                baselines[session] = rows
        closure.check(closure.directory, closure.inventory)
        working = output / ('working-' + name)
        changes, modules, env, inventory, logs = _overlay(root, closure, working, name, runtime.MUTANTS, ACTOR)
        for session, init, commands, entries in scenarios:
            folder = output / ('session-' + name + '-' + session)
            rows = runtime.run_session(root, folder, closure, working, env, 'native', init, commands)
            runtime.outcomes(name, session, init, entries, rows, True)
            if name == 'nu7-seed-double-credit':
                runtime.compare_installation(baselines[session], rows)
        closure.check(working, inventory, changes)
        closure.retain(working, output / name, modules, inventory, changes, ACTOR)
        shutil.rmtree(working)
        actor_cases.append({'id': name, 'classification': 'behavioral-failure',
                            'scope': _actor_scope(name),
                            'modules': modules, 'build': logs})
    by_id = {row['id']: row for row in source_cases + actor_cases}
    report = {'schema': 1, 'compiler': closure.compiler, 'sysroot': closure.sysroot,
              'compilerPath': str(closure.lean), 'providerPaths': list(map(str, providers)),
              'issuedOutput': str(output),
              'sources': closure.sources, 'pristine': closure.inventory, 'binaries': binaries,
              'baseline': baseline, 'sourceCases': source_cases, 'actorCases': actor_cases,
              'cases': [by_id[name] for name in CASES]}
    (output / 'report.json').write_text(json.dumps(report, sort_keys=True, indent=2) + '\n')
    return check(output)


def check(output: Path):
    """Reconsume source/artifact identities and exact original-byte sessions, read-only."""
    import seed_mutation_runtime as runtime

    output = Path(output).resolve()
    inputs = output.parent / 'inputs'
    report = load(output / 'report.json')
    require(report['schema'] == 1, 'wrong mutation schema')
    closure = Closure(output / 'pristine', [WITNESS, ACTOR], None, manifest=False)
    require(closure.sources == report['sources'] and set(closure.order) == set(report['pristine']),
            'missing or substituted pristine source closure')
    closure.inventory = report['pristine']
    closure.check(output / 'pristine' / 'lean', closure.inventory)
    require(all(isinstance(report[k], str) and len(report[k]) == 64 and
                all(c in '0123456789abcdef' for c in report[k]) for k in ('compiler', 'sysroot')),
            'missing Lean identity')
    require(set(report['binaries']) == {'sha256-batch', 'blake2b256-batch', 'historical-canopy-reference'} and
            all(isinstance(value, str) and len(value) == 64 and
                all(c in '0123456789abcdef' for c in value) for value in report['binaries'].values()),
            'missing provider identities')
    _check_sources(output, report, closure)
    require([r['id'] for r in report['actorCases']] == list(runtime.MUTANTS), 'missing actor mutant')
    for row in report['actorCases']:
        name = row['id']
        require(row['classification'] == 'behavioral-failure' and
                row['scope'] == _actor_scope(name), name + ': invalid classification')
        changes = _changed(closure, output / 'pristine' / 'lean', name, runtime.MUTANTS)
        affected = closure.affected(changes, [ACTOR])
        modules = [m for m in affected if m != ACTOR]
        require(row['modules'] == modules and [x['module'] for x in row['build']] == modules and
                all(x['code'] == 0 for x in row['build']), name + ': incomplete actor rebuild')
        closure.verify_retained(output / name, modules, changes, report['compiler'], report['sysroot'], ACTOR)
        for session, init, commands, entries in runtime.scenarios(inputs, name):
            baseline_rows = None
            for mutant, prefix, overlay in ((False, 'baseline-', 'lean'),
                                             (True, 'session-', 'working-' + name)):
                rows = runtime.consume_session(output / (prefix + name + '-' + session), 'native', init,
                                               commands, overlay, report)
                runtime.outcomes(name, session, init, entries, rows, mutant)
                if name == 'nu7-seed-double-credit':
                    if mutant:
                        runtime.compare_installation(baseline_rows, rows)
                    else:
                        baseline_rows = rows
    by_id = {row['id']: row for row in report['sourceCases'] + report['actorCases']}
    require(len(by_id) == len(CASES) and report['cases'] == [by_id[name] for name in CASES],
            'mutation inventory substitution')
    return report
