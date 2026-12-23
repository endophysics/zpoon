"""Historical seed backing qualification and read-only evidence reconsumption."""
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import os
from pathlib import Path
import shutil
import subprocess
import sys

import branch_sessions as sessions
import seed_histories as histories
import seed_mutations as mutations
from integrity import read_contract
from lean_artifacts import dependency_selected, module_files, search_path
from mutation_module_closure import Closure, _members, sysroot_digest
from observations import identity, source_closure
from review_transport import digest, load, require

GATE = 'historical-seed-backing'
FAMILIES = {'seed-histories', 'seed-mutations', 'seed-evidence'}
SOURCES = ('requirements/current-contract.json', 'profiles/configured-regtest-nu7.json',
           *('fixtures/' + name for name in histories.FIXTURES),
           'requirements/vendor-zebra.json', 'lean/lean-toolchain', 'lean/lakefile.toml',
           'toolchains.lock.toml', 'tools/seed_qualification.py', 'tools/seed_histories.py',
           'tools/seed_mutations.py', 'tools/seed_mutation_runtime.py', 'tools/seed_reference.py',
           'tools/historical_mutation.py', 'tools/historical_mutants.py', 'tools/seed_distribution.py',
           'lean/Zcash/Accounting/Historical/Exec.lean', 'lean/Zcash/Accounting/Historical/Nsm.lean',
           'tools/branch_sessions.py', 'tools/lean_artifacts.py',
           'tools/historical_nu7_evidence.py', 'tools/historical_nu6_evidence.py',
           'tools/mixed_block_reference.py', 'tools/utxo_provenance_reference.py',
           'tools/sapling_recovery_transport.py', 'tests/test_seed_evidence.py', 'tests/test_seed_histories.py',
           'tools/mutation_module_closure.py', 'tools/lean_header.py', 'tools/script_vm_capsule.py',
           'lean/Tests/SeedMutationWitness.lean', 'lean/Tests/SeedDependencies.lean', 'lean/Tests/PrivateHistory.lean',
           'lean/Zcash/Runtime/Historical/BranchMain.lean',
           'lean/Zcash/Runtime/Historical/BranchProbe.lean',
           *(f'lean/Zcash/Chain/Historical/Seed{name}.lean' for name in
             ('Spec', 'IssuanceSpec', 'CheckpointSpec', 'Exec', 'TraceProofs', 'Proofs', 'BranchProofs')))
MODULES = tuple(Path('Zcash/Chain/Historical') / ('Seed' + name + '.olean') for name in
                ('Spec', 'IssuanceSpec', 'CheckpointSpec', 'Exec', 'TraceProofs', 'Proofs', 'BranchProofs')) + (
                   Path('Zcash/Accounting/Historical/Exec.olean'),
                   Path('Zcash/Accounting/Historical/Nsm.olean'),
                   Path('Zcash/Runtime/Historical/BranchProbe.olean'),
                   Path('Zcash/Runtime/Historical/BranchMain.olean'),
                   Path('Tests/SeedMutationWitness.olean'),
                   Path('Tests/SeedDependencies.olean'),
                   Path('Tests/PrivateHistory.olean'))
AUDITED_CLAIMS = ('Entry.loss_unique', 'Trace.occurrence', 'genesis_inclusive', 'sourceAccepted_iff_sourceTrace',
                  'modeled_inclusive_schedule', 'literal_inclusive_schedule_iff', 'literal_inclusive_of_slow_start',
                  'Trace.modeled_inclusive_conservation', 'Certificate.modeled_inclusive_supply',
                  'Trace.conservation', 'Trace.nu6_constant',
                  'inspect_backed', 'inspect_exact', 'Trace.seed_event', 'Trace.predecessor',
                  'Certificate.logical_supply', 'SourceTrace.supply', 'checkpoint_readback', 'current_bounds',
                  'rewind_backing', 'audit_supply', 'switch_audit', 'failed_switch', 'noninterference')
BOUNDARY_HISTORIES = ('coincident-reissuance', 'genesis-issuance')
BOUNDARY_MUTANTS = ('audit-credit-double-report', 'nu7-seed-double-credit', 'wrong-parent-at-coincidence')
EVIDENCE_CASES = ('audit-tip-substitution', 'audit-credit-substitution', 'audit-checkpoint-substitution',
                  'audit-entry-substitution', 'missing-obligation', 'extra-obligation',
                  'duplicate-mutant', 'foreign-mutant', 'omitted-positive',
                  'missing-proof-role', 'extra-proof-role', 'source-substitution', 'contract-substitution',
                  'binary-substitution', 'input-substitution',
                  *(action + name for name in BOUNDARY_HISTORIES + BOUNDARY_MUTANTS
                    for action in ('omit-', 'substitute-')),
                  'coincident-reserve-substitution', 'coincident-loss-substitution',
                  'installation-state-substitution')


def arguments(parser):
    parser.add_argument('--authority', required=True, type=Path, help='issued pinned Script VM capsule')
    parser.add_argument('--expected-contract-digest', required=True)
    parser.set_defaults(run_component=run)


def _modules(output, root=None, *, selection_root=None):
    directory = output / 'modules'
    roles = {}
    selected = root if root is not None else selection_root
    dependency = {}
    library = None
    if selected is not None and dependency_selected(selected / 'lean'):
        from ethlib_dependency import modules, verified_library
        dependency = modules(selected / 'lean')
        if root is not None:
            library = verified_library(root / 'lean')
    paths = [(module, root / 'lean/.lake/build/lib/lean' if root is not None else None) for module in MODULES]
    paths.extend((Path(name.replace('.', '/') + '.olean'), library) for name in sorted(dependency))
    for module, source in paths:
        for relative in module_files(module).values():
            target = directory / relative
            if root is not None:
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source / relative, target)
            roles[relative.as_posix()] = digest(target)
    _members(directory, {Path(path) for path in roles})
    return roles


def _inventory(histories_result, mutation_report, evidence):
    require(set(histories_result) == set(histories.CASES), 'wrong history obligations')
    rows = mutation_report['cases']
    require([row['id'] for row in rows] == list(mutations.CASES), 'wrong mutation obligations')
    require(list(evidence) == list(EVIDENCE_CASES), 'wrong evidence obligations')
    groups = {'seed-histories': list(histories.CASES), 'seed-mutations': list(mutations.CASES),
              'seed-evidence': list(EVIDENCE_CASES)}
    require(all(groups.values()) and len(set(sum(groups.values(), []))) == sum(map(len, groups.values())),
            'empty or duplicate seed obligation')
    return ({key: len(value) for key, value in groups.items()},
            [dict(family=key, id=name, executions=1, status='passed')
             for key, values in sorted(groups.items()) for name in sorted(values)])


def _observe(output, deps, root, *, issue=False, alteration=None, coincident=False, input_challenge=False):
    names = set()
    programs = [item['path'] for item in deps['programs']]
    changed = False
    def session(name, mode, initialize, commands):
        nonlocal changed
        require(name not in names, 'duplicate seed session')
        names.add(name)
        folder = output / 'sessions' / name
        if input_challenge:
            initialize = {**initialize, 'profileId': initialize['profileId'] + '-foreign'}
        if issue:
            rows = sessions.run(root, [programs[0]], folder, mode, initialize, commands)
        else:
            rows = sessions.consume(folder, mode, initialize, commands)
        expected = Path(deps['output']) / 'sessions' / name / 'initialize.jsonl'
        require(load(folder / 'launch.json')['argv'] == [*programs, str(expected), mode],
                'seed session binary substitution')
        if alteration and not changed:
            for i, command in enumerate(commands, 1):
                if command.get('op') == 'seedAudit' and (
                        not coincident or (name == 'seed-coincident' and rows[i]['height'] == 480)):
                    alteration(rows[i])
                    changed = True
                    break
        return rows
    result = histories.exercise(output / 'inputs', session)
    require({p.name for p in (output / 'sessions').iterdir()} == names, 'surplus seed sessions')
    require(alteration is None or changed, 'evidence challenge had no audit')
    return result


def _controls(output, deps, root, observed, report, modules, validate_dependencies):
    def reject(name, fn):
        try:
            fn()
        except ValueError:
            return name
        raise ValueError('seed evidence challenge accepted: ' + name)
    def audit(name, field, change, *, coincident=False):
        attempted = []
        def alter(row):
            row[field] = change(row[field])
            attempted.append(True)
        result = reject(name, lambda: _observe(output, deps, root, alteration=alter, coincident=coincident))
        require(attempted, 'audit challenge did not alter a response')
        return result
    controls = [
        audit('audit-tip-substitution', 'tip', lambda value: '00' * 32 if value != '00' * 32 else '11' * 32),
        audit('audit-credit-substitution', 'credit', lambda value: value + 1),
        audit('audit-checkpoint-substitution', 'checkpoint', lambda value: value + 1),
        audit('audit-entry-substitution', 'entries', lambda value: value + [{}]),
    ]
    controls.append(reject('missing-obligation', lambda: _inventory(
        {k: v for k, v in observed.items() if k != histories.CASES[0]}, report, EVIDENCE_CASES)))
    controls.append(reject('extra-obligation', lambda: _inventory(
        {**observed, 'foreign-obligation': {}}, report, EVIDENCE_CASES)))
    rows = report['cases']
    for name, substitute in (('duplicate-mutant', rows[0]), ('foreign-mutant', {'id': 'foreign'})):
        controls.append(reject(name, lambda: _inventory(
            observed, {'cases': [*rows[:-1], substitute]}, EVIDENCE_CASES)))
    controls.append(reject('omitted-positive', lambda: _inventory(
        {k: v for k, v in observed.items() if k != 'seed-exact'}, report, EVIDENCE_CASES)))
    missing = modules.copy()
    del missing['Zcash/Chain/Historical/SeedProofs.olean.private']
    controls.append(reject('missing-proof-role', lambda: validate_dependencies({**deps, 'modules': missing})))
    extra = {**modules, 'foreign.olean': '0' * 64}
    controls.append(reject('extra-proof-role', lambda: validate_dependencies({**deps, 'modules': extra})))
    foreign = deepcopy(deps)
    foreign['sources'][1]['sha256'] = '0' * 64
    controls.append(reject('source-substitution', lambda: validate_dependencies(foreign)))
    foreign_contract = {**deps, 'contractDigest': '0' * 64}
    controls.append(reject('contract-substitution', lambda: validate_dependencies(foreign_contract)))
    foreign_binary = deepcopy(deps)
    foreign_binary['programs'][0], foreign_binary['programs'][1] = foreign_binary['programs'][1], foreign_binary['programs'][0]
    controls.append(reject('binary-substitution', lambda: validate_dependencies(foreign_binary)))
    controls.append(reject('input-substitution', lambda: _observe(output, deps, root, input_challenge=True)))
    for name in BOUNDARY_HISTORIES:
        remaining = {k: v for k, v in observed.items() if k != name}
        controls.append(reject('omit-' + name, lambda: _inventory(remaining, report, EVIDENCE_CASES)))
        controls.append(reject('substitute-' + name, lambda: _inventory(
            {**remaining, 'reissuance-alias': observed['reissuance']}, report, EVIDENCE_CASES)))
    for name in BOUNDARY_MUTANTS:
        remaining = [row for row in rows if row['id'] != name]
        replaced = [dict(row, id='double-seed') if row['id'] == name else row for row in rows]
        controls.append(reject('omit-' + name, lambda: _inventory(observed, {'cases': remaining}, EVIDENCE_CASES)))
        controls.append(reject('substitute-' + name, lambda: _inventory(
            observed, {'cases': replaced}, EVIDENCE_CASES)))
    controls.append(audit('coincident-reserve-substitution', 'stored', lambda value: value + 17, coincident=True))
    controls.append(audit('coincident-loss-substitution', 'entries', lambda values:
                          [*values[:-1], dict(values[-1], loss=17)], coincident=True))
    from seed_mutation_runtime import compare_installation
    def installation(prefix):
        return sessions.read_rows(output / 'mutations' / (prefix + '-nu7-seed-double-credit-history') / 'output.jsonl')
    baseline, mutant = installation('baseline'), installation('session')
    compare_installation(baseline, mutant)
    mutant[483]['state'] = baseline[483]['state']
    controls.append(reject('installation-state-substitution', lambda: compare_installation(baseline, mutant)))
    return controls


def _dependencies(deps, output, resolve, *, check_current=True):
    def locate(item):
        path = Path(item['path']) if resolve is None else resolve(item['path'])
        require(identity(path) | {'path': item['path']} == item, 'changed dependency: ' + item['path'])
        return path
    root = locate(deps['sources'][0]).parents[1]
    for name, item in zip(SOURCES, deps['sources'], strict=True):
        require(item['path'] == str(Path(deps['root']) / name) and locate(item) == root / name,
                'wrong source role ' + name)
    require(deps['contractDigest'] == read_contract(root / SOURCES[0])['digest'], 'foreign seed contract')
    modules = _modules(output, selection_root=root)
    require(modules == deps['modules'], 'changed module artifact group')
    locate(deps['lean'])
    locate(deps['python'])
    lock = locate(deps['protocol'])
    require(deps['protocol']['path'] == str(Path(deps['root']) / 'atlas/source/source.lock.json') and
            load(lock)['commit'] == 'fe4349d6a619e05226c261a9b2517c86a5fe18bf', 'wrong source selection')
    if resolve is None and check_current:
        require(source_closure(root) == deps['sourceSha256'] and str(output) == deps['output'], 'stale seed evidence')
    for item, name in zip(deps['programs'], (sessions.TARGET, 'sha256-batch', 'blake2b256-batch',
                                            'historical-canopy-reference'), strict=True):
        require(Path(item['path']).name == name, 'wrong seed provider role')
        locate(item)
    return root, modules

def _audit(output, deps):
    launch = load(output / 'audit.json')
    require(launch['label'] == 'seed-dependencies' and launch['exitCode'] == 0 and
            launch['timedOut'] is False and
            launch['command'] == [deps['lean']['path'], 'Tests/SeedDependencies.lean'],
            'foreign or unsuccessful seed proof audit')
    for stream in ('stdout', 'stderr'):
        item = launch[stream]
        path = output / ('seed-dependencies.' + stream + '.log')
        expected_path = Path(deps['output']) / path.name
        require(item['path'] == str(expected_path) and identity(path) | {'path': item['path']} == item,
                'changed seed proof audit ' + stream)
    text = (output / 'seed-dependencies.stdout.log').read_text()
    lines = text.splitlines()
    proofs = [line for line in lines if line.startswith('SEED_PROOF ')]
    expected = {'Zcash.Chain.Historical.Seed.' + name for name in AUDITED_CLAIMS}
    require(len(proofs) == len(expected) and
            {line.split()[1] for line in proofs} == expected and
            all(' axioms ' in line and ' needs ' in line for line in proofs) and
            lines and lines[-1] == 'SEED_GUARDS checked' and 'sorryAx' not in text,
            'incomplete seed proof audit')


def check_evidence(output, cases, families, *, resolve=None):
    output = Path(output)
    deps = load(output / 'dependencies.json')
    root, modules = _dependencies(deps, output, resolve)
    for name in histories.FIXTURES:
        require(digest(output / 'inputs' / name) == digest(root / 'fixtures' / name),
                'changed seed fixture: ' + name)
    _audit(output, deps)
    report = mutations.check(output / 'mutations')
    require(report['compiler'] == deps['lean']['sha256'] and report['sysroot'] == deps['sysroot'],
            'foreign mutation compiler or sysroot')
    require(report['compilerPath'] == deps['lean']['path'] and
            report['providerPaths'] == [item['path'] for item in deps['programs'][1:]] and
            report['issuedOutput'] == str(Path(deps['output']) / 'mutations'),
            'foreign mutation launch paths')
    require(report['binaries'] == {Path(item['path']).name: item['sha256'] for item in deps['programs'][1:]},
            'foreign mutation providers')
    graph = Closure(root, [mutations.WITNESS, mutations.ACTOR], None)
    for module, expected in report['sources'].items():
        require(module in graph.sources and graph.sources[module] == expected,
                'foreign mutation source: ' + module)
    observed = _observe(output, deps, root)
    require(observed == load(output / 'observations.json'), 'seed observations disagree with reconsumption')
    controls = _controls(output, deps, root, observed, report, modules,
                         lambda changed: _dependencies(changed, output, resolve, check_current=False))
    require(controls == load(output / 'evidence-controls.json'), 'seed controls changed')
    require((families, cases) == _inventory(observed, report, controls), 'wrong seed case inventory')


def run(root, output, args):
    from zpoon import toolchain_identities
    contract = read_contract(root / SOURCES[0])['digest']
    require(contract == args.expected_contract_digest, 'seed gate requires the independently selected contract')
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()
    deps = dict(root=str(root), output=str(output), sourceSha256=source_closure(root), contractDigest=contract,
                protocol=identity(root / 'atlas/source/source.lock.json'),
                lean=identity(Path(prefix) / 'bin/lean', executable=True),
                python=identity(Path(sys.executable), executable=True), toolchains=toolchain_identities(native=True),
                sysroot=sysroot_digest(prefix),
                programs=[identity(path, executable=True) for path in sessions.executables(root)],
                modules=_modules(output, root), sources=[identity(root / name) for name in SOURCES])
    (output / 'dependencies.json').write_bytes(sessions.encode(deps))
    from qualification import run_process
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH')}
    env['LEAN_PATH'] = search_path(root / 'lean', root / 'lean/.lake/build/lib/lean')
    launches = []
    run_process(root / 'lean', output, 'seed-dependencies',
                [deps['lean']['path'], 'Tests/SeedDependencies.lean'], launches, env=env, timeout=180)
    (output / 'audit.json').write_bytes(sessions.encode(launches[0]))
    _audit(output, deps)
    histories.stage(root, args.authority, output / 'inputs')
    with ThreadPoolExecutor(max_workers=1) as pool:
        campaign = pool.submit(mutations.run, root, output / 'mutations', output / 'inputs')
        observed = _observe(output, deps, root, issue=True)
        (output / 'observations.json').write_bytes(sessions.encode(observed))
        report = campaign.result()
    controls = _controls(output, deps, root, observed, report, deps['modules'],
                         lambda changed: _dependencies(changed, output, None, check_current=False))
    (output / 'evidence-controls.json').write_bytes(sessions.encode(controls))
    families, cases = _inventory(observed, report, controls)
    check_evidence(output, cases, families)
    return families, cases, [identity(path) for path in sorted(output.rglob('*')) if path.is_file()]
