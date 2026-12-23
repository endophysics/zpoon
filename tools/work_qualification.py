"""Receipt-bearing greatest-work gate. Reconsumption never runs archived code."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import subprocess
import sys

import branch_sessions as sessions
from integrity import read_contract
from lean_artifacts import dependency_selected, module_files, search_path
from mutation_module_closure import Closure, sysroot_digest
from observations import identity, source_closure
from review_transport import digest, load, require
import seed_histories
import work_actor_mutations as actor
import work_histories as histories
import work_mutations as mutations
import work_reference as reference

GATE = 'historical-work'
FAMILIES = {'work-arithmetic', 'work-selection', 'work-lifecycle', 'work-eligibility', 'work-state', 'work-audit',
            'work-mutations', 'work-timing'}
SOURCES = ('requirements/current-contract.json', 'requirements/model.json', 'requirements/vendor-zebra.json',
           'profiles/configured-regtest-nu7.json', 'lean/lean-toolchain', 'lean/lakefile.toml', 'toolchains.lock.toml',
           'Cargo.lock', 'crates/offline-native/Cargo.lock', 'crates/zebra-oracle/src/bin/work-zebra-observe.rs',
           'lean/Tests/WorkMutationWitness.lean', 'lean/Tests/SelectionDependencies.lean', 'lean/Tests/Preference.lean',
           'lean/Tests/SelectionTiming.lean',
           'lean/Zcash/Runtime/Historical/SelectionProbe.lean', 'lean/Zcash/Runtime/Historical/BranchProbe.lean',
           'lean/Zcash/Runtime/Historical/BranchMain.lean', 'tools/qualification.py', 'tools/execution.py',
           *(f'lean/Zcash/Chain/Historical/{m}.lean' for m in ('WorkSpec', 'WorkProofs', 'PreferenceSpec',
             'PreferenceExec', 'PreferenceProofs', 'SelectionSpec', 'SelectionExec', 'SelectionProofs', 'RegistryProofs',
             'CutProofs', 'BranchExec', 'BranchSpec', 'BranchJournal', 'BranchProofs', 'BranchSourceProofs', 'SeedExec')),
           *(f'tools/{m}.py' for m in ('work_actor_mutations', 'work_mutations', 'work_qualification', 'work_reference',
             'work_histories', 'work_delivery', 'seed_histories', 'seed_reference', 'branch_reference', 'branch_replay',
             'branch_sessions', 'utxo_provenance_reference', 'sapling_recovery_transport', 'mutation_module_closure',
             'lean_artifacts', 'lean_header', 'review_transport', 'observations')),
           *(f'tests/test_work_{m}.py' for m in ('qualification', 'reference', 'delivery')),
           *('fixtures/' + name for name in seed_histories.FIXTURES))
AUDIT = ('work_unique', 'genesis_header_work', 'edge_work', 'stored_total', 'greatest', 'source_greatest', 'reorder', 'checkedAt_info',
         'register_fresh_rank', 'register_same_key', 'complete_attempt_binding', 'complete_preserves_observation',
         'complete_duplicate', 'pure_attempt_receipts', 'retry_after_deferral', 'attempt_stales_ticket',
         'clock_status_iff', 'consensus_time_rejected', 'localFuture_mono', 'headerChecks_localFuture_iff',
         'register_idempotent', 'managed_start', 'Managed.afterReceive', 'Managed.afterComplete', 'Managed.afterRewind',
         'incumbent', 'stale_owner', 'common_cut', 'stale', 'bound', 'refused', 'publication', 'replay', 'authorized',
         'provenance', 'audit_independent', 'selected_supply')
ROOTS = [actor.ACTOR, 'Tests.SelectionDependencies', 'Tests.Preference', 'Tests.SelectionTiming']


def executables(root):
    programs = sessions.executables(root)
    return (*programs, programs[1].with_name('work-zebra-observe'))


def arguments(parser):
    parser.add_argument('--authority', required=True, type=Path, help='issued pinned Script VM capsule')
    parser.add_argument('--expected-contract-digest', required=True)
    parser.set_defaults(run_component=run)


def _companions(root, graph):
    library = root / 'lean/.lake/build/lib/lean'
    dependency = None
    if dependency_selected(root / 'lean'):
        from ethlib_dependency import verified_library
        dependency = verified_library(root / 'lean')
    return {str(path): digest((dependency if module == 'EthLib' or module.startswith('EthLib.') else library) / path)
            for module in graph.order
            for path in module_files(mutations.module_path(module).with_suffix('.olean')).values()}


def _audit(output, deps):
    launch = load(output / 'audit.json')
    require(launch['label'] == 'selection-dependencies' and launch['exitCode'] == 0 and not launch['timedOut'] and
            launch['command'] == [deps['lean']['path'], 'Tests/SelectionDependencies.lean'], 'foreign selection audit')
    for stream in ('stdout', 'stderr'):
        log = output / f'selection-dependencies.{stream}.log'
        require(identity(log) | {'path': str(Path(deps['output']) / log.name)} == launch[stream], 'changed proof log')
    text = (output / 'selection-dependencies.stdout.log').read_text()
    proofs = [line for line in text.splitlines() if line.startswith('SELECTION_PROOF ')]
    expected = [('Zcash.Validation.Historical.' if n in ('localFuture_mono', 'headerChecks_localFuture_iff')
                 else 'Zcash.Chain.Historical.Selection.') + n for n in AUDIT]
    require([line.split()[1] for line in proofs] == expected and
            all(' axioms ' in line and ' needs ' in line for line in proofs) and 'sorryAx' not in text and
            text.splitlines().count('SELECTION_GUARDS checked') == 1, 'incomplete selection audit')


def _math():
    light, medium, heavy, tiny = 0x220000ff, 0x22000001, 0x21000001, 0x02000100
    groups = {'shorter': ([medium], [light] * 3, 255, 3), 'same-length': ([medium]*2, [light, medium], 510, 256),
              'shared': ([heavy, medium], [heavy, light, light], 65790, 65537),
              'beyond-256': ([tiny, tiny, light], [tiny, tiny], (1 << 256) + 1, 1 << 256)}
    for name, (left, right, a, b) in groups.items():
        require(reference.total_work(left) == a and reference.total_work(right) == b and
                reference.compare_work(left, right) == 1, 'independent quotient: ' + name)
    return {name: list(case) for name, case in groups.items()}


def _observe(root, output, deps, issue=False):
    names = set()
    programs = [item['path'] for item in deps['programs']]
    def session(name, mode, init, commands):
        folder = output / 'sessions' / name
        require(name not in names, 'duplicate history')
        names.add(name)
        unavailable = name == 'unavailable-sha'
        rows = (sessions.run(root, [programs[0]], folder, mode, init, commands, unavailable_sha=unavailable) if issue else
                sessions.consume(folder, mode, init, commands))
        issued = Path(deps['output']) / 'sessions' / name / 'initialize.jsonl'
        sha = programs[1] + '/unavailable' if unavailable else programs[1]
        require(load(folder / 'launch.json')['argv'] == [programs[0], sha, *programs[2:4], str(issued), mode],
                'foreign session launch')
        return rows
    result, words = histories.exercise(output / 'inputs', session)
    require({p.name for p in (output / 'sessions').iterdir()} == names, 'surplus work sessions')
    result['components'] = _math()
    words += [word for left, right, _, _ in result['components'].values() for word in left + right]
    zebra = output / 'zebra'
    result['production'] = (reference.compare(root, zebra, words) if issue else reference.verify(zebra, words))
    manifest = load(zebra / 'manifest.json')
    require(manifest['command'] == [programs[-1]] and manifest['cwd'] == deps['root'] and
            manifest['binary_sha256'] == deps['programs'][-1]['sha256'], 'foreign Zebra comparison')
    return result


def _inventory(result, mutant, runtime):
    require(set(runtime) == {'positive', 'clock-positive', *actor.CASES} and
            [row['id'] for row in mutant['cases']] == ['positive-work', 'positive-rank', *mutations.CASES],
            'wrong mutation obligations')
    groups = {'work-arithmetic': [*result['components'], 'production-quotients'],
              'work-audit': list(result['fork-279']), 'work-eligibility': list(result['supplied-cutoff']),
              'work-state': list(result['coordinates']), 'work-selection': [],
              'work-timing': [f'{run}/{case}' for run in ('clock-delayed', 'clock-retry') for case in result[run]],
              'work-lifecycle': [*result['live-owners'], *('provider/' + k for k in result['provider'])],
              'work-mutations': [row['id'] for row in mutant['cases']] + list(runtime)}
    for name, row in result['fork-478'].items():
        if 'checkpoint' in row:
            family = 'work-audit'
        elif name in ('anchor-unavailable', 'no-implicit-active-eviction', 'pruned-before-478', 'outside-horizon',
                      'original-anchor', 'alternate-anchor', 'inclusive-bound', 'outside-anchor-still-valid',
                      'unavailable-common-cut', 'zero-rollback', 'empty-without-trust') or name.startswith('wrong-'):
            family = 'work-eligibility'
        elif row['status'] in ('stale', 'pending', 'blocked', 'unsupported', 'duplicate', 'rejected', 'unknownParent'):
            family = 'work-lifecycle'
        elif name in ('activation-rollback', 'activation-replayed', 'remove-shielded-and-spend', 'reapply-shielded-and-spend'):
            family = 'work-state'
        else:
            family = 'work-selection'
        groups[family].append(name)
    require(set(groups) == FAMILIES and all(groups.values()) and all(len(set(g)) == len(g) for g in groups.values()),
            'missing or duplicated work cases')
    return ({k: len(v) for k, v in groups.items()},
            [dict(family=k, id=name, executions=1, status='passed') for k, v in sorted(groups.items()) for name in sorted(v)])


def check_evidence(output, cases, families, *, portable_root=None):
    """Use a trusted reader. Portable mode checks source and original observations,
    never the executable availability, toolchain or compiled-module closure."""
    output = Path(output).resolve()
    deps = load(output / 'dependencies.json')
    issued = Path(deps['root'])
    root = Path(portable_root).resolve() if portable_root else Path(__file__).resolve().parents[1]
    require(deps['contractDigest'] == read_contract(root / SOURCES[0])['digest'], 'foreign contract')
    require(deps['sources'] == [identity(root / name) | {'path': str(issued / name)} for name in SOURCES],
            'foreign selection source')
    lock = root / 'atlas/source/source.lock.json'
    require(load(lock)['commit'] == 'fe4349d6a619e05226c261a9b2517c86a5fe18bf' and
            deps['protocol'] == identity(lock) | {'path': str(issued / 'atlas/source/source.lock.json')},
            'foreign protocol selection')
    graph = Closure(root, ROOTS, None)
    require(graph.sources == deps['leanSources'], 'foreign transitive Lean source')
    require([Path(item['path']).name for item in deps['programs']] ==
            [sessions.TARGET, 'sha256-batch', 'blake2b256-batch', 'historical-canopy-reference', 'work-zebra-observe'],
            'wrong tool roles')
    if portable_root is None:
        require(root == issued and str(output) == deps['output'] and source_closure(root) == deps['sourceSha256'] and
                _companions(root, graph) == deps['companions'], 'changed live work closure')
        require(deps['programs'] == [identity(p, executable=True) for p in executables(root)] and
                deps['python'] == identity(Path(sys.executable), executable=True), 'foreign live programs')
        for item in [deps['lean'], *deps['programs']]:
            require(identity(Path(item['path']), executable=True) == item, 'changed live tool')
    _audit(output, deps)
    mutant = mutations.verify(root, output / 'mutations')
    require(mutant['compiler']['sha256'] == deps['lean']['sha256'] and mutant['compiler']['sysroot_sha256'] == deps['sysroot']
            and all(digest(graph.source_files[m]) == sha for m, sha in mutant['sources'].items())
            and all(deps['companions'][k] == v for k, v in mutant['companions'].items()), 'foreign mutation closure')
    runtime = actor.exercise(root, output, deps, issue=False)
    result = _observe(root, output, deps)
    require(sessions.encode(result) == (output / 'observations.json').read_bytes(), 'altered selection observations')
    require((families, cases) == _inventory(result, mutant, runtime), 'wrong work inventory')


def run(root, output, args):
    from zpoon import toolchain_identities
    from qualification import run_process
    contract = read_contract(root / SOURCES[0])['digest']
    require(contract == args.expected_contract_digest, 'work gate requires independent contract')
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=root / 'lean', text=True).strip())
    graph = Closure(root, ROOTS, None)
    deps = dict(root=str(root), output=str(output), sourceSha256=source_closure(root), contractDigest=contract,
                host=platform.system() + '-' + platform.machine(), protocol=identity(root / 'atlas/source/source.lock.json'),
                lean=identity(prefix / 'bin/lean', executable=True), sysroot=sysroot_digest(prefix),
                python=identity(Path(sys.executable), executable=True), toolchains=toolchain_identities(native=True),
                programs=[identity(p, executable=True) for p in executables(root)],
                sources=[identity(root / name) for name in SOURCES], leanSources=graph.sources, companions=_companions(root, graph))
    (output / 'dependencies.json').write_bytes(sessions.encode(deps))
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_SYSROOT', 'LEAN_SRC_PATH')}
    env['LEAN_PATH'] = search_path(root / 'lean', root / 'lean/.lake/build/lib/lean')
    audits = []
    run_process(root / 'lean', output, 'selection-dependencies',
                [deps['lean']['path'], 'Tests/SelectionDependencies.lean'], audits, env=env, timeout=180)
    (output / 'audit.json').write_bytes(sessions.encode(audits[0]))
    _audit(output, deps)
    seed_histories.stage(root, args.authority, output / 'inputs')
    with ThreadPoolExecutor(max_workers=2) as pool:
        mutants = pool.submit(mutations.run, root, output / 'mutations')
        actors = pool.submit(actor.exercise, root, output, deps, issue=True)
        result = _observe(root, output, deps, issue=True)
        (output / 'observations.json').write_bytes(sessions.encode(result))
        families, cases = _inventory(result, mutants.result(), actors.result())
    check_evidence(output, cases, families)
    return families, cases, [identity(p) for p in sorted(output.rglob('*')) if p.is_file()]


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description='Reconsume authenticated original observations only')
    parser.add_argument('--portable-root', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--expected-contract-digest', required=True)
    args = parser.parse_args()
    receipt = load(args.output / 'receipt.json')
    require(receipt['status'] == 'passed' and receipt['gate'] == GATE and
            receipt['executions'] == len(receipt['cases']) == sum(receipt['families'].values()) and
            load(args.output / 'dependencies.json')['contractDigest'] == args.expected_contract_digest, 'wrong selection receipt')
    check_evidence(args.output, receipt['cases'], receipt['families'], portable_root=args.portable_root)
    print('PASS: original observations and selected source reconsumed. Binaries and compiled closures not rechecked.')
