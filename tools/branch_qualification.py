"""Complete-state branch qualification. No archived code is run by check_evidence."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
import sys

import branch_mutations as mutations
import branch_native as native
import branch_reference as reference
import branch_replay as replay
import branch_sessions as sessions
import branch_shielded
from integrity import read_contract
from lean_artifacts import module_files
from mutation_module_closure import _members
from observations import identity, source_closure
from review_transport import digest, load, require

GATE = 'historical-branch'
FAMILIES = {'branch-operations', 'branch-activations', 'branch-native', 'branch-supplied', 'branch-mutations',
            'branch-lifecycle', 'branch-shielded'}
SOURCES = ('requirements/current-contract.json', 'profiles/configured-regtest-nu7.json', 'requirements/vendor-zebra.json',
           'lean/lean-toolchain', 'lean/lakefile.toml', 'toolchains.lock.toml',
           branch_shielded.HEADERS,
           'crates/offline-native/Cargo.lock', 'Cargo.lock', 'examples/downstream/Branch.lean',
           'lean/Tests/BranchMutationWitness.lean', 'lean/Zcash/Runtime/Historical/BranchMain.lean',
           'lean/Zcash/Runtime/Historical/BranchProbe.lean', 'tools/lean_header.py', 'tools/lean_artifacts.py',
           'tools/mutation_module_closure.py', 'tools/nu8_native_controls.py', 'tools/utxo_provenance_reference.py',
           'tools/historical_difficulty_vectors.py', 'tools/script_vm_capsule.py', 'tests/test_branch_reference.py',
           'tools/sapling_recovery_transport.py', 'tools/sapling_recovery_reference.py',
           'tools/historical_reports.py', 'tools/report_transport.py',
           *(f'tools/branch_{name}.py' for name in ('qualification', 'native', 'reference', 'reference_cases',
                                                   'replay', 'sessions', 'mutations', 'shielded')),
           *(f'lean/Zcash/Chain/Historical/Branch{name}.lean' for name in
             ('Spec', 'Journal', 'Exec', 'Proofs', 'HistoryProofs', 'LedgerProofs', 'SourceProofs')))


# The actor's mutation roots intentionally exclude proofs. Retain the
# audited public proof modules separately, including their private bodies.
PROOFS = tuple(Path('Zcash/Chain/Historical') / ('Branch' + name + 'Proofs.olean')
               for name in ('', 'History', 'Ledger', 'Source'))


def _proofs(output, root=None):
    directory = output / 'proofs'
    roles = {}
    for module in PROOFS:
        for relative in module_files(module).values():
            target = directory / relative
            if root is not None:
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(root / 'lean/.lake/build/lib/lean' / relative, target)
            roles[relative.as_posix()] = digest(target)
    _members(directory, {Path(path) for path in roles})
    return roles


def arguments(parser):
    parser.add_argument('--authority', required=True, type=Path, help='issued pinned Script VM capsule')
    parser.add_argument('--corpus', required=True, type=Path, help='configured NU7 corpus directory')
    parser.add_argument('--expected-contract-digest', required=True)
    parser.set_defaults(run_component=run)


def _rows(observations, mutation_report):
    branch = observations['checked']
    groups = {'branch-operations': list(branch['complete_branch_operations']),
              'branch-lifecycle': list(branch['lifecycle']),
              'branch-shielded': observations['shielded']['cases'],
              'branch-activations': [f'H{height}' for height in branch['restored_activations']],
              'branch-native': list(observations['native']['states']),
              'branch-supplied': observations['supplied']['families'],
              'branch-mutations': [row['id'] for row in mutation_report['cases'] + mutation_report['actor']['cases']]}
    require(set(groups) == FAMILIES and all(groups.values()), 'missing branch control family')
    return ({key: len(rows) for key, rows in groups.items()},
            [dict(family=key, id=name, executions=1, status='passed')
             for key, rows in sorted(groups.items()) for name in sorted(rows)])


def _reader_controls(data, states):
    """Use genuine forward cuts. A self-agreeing Lean omission still has to
    disagree with the independently captured native state, at the right field."""
    key = 'original_h477'
    parent = states[key]
    controls = {
        'header-work': ({'headerWork': parent['headerWork'][1:]}, 'derivedHeaderWork'),
        'prefix-key': ({'maps': {**parent['maps'], 'prefix': parent['maps']['prefix'][:-1]}}, 'maps.prefix'),
        'child-as-parent': (states['alternative_h478'], 'snapshot metadata and stored reserve'),
    }
    for name, (patch, field) in controls.items():
        try:
            native.compare(data, {**states, key: {**parent, **patch}})
        except ValueError as exc:
            require(str(exc) == f'{key}.{field}: native/actor difference', f'{name}: wrong comparison refused')
        else:
            raise ValueError(f'{name}: native comparator missed a changed observation')
    return sorted(controls)


def _observe(output, deps, data, source, *, issue=False):
    require(__debug__, 'supplied-state controls require Python assertions')
    names = set()
    programs = [item['path'] for item in deps['programs']]

    def session(name, mode, initialize, commands):
        require(name not in names, 'duplicate session')
        names.add(name)
        folder = output / 'sessions' / name
        if issue:
            rows = sessions.run(source, [programs[0]], folder, mode, initialize, commands)
        else:
            rows = sessions.consume(folder, mode, initialize, commands)
        expected = Path(deps['output']) / 'sessions' / name / 'initialize.jsonl'
        require(load(folder / 'launch.json')['argv'] == [*programs, str(expected), mode], 'session binary substitution')
        return rows

    result = replay.exercise(data, session)
    shielded = branch_shielded.exercise(data, session, output, load(source / branch_shielded.HEADERS), issue=issue)
    require({p.name for p in (output / 'sessions').iterdir()} == names, 'surplus sessions')
    return {'checked': result['comparisons'], 'native': native.compare(data, result['states']), 'shielded': shielded,
            'supplied': reference.check(), 'readerRefusals': _reader_controls(data, result['states'])}


def _bind_mutations(root, output, deps):
    """Bind the two isolated builds to this issuer's actual source and providers."""
    directory = output / 'mutations'
    report = load(directory / 'report.json')
    for folder, record in (('pristine', report), ('actor-pristine', report['actor'])):
        require(record['compiler'] == deps['lean']['sha256'] and record['sysroot'] == report['sysroot'],
                'foreign mutation compiler')
        base = directory / folder / 'lean'
        for path in base.rglob('*.lean'):
            name = path.relative_to(base)
            require(digest(path) == digest(root / 'lean' / name), 'foreign mutation baseline: ' + str(name))
    binaries = deps['programs'][1:]
    require(report['actor']['binaries'] == {Path(p['path']).name: p['sha256'] for p in binaries},
            'different providers in mutation campaign')
    for name in mutations.ACTOR_MUTANTS:
        for kind in ('baseline-', 'session-'):
            launch = load(directory / (kind + name) / 'launch.json')
            require(launch['argv'][0] == deps['lean']['path'] and
                    launch['argv'][5:8] == [p['path'] for p in binaries], 'foreign actor launch')


def check_evidence(output, cases, families, *, resolve=None):
    output = Path(output)
    deps = load(output / 'dependencies.json')

    def locate(item):
        path = Path(item['path']) if resolve is None else resolve(item['path'])
        require(identity(path) | {'path': item['path']} == item, 'changed dependency: ' + item['path'])
        return path

    root = locate(deps['sources'][0]).parents[1]
    for name, item in zip(SOURCES, deps['sources'], strict=True):
        require(item['path'] == str(Path(deps['root']) / name) and locate(item) == root / name, 'wrong source role ' + name)
    require(deps['contractDigest'] == read_contract(root / SOURCES[0])['digest'], 'foreign branch contract')
    require(_proofs(output) == deps['proofs'], 'changed proof module group')
    locate(deps['lean'])
    locate(deps['python'])
    lock = locate(deps['protocol'])
    require(deps['protocol']['path'] == str(Path(deps['root']) / 'atlas/source/source.lock.json') and
            load(lock)['commit'] == 'fe4349d6a619e05226c261a9b2517c86a5fe18bf', 'wrong source selection')
    if resolve is None:
        require(source_closure(root) == deps['sourceSha256'] and str(output) == deps['output'], 'stale branch evidence')
    for item, name in zip(deps['programs'], (sessions.TARGET, 'sha256-batch', 'blake2b256-batch',
                                            'historical-canopy-reference'), strict=True):
        require(Path(item['path']).name == name, 'wrong provider role')
        locate(item)
    data = native.check(output / 'native')
    require(load(Path(data['custody']))['binary']['sha256'] == deps['programs'][-1]['sha256'], 'different native providers')
    _bind_mutations(root, output, deps)
    mutations.check(output / 'mutations')
    expectations = _observe(output, deps, data, root)
    require(expectations == load(output / 'observations.json'), 'branch evidence disagrees with reconsumption')
    require((families, cases) == _rows(expectations, load(output / 'mutations/report.json')), 'wrong branch case inventory')


def run(root, output, args):
    from zpoon import toolchain_identities
    contract = read_contract(root / SOURCES[0])['digest']
    require(contract == args.expected_contract_digest, 'branch gate requires the independently selected contract')
    prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()
    deps = dict(root=str(root), output=str(output), sourceSha256=source_closure(root), contractDigest=contract,
                protocol=identity(root / 'atlas/source/source.lock.json'), lean=identity(Path(prefix) / 'bin/lean', executable=True),
                toolchains=toolchain_identities(native=True), python=identity(Path(sys.executable), executable=True),
                programs=[identity(path, executable=True) for path in sessions.executables(root)],
                proofs=_proofs(output, root),
                sources=[identity(root / name) for name in SOURCES])
    (output / 'dependencies.json').write_bytes(sessions.encode(deps))
    with ThreadPoolExecutor(max_workers=1) as pool:
        campaign = pool.submit(mutations.run, root, output / 'mutations', args.authority)
        data = native.run(root, output / 'native', args.authority, args.corpus)
        observations = _observe(output, deps, data, root, issue=True)
        (output / 'observations.json').write_bytes(sessions.encode(observations))
        campaign.result()
    families, cases = _rows(observations, load(output / 'mutations/report.json'))
    check_evidence(output, cases, families)
    return families, cases, [identity(path) for path in sorted(output.rglob('*')) if path.is_file()]
