"""Checked Sapling installation, independent expectations and detached observation replay."""
from collections import Counter
import json
import os
from pathlib import Path
from lean_artifacts import search_path
import subprocess
import sys

from historical_capture import records
from historical_v5_bytes import _strict_equal
from integrity import read_contract
from observations import identity, source_closure
from qualification import QualificationError, require, run_process, run_unittest_controls
import sapling_tree_component as component
import sapling_tree_genuine as genuine
import sapling_tree_mutations as mutations

GATE, TARGET = component.GATE, component.TARGET
SOURCES = (
    'tools/sapling_tree_qualification.py', 'tools/sapling_tree_component.py',
    'tools/sapling_tree_component_faults.py', 'tools/sapling_tree_reference.py',
    'tools/sapling_tree_vectors.py', 'tools/sapling_reference.py', 'tests/sapling_tree_evidence_controls.py',
    'tools/sapling_tree_genuine.py', 'tools/sapling_tree_mutations.py',
    'tools/sapling_recovery_transport.py', 'tools/sapling_recovery_reference.py',
    'tools/note_tree_semantic_mutations.py', 'tools/v5_wire_mutations.py',
    'tools/lean_header.py', 'tools/lean_artifacts.py', 'tools/historical_mutation.py',
    'tests/test_sapling_tree_mutations.py',
    'tools/script_vm_capsule.py', 'tools/review_transport.py', 'tools/mixed_block_context.py',
    'tools/historical_capture.py', 'tools/historical_review_capsule.py', 'tools/qualification.py',
    'lean/Tests/SaplingTreeDependencies.lean', 'lean/Tests/SaplingTreeComponent.lean',
    'lean/Zcash/Chain/Historical/SaplingTreeProofs.lean', 'examples/downstream/SaplingTree.lean',
    'lean/Zcash/Validation/Historical/MixedBlockValidationExec.lean',
    'lean/Zcash/Runtime/Historical/MixedBlockProbe.lean', 'lean/Zcash/Runtime/Historical/SaplingTree.lean',
    'crates/offline-native/Cargo.lock', 'crates/offline-native/src/historical/note_tree_probe.rs',
    'crates/offline-native/src/historical/nu5_primitives.rs', 'requirements/vendor-zebra.json',
    'profiles/configured-regtest-nu7.json', 'atlas/source/source.lock.json',
    'atlas/source/zcash-zips-source/protocol/protocol.tex', 'requirements/current-contract.json',
)
PROGRAMS = ('mixed_probe', 'sapling_tree_component', 'note_tree_backend', 'sha_backend', 'blake_backend')
CHECKS = ('useful-positive', 'same-count-substitution', 'missing-pure', 'missing-staged', 'missing-installation')
EXTRA = {
    'sapling-tree-history': ('activation-empty', 'v4-compatibility', 'epoch-reset-nonempty', 'header-and-mmr', 'failure-replacement'),
    'sapling-tree-authorized': tuple(f'v{v}-{step}' for v in (5, 6) for step in ('pure', 'staged', 'installation')),
    'sapling-tree-mutations': mutations.IDS,
    'sapling-tree-dependencies': ('consumer-closure', 'replacement'),
    'sapling-tree-evidence': CHECKS,
}
FAMILIES = component.FAMILIES | EXTRA.keys()


def arguments(parser):
    parser.set_defaults(run_component=run)
    for key in PROGRAMS:
        parser.add_argument('--' + key.replace('_', '-'), type=Path, required=True)
    parser.add_argument('--inputs', type=Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--nu7-observation', type=Path)
    group.add_argument('--script-capsule', type=Path)


def _save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n')


def _load(path):
    row, = records(path.read_bytes())
    return row


def _inventory():
    return [dict(id=name, family=family, executions=1)
            for family, ids in (component.inventory() | EXTRA).items() for name in ids]


def _controls(cases):
    expected = _inventory()
    _strict_equal(cases, expected, 'Sapling tree semantic inventory')
    controls = []
    for label, name in zip(CHECKS, ('sequence/2', 'v4-compatibility', 'v5-pure', 'v6-staged', 'v6-installation'), strict=True):
        altered = [c for c in cases if c['id'] != name]
        require(len(altered) == len(cases) - 1, 'ambiguous control target: ' + name)
        if label == 'same-count-substitution':
            other = next(c for c in cases if c['id'] == 'epoch-reset-nonempty')
            altered.insert(next(i for i, c in enumerate(cases) if c['id'] == name), other)
        try:
            _strict_equal(altered, expected, 'Sapling tree semantic inventory')
        except QualificationError as error:
            controls.append(dict(id=label, removed=name, diagnosis=str(error)))
        else:
            raise QualificationError('undetected Sapling case omission: ' + label)
    return dict(controls=controls)


def _proof(output):
    transcript = (output / 'dependencies.stdout.log').read_text()
    for name in ('validateExact_saplingTree', 'SaplingInstallation.atOutput', 'staged_success_saplingTree',
                 'finishM_success_truthful'):
        require(any(f'.{name}; type ' in line and line.endswith('; no opaque append or history meaning')
                    for line in transcript.splitlines()), 'missing elaborated Sapling consumer: ' + name)
    for name in ('finish_nonTreeNativeMeanings', 'exactNonTreeNativeMeanings_replace'):
        require(any(line.startswith('Sapling residual: ') and line.endswith('.' + name)
                    for line in transcript.splitlines()), 'missing residual native observation: ' + name)
    require('depends on axioms' in transcript and 'sorryAx' not in transcript, 'missing Sapling axioms')


def _dependencies(root, args, source, contract, toolchains):
    lake = os.environ.get('ZPOON_LAKE', 'lake')
    prefix = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()
    programs = {key: identity(getattr(args, key), executable=True) for key in PROGRAMS}
    programs['lean'] = identity(Path(prefix) / 'bin/lean', executable=True)
    programs['python'] = identity(Path(sys.executable), executable=True)
    files = [identity(root / path) for path in SOURCES] + list(programs.values())
    return dict(sourceSha256=source, contractDigest=contract, toolchains=toolchains,
                origin='retained-script' if args.script_capsule else 'current-nu7',
                programs=programs, files=files)


def run(root, output, args):
    from zpoon import toolchain_identities
    source = source_closure(root)
    contract = read_contract(root / 'requirements/current-contract.json')['digest']
    tools = toolchain_identities(native=True)
    deps = _dependencies(root, args, source, contract, tools)
    _save(output / 'dependencies.json', deps)
    selected = genuine.select(root, output / 'genuine', args, source, contract, tools)
    args.sapling_tree_backend = args.note_tree_backend
    args.sapling_tree_corpus = output / 'genuine/blocks'
    (output / 'component').mkdir()
    families, _, _ = component.run(root, output / 'component', args)
    launches = []
    env = {**os.environ, 'LEAN_PATH': search_path(root / 'lean', root / 'lean/.lake/build/lib/lean')}
    run_process(root / 'lean', output, 'dependencies', [deps['programs']['lean']['path'],
                'Tests/SaplingTreeDependencies.lean'], launches, env=env, timeout=60)
    _proof(output)
    observations = genuine.run(root, output / 'genuine', args, selected, launches)
    _save(output / 'observations.json', dict(commands=launches, observations=observations))
    mutations.run(root, output / 'mutations', original_block=args.sapling_tree_corpus / '0000000301.raw')
    cases = _inventory()
    families.update({family: len(ids) for family, ids in EXTRA.items()})
    _save(output / 'controls.json', _controls(cases))
    require(source_closure(root) == source, 'source changed during Sapling tree qualification')
    current = None if args.script_capsule else (args.inputs, args.nu7_observation)
    check_evidence(output, cases, families, current=current)
    if current is None:
        # Challenge the detached reader on disposable copies of this run. These
        # are checker regressions, not extra semantic cases or authorized blocks.
        test = 'sapling_tree_evidence_controls.py'
        _, controls, _ = run_unittest_controls(root, output, gate=GATE, tests=(test,),
            family='sapling-tree-evidence', script_args={test: (str(output),)})
        _save(output / 'reader-controls.json', {'commands': controls})
    return families, cases, [identity(path) for path in sorted(output.rglob('*')) if path.is_file()]


def check_evidence(output, cases, families, *, resolve=None, current=None):
    """Independent reader, never running binaries or importing modules from the evidence."""
    output = Path(output)
    deps = _load(output / 'dependencies.json')
    programs = deps['programs']
    require(set(programs) == {*PROGRAMS, 'lean', 'python'}, 'incomplete Sapling program inventory')
    paths = deps['files'][:len(SOURCES)]
    _strict_equal(deps['files'][len(SOURCES):], list(programs[k] for k in (*PROGRAMS, 'lean', 'python')),
                  'executed Sapling providers')
    def locate(item):
        path = Path(item['path']) if resolve is None else resolve(item['path'])
        _strict_equal(identity(path) | {'path': item['path']}, item, 'Sapling dependency identity')
        return path
    for item in deps['files']:
        locate(item)
    for name, row in zip(SOURCES, paths, strict=True):
        require(row['path'].endswith('/' + name), 'missing Sapling source role: ' + name)
    root = locate(paths[-1]).parents[1]
    require(read_contract(locate(paths[-1]))['digest'] == deps['contractDigest'], 'foreign selected contract')
    if resolve is None:
        require(source_closure(root) == deps['sourceSha256'], 'stale Sapling source')
    lane = output / 'genuine'
    require(resolve is None or current is None, 'detached Sapling evidence cannot import live authority')
    if deps['origin'] == 'current-nu7':
        require(current is not None, 'current-nu7 requires live capture; detached export and verification unsupported')
    _strict_equal(_load(output / 'controls.json'), _controls(cases), 'omission controls')
    _strict_equal(families, dict(Counter(c['family'] for c in cases)), 'required Sapling tree families')
    _strict_equal(component.check_evidence(output / 'component'), {k: families[k] for k in component.FAMILIES},
                  'independent Sapling comparisons')
    _proof(output)
    report = _load(output / 'observations.json')
    proof, actor = report['commands']
    for call, label, directory in ((proof, 'dependencies', output), (actor, genuine.LABEL, lane)):
        require(call['label'] == label and call['exitCode'] == 0 and call['timedOut'] is False,
                'unsuccessful Sapling evidence command')
        for stream in ('stdout', 'stderr'):
            require(locate(call[stream]) == directory / f'{label}.{stream}.log', 'foreign observation stream')
    require(proof['command'] == [programs['lean']['path'], 'Tests/SaplingTreeDependencies.lean'],
            'foreign consumer proof')
    require(locate(actor['stdin']) == lane / 'attempts.jsonl' and actor['pureSelection'] == list(genuine.PURE),
            'missing pure and staged observation')
    argv = actor['command']
    require(argv == [programs[k]['path'] for k in ('mixed_probe', 'sha_backend', 'blake_backend')] +
            ['--sapling-tree-history', str(Path(actor['stdin']['path']).with_name('initialize.jsonl')),
             '--note-tree', programs['note_tree_backend']['path']], 'wrong checked history invocation')
    _strict_equal(report['observations'], genuine.check_evidence(lane, root, deps, current=current),
                  'original installed Sapling results')
    mutations.check_evidence(output / 'mutations', root=root, compiler=programs['lean'])
