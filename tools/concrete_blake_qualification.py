"""Paired original-byte acceptance with a trapped external BLAKE interface."""
from collections import Counter
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

import blake2b256_controls as primitive
import concrete_blake_build as build
import concrete_blake_build_controls as binding
import concrete_blake_sessions as sessions
from historical_v5_bytes import _strict_equal as equal, _expect_refusal
from integrity import read_contract
import mixed_block_reference as mixed
from observations import identity, sha256, source_closure
from qualification import require, run_process
from review_transport import load

GATE = 'concrete-blake'
NATIVE = ('sha_backend', 'blake_backend', 'note_tree_backend')
PROFILE = 'profiles/configured-regtest-nu7.json'
MONITOR = 'tools/concrete_blake_monitor.py'
PROOFS = ('validateExact_source', 'validateExactM_step', 'Step.mixed', 'Step.source',
          'staged_success_pure', 'Step.checked', 'Step.saplingTree')
RUNTIME = ('MixedBlockProbe.serveCheckedHistory', 'MixedBlockProbe.localBatch', 'MixedBlockProbe.finish',
           'ScriptTrace.answer', 'ScriptTrace.Capture.exchange', 'ScriptBackend.Backend.localBlake',
           'History.concreteExchange', 'ConcreteBlake.exchange', 'MixedBlockValidation.finishMConcreteRecovery')
# The independent known answers and the offset/high-word challenges predate
# this component. Reuse only the unchanged primitive slice, never its binary.
ALGORITHM = 'a88a1f906dbd6fdd449bd78eeeaf1da20e752f294d7afb03ff6d9535d6e1b8ef'
SOURCES = ('requirements/current-contract.json', PROFILE, MONITOR, 'lean/Tests/Blake2b256Vectors.lean',
           'lean/Zcash/Primitives/Blake2b256/Compression/LICENSE-CC0', 'fixtures/golden/blake2b256.json',
           'lean/Zcash/Primitives/Blake2b/Compression.lean', 'lean/Zcash/Primitives/Blake2b/Digest.lean',
           'lean/Zcash/Primitives/Blake2b/CompressionProofs.lean', 'lean/Zcash/Primitives/Blake2b/Model.lean',
           'lean/Zcash/Primitives/Blake2b/Proofs.lean',
           'lean/Tests/ConcreteBlakeDependencies.lean', 'lean/Tests/ConcreteBlakeRuntime.lean',
           'tools/sapling_recovery_transport.py', 'tools/sapling_recovery_reference.py',
           'tools/historical_script_history.py', 'tools/historical_script_qualification.py',
           'tools/historical_script_reference.py', 'tools/v3_signature_digest_cases.py', 'tools/v4_signature_digest_cases.py',
           'lean/Zcash/Validation/Historical/ConcreteBlakeExec.lean',
           'lean/Zcash/Validation/Historical/ConcreteBlakeProofs.lean',
           'lean/Zcash/Runtime/Historical/MixedBlockProbe.lean', 'lean/Zcash/Runtime/Historical/ScriptTrace.lean',
           'lean/Zcash/Runtime/Historical/ScriptBackend.lean', 'lean/Zcash/Runtime/Historical/History.lean',
           'lean/Zcash/Runtime/Historical/SaplingTreePureReplay.lean', 'lean/Zcash/Runtime/SignatureDigest/Blake2b.lean',
           'examples/downstream/Blake2b256.lean', 'atlas/source/source.lock.json', 'crates/offline-native/Cargo.lock',
           'Cargo.lock', 'toolchains.lock.toml', 'requirements/vendor-zebra.json')
AUDITS = {'proof': 'Tests/ConcreteBlakeDependencies.lean', 'runtime': 'Tests/ConcreteBlakeRuntime.lean',
          'downstream': '../examples/downstream/Blake2b256.lean'}
TRAPS = {'batch': [], 'parent': ['--history-lines'], 'next': ['--history-lines'], 'script': ['--script-primitive-lines']}
GROUPS = {
    'concrete-blake-build': binding.CASES,
    'concrete-blake-proof': (*PROOFS, 'premise-rejection', 'runtime-closure', 'downstream'),
    'concrete-blake-original': ('v5-full-installation', 'v6-full-installation', 'pure-exact-v5', 'pure-exact-v6',
                                'sapling-v5', 'sapling-v6', 'header-parent-next', 'nonempty-reset'),
    'concrete-blake-script': ('v5-ecdsa', 'v6-ecdsa', *sessions.FORK),
    'concrete-blake-refusal': (*sessions.LIMITS, 'nu8-at', 'nu8-after', sessions.POISON, sessions.WRONG_EXPANSION,
                               'replacement-and-successor'),
    'concrete-blake-selection': ('default-native', 'trapped-local', 'ordinary-local', 'fallback-batch', 'fallback-parent',
                                 'fallback-next', 'fallback-script', *sessions.REPLAYS),
    'concrete-blake-evidence': ('omitted-proof', 'omitted-history', 'omitted-script', 'relabelled-local',
                                'foreign-state', 'missing-replay', 'substituted-ecdsa', 'wrong-sapling',
                                'wrong-header', 'wrong-history', 'wrong-personalization'),
}


def arguments(parser):
    parser.set_defaults(run_component=run)
    for key in (*NATIVE, 'script_capsule'):
        parser.add_argument('--' + key.replace('_', '-'), type=Path, required=True)
    evidence = parser.add_mutually_exclusive_group(required=True)
    evidence.add_argument('--algorithm-evidence', type=Path, help='original pinned primitive campaign')
    evidence.add_argument('--fresh-algorithm', action='store_true', help='build and retain all four primitive variants')


def _save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n')


def _inventory():
    return [dict(family=group, id=case, executions=1) for group, cases in GROUPS.items() for case in cases]


def _algorithm(output, root, contract, deps, record):
    path = output / 'algorithm.raw'
    folder = output / 'primitive'
    if 'primitive' in deps:
        require(not path.exists(), 'ambiguous primitive evidence')
        campaign = folder / 'campaign.json'
        equal(identity(campaign) | {'path': str(Path(deps['output']) / 'primitive/campaign.json')},
              deps['primitive'], 'fresh primitive campaign')
        report = load(campaign)
        equal(report['sourceSha256'], deps['sourceSha256'], 'stale primitive source')
        equal(report['contractSha256'], contract['digest'], 'stale primitive contract')
        primitive.check_fresh(root, folder, deps, contract, record['tools'], report)
    else:
        require(not folder.exists() and sha256(path) == ALGORITHM, 'unrecognized primitive evidence')
        report = load(path)
    base = report['baseline']
    require(report['status'] == 'passed' and base['executions'] == 34 and not base['mismatches'] and
            base['proof'] == 'passed' and sha256(root / SOURCES[3]) == report['vectors']['sha256'],
            'unqualified primitive vectors')
    equal(base['actual'], load(root / 'fixtures/golden/blake2b256.json')['expected'], 'primitive golden answers')
    equal([(m['id'], m['executions'], len(m['mismatches'])) for m in report['mutants']],
          [('offset-exec', 34, 10), ('offset-coupled', 34, 10), ('high-coupled', 34, 5)],
          'primitive offset/counter evidence')
    selected = {row['name']: row['semantic_digest'] for row in contract['definitions']}
    for name, pair in base['scopedIntegrity']['semanticDigests'].items():
        require(pair['observed'] == pair['selected'] == selected[name], 'primitive drift: ' + name)
    claims = {r['name_text']: r for r in contract['declarations']}
    for name, claim in base['scopedIntegrity']['claims'].items():
        same = claims[name]
        require(same['type_digest'] == claim['typeSha256'] and same['axioms'] == claim['axioms'],
                'primitive assumptions changed: ' + name)


def _proof(proof):
    require('sorryAx' not in proof, 'unproved declaration in axiom audit')
    for name in PROOFS:
        full = 'Zcash.Validation.Historical.ConcreteBlake.' + name
        require(f'CONCRETE_BLAKE_AUDIT {full}; axioms #[propext, Classical.choice, Quot.sound]' in proof and
                f'CONCRETE_BLAKE_TYPE_HASH {full} ' in proof and f'CONCRETE_BLAKE_TYPE {full}:' in proof,
                'missing model proof audit: ' + name)
    for marker in ('STAGED_TYPE', 'TYPE_CONTRACT_OK', 'PREMISE_REJECTION_OK'):
        require('CONCRETE_BLAKE_' + marker in proof, 'missing type guard: ' + marker)


def _audit(output):
    _proof((output / 'proof.stdout.log').read_text())
    runtime = (output / 'runtime.stdout.log').read_text()
    for name in RUNTIME:
        require(any(line.startswith('CONCRETE_BLAKE_RUNTIME ') and line.split(' -> ')[0].endswith('.' + name)
                    for line in runtime.splitlines()), 'missing runtime audit: ' + name)
    require('checked Zcash bodies: no unreviewed runtime substitution or sorry' in runtime,
            'missing executable audit')
    below, boundary, after, registry = sessions.lines(output / 'nu8.stdout.log')
    for height, row in enumerate((below, boundary, after), 598):
        require(row['parentHeight'] == height and row['cutoffHeight'] == 600 and row['outcome'] == 'passed',
                'wrong NU8 supplied state')
        stage, kind, code = ('decode', 'source', 'truncated') if height == 598 else ('prepare', 'capability', 'nu8')
        expected = dict(stage=stage, kind=kind, code=code, stateUnchanged=True, shaCalls=0, blakeCalls=0, providerCalls=0)
        equal(row['observations'], [expected, expected], 'counted NU8 preflight')
    require(registry['id'] == 'draft-registries', 'missing NU8 registry')


def _monitor(programs, root):
    return ('#!' + programs['python']['path'] + ' -B\n').encode() + (root / MONITOR).read_bytes()


def _default(output, frames):
    # No mode switch, no audit instrumentation. Check the original structural
    # actor, using a real block and a counted one-shot provider.
    expected = frames[424]['request']
    equal(load(output / 'default.input.jsonl'), expected, 'unflagged original input')
    row, = sessions.lines(output / 'default.stdout.log')
    result = mixed.evaluate(expected)
    trace = mixed.expected_trace(expected, result)
    equal(row, dict(request=expected, provider='lean-staged', status='ok', trace=trace, combined=None,
                    **{k: result[k] for k in ('block', 'span', 'headerSpan', 'countSpan', 'occurrences',
                                              'transactionRoot', 'authorizationRoot', 'legacyTailMutated',
                                              'duplicateTxids')}), 'unflagged native result')
    batches = [b for b in trace if 'personalization' in b['requests'][0]]
    require(batches, 'no default BLAKE demand')
    equal(list(sessions.lines(output / 'default.wire.jsonl')), [dict(channel='batch')] * len(batches),
          'unflagged native calls')


def _traps(output):
    # Reach the very same trap with actual native requests, including a Script
    # BLAKE operation rather than merely launching a multi-purpose process.
    wire = sessions.lines(output / 'native.wire.jsonl')
    selected = {}
    for call in wire:
        channel = call['channel']
        if channel == 'script' and call['requests'][0]['kind'] != 'blake':
            continue
        if channel == 'history':
            channel = ('parent', 'next')[call['requests'][0]['occurrence']]
        selected.setdefault(channel, call)
        if len(selected) == len(TRAPS):
            break
    require(selected.keys() == TRAPS.keys(), 'native route did not reach each external boundary')
    batch = next(b['requests'] for row in sessions.lines(output / 'native.stdout.log') for b in row.get('trace', ())
                 if b['requests'] and 'personalization' in b['requests'][0])
    return {k: v.get('requests', batch) for k, v in selected.items()}


def _launches(deps, original):
    paths = {k: v['path'] for k, v in deps['programs'].items()}
    monitor = str(original / 'monitor')
    lean_path = build.environment(deps['programs'], original, imports=True)
    for label, script in AUDITS.items():
        yield label, [paths['lean'], script], None, lean_path, 0, 120
    yield 'nu8', [paths['nu8_probe']], None, {}, 0, 60
    yield 'default', [paths['mixed_probe'], paths['sha_backend'], monitor], original / 'default.input.jsonl', dict(
        ZPOON_MONITOR_WIRE=str(original / 'default.wire.jsonl'), ZPOON_MONITOR_NATIVE=paths['note_tree_backend'],
        ZPOON_MONITOR_BLAKE=paths['blake_backend']), 0, 60
    for label, flag in (*sessions.MODES.items(), ('ordinary', sessions.MODES['local'])):
        env = dict(ZPOON_MONITOR_WIRE=str(original / f'{label}.wire.jsonl'),
                   ZPOON_MONITOR_NATIVE=paths['note_tree_backend'])
        if label == 'native':
            env['ZPOON_MONITOR_BLAKE'] = paths['blake_backend']
        command = [paths['mixed_probe'], paths['sha_backend'], monitor, flag, str(original / 'initialize.jsonl'),
                   '--note-tree', monitor]
        if label != 'ordinary':
            command.extend(['--blake-audit', ','.join(map(str, sessions.HEIGHTS))])
        yield label, command, original / f'{label}.input.jsonl', env, 0, 1800
    for channel, args in TRAPS.items():
        label = 'trap-' + channel
        env = dict(ZPOON_MONITOR_WIRE=str(original / f'{label}.wire.jsonl'),
                   ZPOON_MONITOR_NATIVE=paths['note_tree_backend'])
        yield label, [monitor, *args], original / f'{label}.input.jsonl', env, 78, 20


def _check_launches(root, output, deps, report, locate):
    original = Path(deps['output'])
    equal(report['prerequisites'], deps['prerequisites'], 'foreign campaign build or integrity record')
    require((output / 'monitor').read_bytes() == _monitor(deps['programs'], root), 'foreign operation monitor')
    for call, (label, argv, stdin, env, exit_code, timeout) in zip(report['commands'], _launches(deps, original), strict=True):
        expected = dict(label=label, command=argv, env=env, cwd=str(original / 'build/lean'),
                        exitCode=exit_code, timedOut=False, timeoutSeconds=timeout)
        paths = {s: original / f'{label}.{s}.log' for s in ('stdout', 'stderr')}
        if stdin:
            paths['stdin'] = stdin
        for key, path in paths.items():
            item = call[key]
            require(item['path'] == str(path) and locate(item) == output / path.name, label + ' wrong ' + key)
            expected[key] = item
        equal(call, expected, label + ' exact launch')
    for channel, requests in _traps(output).items():
        name = 'trap-' + channel
        equal(load(output / f'{name}.input.jsonl'), requests, 'actual trapped request')
        expected = dict(channel='history' if channel in ('parent', 'next') else channel)
        if channel != 'batch':
            expected['requests'] = requests
        equal(list(sessions.lines(output / f'{name}.wire.jsonl')), [expected], 'external trap ' + channel)
        require(not (output / f'{name}.stdout.log').stat().st_size, 'trap returned a digest')


def _controls(output, results):
    rejected = {}

    def refuse(label, reason, action):
        detail = _expect_refusal(action, label)
        require(reason in detail, label + ': unrelated refusal: ' + detail)
        rejected[label] = detail

    cases = _inventory()
    changed = [dict(c, id='replay-job') if c['id'] == 'replay-digest' else c for c in cases]
    refuse('missing-replay', 'case identity', lambda: equal(changed, cases, 'case identity'))
    proof = (output / 'proof.stdout.log').read_text().replace('ConcreteBlake.Step.mixed;', 'ConcreteBlake.Step.source;')
    refuse('omitted-proof', 'missing model proof audit: Step.mixed', lambda: _proof(proof))
    changed = deepcopy(results)
    changed['local']['snapshots']['original-425']['after'] = changed['local']['snapshots']['original-425']['before']
    refuse('foreign-state', 'original-425.after', lambda: sessions.compare(changed))

    def find(path, label):
        return next(r for r in sessions.lines(output / path) if r.get('request', {}).get('id') == label)

    native = find('native.stdout.log', 'original-300')
    native['blakeMode'] = 'local'
    sessions._selection(native, 'local')
    # A label edit passes selection but cannot suppress the external batch.
    external = next(call for call in sessions.lines(output / 'native.wire.jsonl') if call['channel'] == 'batch')
    refuse('relabelled-local', 'local wire', lambda: sessions._wire(native, 'local', iter([external]), Counter()))
    row = find('local.stdout.log', 'original-300')
    calls = [r for r in sessions.lines(output / 'local.wire.jsonl') if r['channel'] == 'script' and
             r['requests'][0]['context']['job'] == row['request']['job']]
    altered = next(r for r in calls if r['requests'][0]['event']['kind'] == 'verify')
    for entry in (altered['requests'][0], altered['replies'][0]['request']):
        entry['event']['digest'] = '00' * 32
    refuse('substituted-ecdsa', 'digest', lambda: sessions._wire(row, 'local', iter(calls), Counter()))

    frame = find('local.input.jsonl', 'original-425')
    healthy = find('local.stdout.log', 'original-425')

    def wrong(batch, field='digest'):
        reply = batch['replies'][0]
        raw = bytes.fromhex(reply[field])
        reply[field] = (bytes([raw[0] ^ 1]) + raw[1:]).hex()
        if field == 'personalization':
            batch['requests'][0][field] = reply[field]

    for label, reason, change in (
        ('omitted-history', 'missing checked MMR root handoff', lambda r: r['historyTrace'].pop()),
        ('omitted-script', 'script replay exhaustion', lambda r: r['scriptCheck']['batches'].pop()),
        ('wrong-sapling', 'Sapling signing transcript', lambda r: wrong(r['saplingTrace'][-1])),
        ('wrong-header', 'source primitive transcript', lambda r: wrong(r['trace'][-1])),
        ('wrong-history', 'original-425.mmr-', lambda r: wrong(r['historyTrace'][-1])),
        ('wrong-personalization', 'source primitive transcript', lambda r: wrong(r['trace'][-1], 'personalization')),
    ):
        changed = deepcopy(healthy)
        change(changed)
        refuse(label, reason, lambda: sessions.check_frame(frame, changed, 425))
    equal(sorted(rejected), sorted(GROUPS['concrete-blake-evidence']), 'evidence control inventory')
    return rejected


def _observe(output, root, frames):
    _default(output, frames)
    results = {mode: sessions.session(output, mode, frames, root / PROFILE) for mode in sessions.MODES}
    sessions.compare(results)
    return dict(results=results, ordinary=sessions.ordinary(output), controls=_controls(output, results))


def check_evidence(output, cases, families, *, resolve=None):
    output = Path(output)
    equal(cases, _inventory(), 'concrete BLAKE case identity')
    equal(families, {key: len(rows) for key, rows in GROUPS.items()}, 'concrete BLAKE families')
    deps = load(output / 'dependencies.json')

    def locate(item):
        path = Path(item['path']) if resolve is None else resolve(item['path'])
        equal(identity(path) | {'path': item['path']}, item, 'sealed dependency')
        return path

    require(set(deps['programs']) == {*NATIVE, *build.ACTORS, 'lean', 'python'}, 'incomplete provider inventory')
    for item in deps['programs'].values():
        locate(item)
    root = locate(deps['sources'][0]).parents[1]
    for name, item in zip(SOURCES, deps['sources'], strict=True):
        require(item['path'] == str(Path(deps['root']) / name), 'wrong source role ' + name)
        locate(item)
    if resolve is None:
        require(root == Path(deps['root']) and output == Path(deps['output']) and
                source_closure(root) == deps['sourceSha256'], 'stale source or output')
    contract = read_contract(root / 'requirements/current-contract.json')
    require(contract['digest'] == deps['contractDigest'], 'unselected concrete route contract')
    record, export = build.verify(root, output, deps, contract, locate, fresh=False)
    _algorithm(output, root, contract, deps, record)
    _audit(output)
    report = load(output / 'observations.json')
    equal(report['binding'], binding.exercise(root, output, deps, contract, record, export), 'build controls')
    _check_launches(root, output, deps, report, locate)
    equal(report['observations'], _observe(output, root, sessions.originals(output)), 'paired evidence')


def run(root, output, args):
    from zpoon import toolchain_identities
    programs = {key: identity(getattr(args, key), executable=True) for key in NATIVE}
    programs['python'] = identity(Path(sys.executable), executable=True)
    contract = read_contract(root / 'requirements/current-contract.json')
    deps = dict(root=str(root), output=str(output), sourceSha256=source_closure(root), contractDigest=contract['digest'],
                programs=programs, sources=[identity(root / name) for name in SOURCES], toolchains=toolchain_identities(native=True),
                reference=dict(python=sys.version, blakeModule=hashlib.blake2b.__module__))
    if not args.fresh_algorithm:
        shutil.copyfile(args.algorithm_evidence, output / 'algorithm.raw')
    issued = args.script_capsule.resolve(strict=True)
    shutil.copyfile(issued / 'script-vm-capsule.json', output / 'script-capsule.raw')
    for name in ('initialize.jsonl', 'script-fork.input.jsonl'):
        shutil.copyfile(issued / 'output/history' / name, output / name)
    frames = sessions.originals(output)
    build.issue(root, output, deps, contract)
    if args.fresh_algorithm:
        folder = output / 'primitive'
        vector = folder / primitive.ZEBRA_VECTOR
        vector.parent.mkdir(parents=True)
        shutil.copyfile(root / primitive.ZEBRA_VECTOR, vector)
        lake = load(output / 'build.json')['tools']['lake']['path']
        campaign = primitive.run(root, folder, lake, contract, mutations=True)
        campaign.update(status='passed', sourceSha256=deps['sourceSha256'], contractSha256=contract['digest'])
        _save(folder / 'campaign.json', campaign)
        deps['primitive'] = identity(folder / 'campaign.json')
    _save(output / 'dependencies.json', deps)

    def locate(item):
        path = Path(item['path'])
        equal(identity(path, executable=True), item, 'changed build tool')
        return path

    record, export = build.verify(root, output, deps, contract, locate, fresh=True)
    _algorithm(output, root, contract, deps, record)
    controls = binding.exercise(root, output, deps, contract, record, export)
    monitor = output / 'monitor'
    monitor.write_bytes(_monitor(programs, root))
    monitor.chmod(0o700)
    _save(output / 'default.input.jsonl', frames[424]['request'])
    commands = []
    for label, argv, stdin, extra, status, timeout in _launches(deps, output):
        if label in sessions.MODES or label == 'ordinary':
            requests = ((frame for frame, _ in sessions.ordinary_steps(output) if frame is not None)
                        if label == 'ordinary' else sessions.attempts(frames, label))
            with stdin.open('x') as out:
                for frame in requests:
                    out.write(json.dumps(frame, separators=(',', ':')) + '\n')
        if label == 'trap-batch':
            for name, requests in _traps(output).items():
                _save(output / f'trap-{name}.input.jsonl', requests)
        env = {} if label in AUDITS else {k: v for k, v in os.environ.items() if not k.startswith('ZPOON_MONITOR_')}
        cwd = output / 'build/lean'
        _, _, rc = run_process(cwd, output, label, argv, commands, stdin=stdin,
                               env=env | extra, timeout=timeout, check=False, read_transcript=False)
        commands[-1].update(env=extra, cwd=str(cwd))
        require(rc == status, f'{label}: unexpected exit {rc}; see {label}.stderr.log')
        if label == 'nu8':
            _audit(output)
    report = dict(commands=commands, prerequisites=deps['prerequisites'], binding=controls,
                  observations=_observe(output, root, frames))
    _save(output / 'observations.json', report)
    _check_launches(root, output, deps, report, lambda item: Path(item['path']))
    require(deps['sourceSha256'] == source_closure(root), 'source changed during paired qualification')
    build.verify(root, output, deps, contract, locate, fresh=True)
    for item in programs.values():
        equal(identity(Path(item['path']), executable=True), item, 'provider changed during campaign')
    return ({key: len(rows) for key, rows in GROUPS.items()}, _inventory(),
            [identity(p) for p in sorted(output.iterdir()) if p.is_file()] + list(record['executables'].values()))
