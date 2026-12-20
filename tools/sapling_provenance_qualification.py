"""Checked Sapling history from authenticated original requests, not snapshots."""
from collections import Counter
from dataclasses import asdict
from pathlib import Path
import sys

import concrete_blake_build as build
from concrete_blake_qualification import MONITOR, PROFILE, _monitor
from concrete_blake_reference import check_frame
from concrete_blake_sessions import _snapshot, _wire, lines
from historical_v5_bytes import _expect_refusal, _strict_equal as equal
from integrity import read_contract
from observations import identity, source_closure
from qualification import require, run_process, run_unittest_controls
from review_transport import load
from sapling_reference import BundleExpectation, match_receipts, read_block
import sapling_provenance_controls as controls
import sapling_provenance_reference as reference
import sapling_tree_genuine as genuine

GATE = 'sapling-state-provenance'
NATIVE = ('sha_backend', 'note_tree_backend')
HEIGHTS = [1, 3, 4, 8, 106, 108, 301, 412, 420, 425, 426, 429]
DOWNSTREAM = 'examples/downstream/SaplingProvenance.lean'
AUDIT = 'Tests/SaplingProvenanceDependencies.lean'
READER_TEST = 'sapling_provenance_evidence_controls.py'
SOURCES = ('requirements/current-contract.json', PROFILE, MONITOR, DOWNSTREAM, 'lean/' + AUDIT,
           'lean/Zcash/Runtime/Historical/MixedBlockProbe.lean', 'lean/Zcash/Runtime/Historical/SaplingTreePureReplay.lean',
           'tools/sapling_provenance_qualification.py', 'tools/sapling_provenance_reference.py',
           'tools/sapling_provenance_controls.py', 'tools/sapling_tree_genuine.py', 'tools/sapling_reference.py',
           'tools/sapling_recovery_transport.py', 'tools/sapling_recovery_reference.py',
           'tools/sapling_tree_reference.py', 'tools/concrete_blake_build.py', 'tools/script_vm_capsule.py',
           'tools/lean_header.py', 'tools/lean_artifacts.py',
           'tools/concrete_blake_sessions.py', 'tools/cross_pool_mixed_evidence.py',
           'tools/shielded_history_evidence.py', 'tests/' + READER_TEST,
           'atlas/source/source.lock.json', 'atlas/source/zcash-zips-source/protocol/protocol.tex',
           'crates/offline-native/Cargo.lock', 'Cargo.lock', 'toolchains.lock.toml', 'requirements/vendor-zebra.json')
SOURCE = 'Zcash.Chain.Historical.SaplingHistory.'
CHECKED = 'Zcash.Validation.Historical.UtxoProvenance.'
SOURCE_PROOFS = ('sourceStreams', 'historicalSpendReadback', 'historicalOutputReadback', 'spendSite_to_dto',
                 'outputSite_to_dto', 'modernEmptySpends', 'inventory', 'unrelated_nullifier', 'unrelated_anchor',
                 'inactive_prefix')
CONSUMERS = ('saplingPosition_lt', 'FixedSaplingStep.exact', 'FixedSaplingStep.concrete',
             'FixedSaplingStep.installation', 'FixedSaplingHistory.dormant', 'FixedSaplingStep.emptyAppend',
             'FixedSaplingHistory.refused', 'FixedSaplingHistory.acceptedCut', 'FixedSaplingHistory.recordedTree',
             'FixedSaplingHistory.anchorTree', 'FixedSaplingHistory.outputAt', 'FixedSaplingStep.verifiedSpend',
             'FixedSaplingStep.verifiedOutput')
PROOFS = [SOURCE + x for x in SOURCE_PROOFS] + [CHECKED + x for x in CONSUMERS]
GUARDS = 'exact-headline supplied-parent native-append pedersen-drift'
AUTH = {412: (5, 0, 0, 1), 425: (6, 1, 0, 2), 429: (6, 1, 1, 2)}
GROUPS = {
    'sapling-provenance-proof': (*SOURCE_PROOFS, *CONSUMERS, *GUARDS.split(), 'downstream'),
    'sapling-provenance-history': reference.CASES,
    'sapling-provenance-actor': ('all-staged', 'exact-maps', 'pure-exact', 'v5-plan', 'v6-output-plan',
                                 'v6-spend-plan', 'wrong-frontier', 'healthy-replacement', 'healthy-successor'),
    'sapling-provenance-mutations': controls.CASES,
    'sapling-provenance-evidence': ('every-omission', 'every-same-count-substitution', 'missing-genesis-base',
                                    'substituted-plan-anchor', 'missing-pure', 'missing-staged', 'missing-continuation',
                                    'snapshot-root', 'snapshot-leaves', 'snapshot-balance',
                                    'snapshot-anchors', 'snapshot-nullifiers'),
}


def arguments(parser):
    parser.set_defaults(run_component=run)
    for key in (*NATIVE, 'script_capsule'):
        parser.add_argument('--' + key.replace('_', '-'), type=Path, required=True)


def _inventory():
    return [dict(family=family, id=name, executions=1) for family, ids in GROUPS.items() for name in ids]


def _proof(text):
    require('sorryAx' not in text and 'error:' not in text, 'unproved or failed audit')
    rows = [line for line in text.splitlines() if line.startswith('SAPLING_PROOF ')]
    equal([r.split()[1] for r in rows], PROOFS, 'proof closure inventory')
    for row, name in zip(rows, PROOFS, strict=True):
        require('SAPLING_TYPE ' + name + ':' in text and ' axioms #[' in row and ' needs [' in row,
                'missing type or assumptions: ' + name)
    for ctor in ('FixedSaplingHistory.genesis', 'FixedSaplingHistory.step', 'FixedSaplingStep.pure', 'FixedSaplingStep.staged'):
        require('SAPLING_CONSTRUCTOR ' + CHECKED + ctor + ':' in text, 'missing constructor ' + ctor)
    require('SAPLING_GUARDS ' + GUARDS in text, 'missing fixed-interpreter tests')
    require('Zcash.Validation.Historical.SaplingTreeValidation.initialTree_represents' in
            rows[PROOFS.index(CHECKED + 'FixedSaplingHistory.acceptedCut')], 'missing genesis base')
    return rows


def _actor_step(row, height, failed):
    equal(row['blakeMode'], 'local', 'concrete actor')
    equal(row['auditHeights'], HEIGHTS, 'pure selection')
    equal(row.get('provider'), 'lean-staged', 'staged execution')
    equal(row.get('status'), 'refused' if failed else 'ok', 'staged outcome')
    if height not in HEIGHTS:
        require('pureFinish' not in row and 'fullInstalled' not in row and 'fullBefore' not in row,
                'unexpected replay')
        return None
    verdict = dict(status='staged-refused') if failed else dict(status='ok', completionEqual=True,
                                                                stateEqual=True, headerEqual=True)
    equal(row.get('pureFinish'), verdict, 'pure exact execution')
    prior, installed = _snapshot(row, 'before'), _snapshot(row, 'installed')
    if failed:
        equal(row['fullInstalled'], row['fullBefore'], 'complete failed publication')
    return dict(height=height, attempt=row['request']['id'], pure=verdict, before=prior, installed=installed)


def _continuation(replays):
    poison, healthy, following = [r for r in replays if r['height'] in (425, 426)]
    require((poison['attempt'], healthy['attempt'], following['attempt']) ==
            (genuine.POISON, 'sapling-tree-h425', 'sapling-tree-h426') and
            poison['installed'] == healthy['before'] and healthy['installed'] == following['before'],
            'unbound failed candidate continuation')


def _plans(frame, row, height, profile, cut):
    """Rebuild the complete modern authorization batch and index it into this cut."""
    raw = bytes.fromhex(frame['request']['sourceHex'])
    # Kind 6 is also used for V4. The source-checked DTO at the exact
    # ordinal selects the format, never the presence of a receipt field.
    transactions = row['block']['transactions']
    receipts = [r for r in frame['finalize']['receipts'] if r['job']['kind'] == 6
                and transactions[r['job']['txIndex']]['version'] in (5, 6)]
    contexts = {r['job']['txIndex']: r['job']['previousOutputs'] for r in receipts}
    expected = read_block(raw, height=height, profile_bytes=profile, previous_outputs=contexts)
    match_receipts(expected, receipts)
    result = []
    for plan in expected:
        ordinal, actual = plan.job['txIndex'], plan.observation
        def selected(events):
            return [e for e in events if e['height'] == height and e['transaction'] == ordinal]
        spends, outputs = selected(cut['spends']), selected(cut['outputs'])
        equal([s['nullifier'] for s in spends], [bytes.fromhex(s['nullifier'])[::-1].hex() for s in actual['spends']],
              'same original Spend nullifiers')
        equal([s['anchor'] for s in spends], [bytes.fromhex(actual['anchor'])[::-1].hex() for _ in spends],
              'same shared anchor')
        equal([o['cmu'] for o in outputs], [o['cmu'] for o in actual['outputs']], 'same installed Output nodes')
        equal([o['cmuSpan'] for o in outputs], [o['cmu'] for o in plan.source_spans['outputs']], 'same cmu spans')
        equal([s['nullifierSpan'] for s in spends], [s['nullifier'] for s in plan.source_spans['spends']], 'same nf spans')
        require(all(s['anchorSpan'] == plan.source_spans['anchor'] for s in spends) and
                (bool(spends) == (actual['anchor'] is not None)), 'physical shared anchor')
        result.append(dict(plan=asdict(plan), spends=spends, outputs=outputs, delta=-actual['balance']))
    if height in AUTH:
        equal([[b['plan']['observation']['format'], b['plan']['job']['txIndex'], len(b['spends']), len(b['outputs'])]
               for b in result], [list(AUTH[height])], f'H{height} authorized target')
        equal(row['installed']['saplingValueBalance'] - row['before']['saplingValueBalance'],
              sum(b['delta'] for b in result), 'installed source contribution')
    return result


def _evidence_controls(proof, replays, sample, authorization):
    """Apply the same reader predicates to genuine positive material, one change at a time."""
    result = {}
    def reject(name, reason, action):
        message = _expect_refusal(action, name)
        require(reason in message, name + ' failed outside intended stage: ' + message)
        result[name] = dict(classification='evidence-detection', reason=message)
    cases = _inventory()
    for i, case in enumerate(cases):
        for variant in (cases[:i] + cases[i+1:], cases[:i] + [cases[i-1]] + cases[i+1:]):
            _expect_refusal(lambda: equal(variant, cases, 'case identity'), case['id'])
    for name in ('every-omission', 'every-same-count-substitution'):
        result[name] = dict(classification='evidence-detection', tested=len(cases))
    reject('missing-genesis-base', 'missing genesis base', lambda: _proof(proof.replace('initialTree_represents', 'build_represents')))
    plan, receipt = authorization
    altered = dict(receipt, saplingAuthorization=dict(receipt['saplingAuthorization'], anchor='00' * 32))
    reject('substituted-plan-anchor', 'Sapling authorization.anchor', lambda: match_receipts([plan], [altered]))
    reject('missing-pure', 'pure exact execution', lambda: _actor_step(dict(sample, pureFinish=None), 429, False))
    reject('missing-staged', 'staged execution', lambda: _actor_step(dict(sample, provider=None), 429, False))
    changed = [dict(r, before=r['installed']) if r['height'] == 426 else r for r in replays]
    reject('missing-continuation', 'unbound failed candidate continuation', lambda: _continuation(changed))
    full = sample['fullInstalled']
    first, *pages, end = full['snapshot']
    for case, key, value in (('snapshot-root', 'saplingRoot', sample['before']['saplingTree']['root']),
                             ('snapshot-leaves', 'saplingLeafCount', first['state']['saplingLeafCount'] - 1),
                             ('snapshot-balance', 'saplingValueBalance', first['state']['saplingValueBalance'] + 1)):
        altered = dict(first, state={**first['state'], key: value})
        bad = dict(sample, fullInstalled=dict(full, snapshot=[altered, *pages, end]))
        reject(case, 'fullInstalled.' + key, lambda: _actor_step(bad, 429, False))
    for case, key in (('snapshot-anchors', 'saplingAnchors'), ('snapshot-nullifiers', 'saplingNullifiers')):
        # Omit an entire nonempty component and forge a self-consistent count.
        altered = dict(end, counts={**end['counts'], key: 0})
        frames = [first, *(page for page in pages if page['component'] != key), altered]
        bad = dict(sample, fullInstalled=dict(full, snapshot=frames))
        reject(case, 'fullInstalled.' + key + ': compact cardinality', lambda: _actor_step(bad, 429, False))
    equal(sorted(result), sorted(GROUPS['sapling-provenance-evidence']), 'evidence control inventory')
    return result


def _observe(root, output):
    profile = (root / PROFILE).read_bytes()
    history = output / 'history'
    proof = (output / 'proof.stdout.log').read_text()
    audited = _proof(proof)
    selected = genuine.retained(history)
    for height in (281, *genuine.TARGETS, 429):
        require((history / 'blocks' / f'{height:010}.raw').read_bytes() ==
                bytes.fromhex(selected[height - 1]['request']['sourceHex']), f'wrong H{height} original')
    # Revalidate the external authority, all exact jobs and original inputs,
    # direct/combined headers, history leaf fields and failed frontier compare.
    genuine._check_actor(history, selected, profile, transcript='provenance')
    model = reference.audit(history, profile)
    replays, plans, frames = [], {}, {}
    wire, traffic = lines(history / 'wire.jsonl'), Counter()
    refused = None
    rows = lines(history / 'provenance.stdout.log')
    first = next(rows)
    equal(first['auditHeights'], HEIGHTS, 'genesis replay selection')
    equal(first['blakeMode'], 'local', 'genesis backend')
    equal(first['initialization']['outcome'], 'initialized', 'checked genesis')
    require('fullBefore' not in first and 'fullInstalled' not in first, 'unexpected genesis replay')
    for frame, row in zip(genuine.attempts_for(selected), rows, strict=True):
        height = row['before']['height'] + 1
        failed = frame['request']['id'] == genuine.POISON
        replay = _actor_step(row, height, failed)
        if replay:
            replays.append(replay)
        if failed:
            check_frame(frame, row, height, prefix_only=True)
            require(row['scriptCheck'] is None, 'unexpected Script verdict on tree refusal')
            refused = row
            continue
        if refused is not None:
            # Script trials were captured before the failed frontier comparison,
            # but no checked transcript was published. Bind those wire events to
            # the byte-identical healthy retry, with the original attempt's job.
            equal(row['request']['sourceHex'], refused['request']['sourceHex'], 'retry source')
            equal(row['preparedJobs'], refused['preparedJobs'], 'retry jobs')
            _wire(dict(refused, scriptCheck=row['scriptCheck']), 'local', wire, traffic)
            refused = None
        _wire(row, 'local', wire, traffic)
        if height in HEIGHTS:
            frames[str(height)] = check_frame(frame, row, height)
        if any(t['version'] in (5, 6) for t in row['block']['transactions']):
            bundles = _plans(frame, row, height, profile, model['cuts'][height])
            if bundles:
                plans[str(height)] = bundles
    require(set(map(str, AUTH)) <= plans.keys() and set(map(str, HEIGHTS)) == frames.keys(), 'missing consumer or replay')
    _continuation(replays)
    require(next(wire, None) is None, 'unaccounted external traffic')
    plan = BundleExpectation(**plans['429'][0]['plan'])
    receipt, = [r for r in selected[428]['finalize']['receipts'] if r['job']['kind'] == 6]
    mutations = controls.exercise(history, model)
    evidence = _evidence_controls(proof, replays, row, (plan, receipt))
    # Keep one copy of each original event, not O(blocks²) prefix duplicates.
    final = model['cuts'][-1]
    model.update({k: final[k] for k in ('registrations', 'outputs', 'spends')})
    for cut in model['cuts']:
        for key in ('registrations', 'outputs', 'spends'):
            cut[key] = len(cut[key])
    return dict(proofs=audited, model=model, plans=plans, replays=replays, frames=frames,
                mutations=mutations, evidence=evidence, wire=dict(traffic))


def _launches(deps):
    original = Path(deps['output'])
    programs = deps['programs']
    env = build.environment(programs, original, imports=True)
    for label, script in (('proof', AUDIT), ('downstream', '../' + DOWNSTREAM)):
        yield label, [programs['lean']['path'], script], None, env, 120
    history = original / 'history'
    monitor = str(original / 'monitor')
    yield 'provenance', [programs['mixed_probe']['path'], programs['sha_backend']['path'], monitor,
        '--concrete-blake-history', str(history / 'initialize.jsonl'), '--note-tree', monitor,
        '--blake-audit', ','.join(map(str, HEIGHTS)), '--sapling-inventory'], history / 'attempts.jsonl', dict(
            ZPOON_MONITOR_NATIVE=programs['note_tree_backend']['path'], ZPOON_MONITOR_WIRE=str(history / 'wire.jsonl')), 1800


def _check_launches(root, output, deps, commands):
    original = Path(deps['output'])
    require((output / 'monitor').read_bytes() == _monitor(deps['programs'], root), 'foreign primitive monitor')
    for call, (label, argv, stdin, env, timeout) in zip(commands, _launches(deps), strict=True):
        folder = Path('history') if stdin else Path('.')
        expected = dict(label=label, command=argv, env=env, cwd=str(original / 'build/lean'),
                        exitCode=0, timedOut=False, timeoutSeconds=timeout)
        for field in ('stdout', 'stderr', 'stdin') if stdin else ('stdout', 'stderr'):
            path = folder / (stdin.name if field == 'stdin' else f'{label}.{field}.log')
            expected[field] = identity(output / path) | {'path': str(original / path)}
        equal(call, expected, 'bound ' + label + ' execution')


def check_evidence(output, cases, families, *, resolve=None):
    output = Path(output)
    equal(cases, _inventory(), 'case identity')
    equal(families, {key: len(rows) for key, rows in GROUPS.items()}, 'family identity')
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
    build.verify(root, output, deps, contract, locate, fresh=False)
    report = load(output / 'observations.json')
    _check_launches(root, output, deps, report['commands'])
    equal(report['observations'], _observe(root, output), 'recomputed provenance')


def run(root, output, args):
    from zpoon import toolchain_identities
    programs = {key: identity(getattr(args, key), executable=True) for key in NATIVE}
    programs['python'] = identity(Path(sys.executable), executable=True)
    contract = read_contract(root / 'requirements/current-contract.json')
    deps = dict(root=str(root), output=str(output), sourceSha256=source_closure(root), contractDigest=contract['digest'],
                programs=programs, sources=[identity(root / name) for name in SOURCES], toolchains=toolchain_identities(native=True))
    history = output / 'history'
    selected = genuine.select(root, history, args, deps['sourceSha256'], deps['contractDigest'], deps['toolchains'])
    (history / 'blocks' / '0000000429.raw').write_bytes(bytes.fromhex(selected[428]['request']['sourceHex']))
    genuine._lines(history / 'attempts.jsonl', genuine.attempts_for(selected))
    build.issue(root, output, deps, contract)
    build._save(output / 'dependencies.json', deps)
    def locate(item):
        path = Path(item['path'])
        equal(identity(path, executable=True), item, 'changed tool')
        return path
    record, _ = build.verify(root, output, deps, contract, locate, fresh=True)
    monitor = output / 'monitor'
    monitor.write_bytes(_monitor(programs, root))
    monitor.chmod(0o700)
    commands = []
    cwd = output / 'build/lean'
    for label, argv, stdin, env, timeout in _launches(deps):
        run_process(cwd, history if stdin else output, label, argv, commands, stdin=stdin,
                    env=env, timeout=timeout, read_transcript=False)
        commands[-1].update(env=env, cwd=str(cwd))
    _check_launches(root, output, deps, commands)
    build._save(output / 'observations.json', dict(commands=commands, observations=_observe(root, output)))
    # These pre-sealing reader regressions are not extra block executions.
    _, regressions, _ = run_unittest_controls(root, output, gate=GATE, tests=(READER_TEST,),
        family='sapling-provenance-reader', script_args={READER_TEST: (str(output),)})
    build._save(output / 'reader-controls.json', dict(commands=regressions))
    require(deps['sourceSha256'] == source_closure(root), 'source changed during provenance qualification')
    build.verify(root, output, deps, contract, locate, fresh=True)
    for item in programs.values():
        locate(item)
    return ({key: len(rows) for key, rows in GROUPS.items()}, _inventory(),
            [identity(p) for p in sorted(output.iterdir()) if p.is_file()] + list(record['executables'].values()))
