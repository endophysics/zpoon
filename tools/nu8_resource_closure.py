"""Issue or independently read the NU8 follow-up scopes, without starting excluded actors."""
import argparse
from pathlib import Path

from bonsai_session import MAX_STDERR
import nu8_resource_growth as growth
import nu8_resource_readback as reader
import nu8_resource_review as review
from nu8_resource_campaign import steps
from nu8_resource_frames import LIMITS, check_actual_sequence, encoded_width, pq_exchanges
from nu8_reports import report_file
from nu8_transport_integration import continued, unpublished
from nu8_selection_scenarios import wire
from observations import sha256, source_digest
import review_transport as transport
from v7_digest_json import load

ROOT = review.ROOT
GROUPS = {'limits': ('heavy-native', 'heavy-local'), 'history': ('selected', 'regression'), 'checks': ()}
BASE = '44600349944b029da18f1f0031d7b53e36e9cafa305b10751fc083c319b23964'
# The diagnostic stop belongs to the reviewed workers, not to this build.
# Pin that run's original producer closure, contract and probe independently.
INTERRUPTED = '9bac5f0a007f3df95b51ac12d1a079347b937b57bfbda76393bb25eaafda05d9'
PROOF_ONLY = {
    'lean/Zcash/Runtime/NU8ResourceTransport.lean', 'lean/Zcash/Runtime/NU8PQDiagnosis.lean',
    'lean/Tests/NU8PolicyDependencies.lean', 'lean/Tests/V7LegacyDependencies.lean',
    'lean/Tests/V7PQDependencies.lean',
}


def files(root, scope):
    paths = ['pins/actors.json', 'probe/sites.json', 'inputs/cases.json']
    paths += ['inputs/Prefix-complete/' + s for s in ('h599.json', 'initialize.jsonl', 'advance.jsonl')]
    if scope != 'checks':
        for k in load(root / 'inputs/cases.json'):
            if k.startswith('new-'):
                paths.append('inputs/Generated/' + k[4:] + '.json')
            elif k != 'h600-local-future':
                paths.append('inputs/MixedFixtures/' + k + '.raw')
    for key in GROUPS[scope]:
        paths.extend([key, 'checked-' + key + '.json'])
    if scope == 'limits':
        paths.extend(['HeavyInputs/cases2/provenance.json', 'OldInputs2/construction.json', 'OldInputs2/mined.json',
                      'limit-native', 'limit-native.log', 'pins/over-cap-producer.py', 'pins/prior-sites.json',
                      'WidthWitness.lean', 'schema-input.jsonl', 'widths.jsonl'])
    elif scope == 'history':
        paths.append('growth')
    else:
        paths.extend(['ScriptFailure/run', 'audit1', 'nu8-resource-review-controls/reviewer_controls.py',
                      'nu8-resource-second-review-controls/reviewer_controls.py', 'old-review.json', 'new-review.json',
                      'nu8-resource-third-review-controls/reviewer_controls.py', 'third-review.json',
                      'extra_controls.py', 'extra-controls.json', 'linked.log', 'contract-update.log', 'transport',
                      'qualification.log', 'reader-tests.log', 'pins/integrity.json'])
    result = {}
    for p in paths:
        path = root / p
        if path.is_dir():
            for k in transport.archive_files(path):
                result[p + '/' + k] = path / k
        else:
            result[p] = path
    return result


def readers():
    names = ('nu8_resource_closure', 'nu8_resource_growth', 'nu8_acceptance_scripts', 'nu8_transport_integration')
    return {**review.readers(), **{n + '.py': sha256(ROOT / 'tools' / (n + '.py')) for n in names}}


def issue(root, archive, scope):
    members = files(root.resolve(), scope)
    manifest = dict(scope=scope, contract=load(ROOT / 'requirements/current-contract.json')['digest'],
                    baseline=BASE, readers=readers(), limits=LIMITS, files={k: sha256(p) for k, p in members.items()})
    anchor = transport.pack(archive, members, review.MANIFEST, wire(manifest))
    transport.require(archive.stat().st_size <= 200_000_000, 'archive too large')
    print(anchor)


def provenance(root, key, pins):
    run = load(root / key / 'run.json')
    rows = load(root / key / 'producer.json')
    reader.same(source_digest(rows), run['sourceSha256'], 'campaign-era source inventory')
    sources = dict(rows)
    prior = key == 'limit-native'
    if prior:
        reader.same(sha256(root / key / 'run.json'), INTERRUPTED, 'reviewed diagnostic run')
    else:
        reader.same(sources['requirements/current-contract.json'], pins['executionContractFile'], 'run-era contract file')
        reader.same(run['contractDigest'], pins['executionContract'], 'run-era contract')
    reader.same(run['compiler'], pins['compiler'], 'Lean toolchain')
    sites = root / ('pins/prior-sites.json' if prior else 'probe/sites.json')
    reader.same(run['sitesSha256'], sha256(sites), 'bound probe')
    reader.same(run['cases'], sha256(root / 'inputs/cases.json'), 'candidate inventory')
    reader.same(sources['vendor/zebra'], pins['vendor'], 'pinned Zebra')
    # For the prior run, source_digest(rows) is anchored by INTERRUPTED.
    # Do not compare old producers with new workers or call them a rerun.
    for name, digest in (() if prior else rows):
        if name.startswith('lean/Zcash/Experimental/NU8/Resources') or name in PROOF_ONLY:
            continue
        if name.startswith(('lean/', 'crates/', 'profiles/', 'fixtures/nu8-')) or name in (
                'Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml', 'toolchains.lock.toml', 'tools/nu8_header_provider.py',
                'tools/nu8_selection_scenarios.py', 'tools/nu8_transport_exchange.py', 'tools/nu8_selection_tree.py',
                'tools/nu8_resource_instrument.py', 'tools/bonsai_session.py'):
            reader.same(sha256(ROOT / name), digest, 'changed worker dependency ' + name)
    producer = root / 'pins/over-cap-producer.py' if prior else ROOT / 'tools/nu8_resource_campaign.py'
    reader.same(sources['tools/nu8_resource_campaign.py'], sha256(producer), 'actual campaign producer')
    reader.same({k: p['sha256'] for k, p in run['providers'].items()},
                {k: p['sha256'] for k, p in pins['providers'].items()}, 'current providers')
    return run


def over_cap(root, cases, pins):
    """The incomplete seventh command has no reply; never report it as a timed success."""
    run = provenance(root, 'limit-native', pins)
    path = root / 'limit-native/0-probed'
    reader.need(not (path / 'sample.json').exists(), 'unexpected completed observation')
    reader.need('stderr output limit exceeded' in (root / 'limit-native.log').read_text(), 'wrong refusal')
    requests = (path / 'requests.jsonl').read_bytes().splitlines(keepends=True)
    replies = list(reader.samples(path / 'responses.jsonl'))
    reader.same((len(requests), len(replies)), (7, 7), 'six replies after startup plus an interrupted command')
    for step, sent, (prev, _) in zip(steps(root / 'inputs', 'limits')[:6], requests[:6], replies[:6], strict=True):
        reader.same(sent, wire(step.request(cases, prev)), 'trace-limit original prefix')
    last = replies[-1][0]
    reader.same(last['status'], 'ok', 'preceding valid PQ20')
    reader.same(requests[-1], wire(steps(root / 'inputs', 'limits')[5].request(cases, last)), 'repeated PQ20')
    # Reconstruct the repeated job at its new generation and check each actual
    # diagnostic right through the first frame that crosses the harness cap.
    raw = (root / 'inputs/MixedFixtures/pq20.raw').read_bytes()
    diagnostics = (path / 'diagnostics.log').read_bytes().splitlines(keepends=True)
    expected = []
    for i, index in enumerate((5, 6, 6)):
        a, = replies[index][0]['attempts']
        if i == 2:
            a['generation'] = last['generation']
            a['resolution']['id'] = f"{last['session']}:{last['generation']}"
        block = bytes.fromhex(cases['pq20-late-invalid']['sourceHex']) if i == 0 else raw
        _, trace = pq_exchanges(block, a, a['resolution']['rows'], binary=run['providers']['pq']['sha256'],
                                lock=sha256(reader.LOCK))
        reader.same(len(trace), 20, 'twenty native sites')
        expected.extend(trace)
    reader.need(40 < len(diagnostics) < 60, 'not a reached third PQ20 prefix')
    check_actual_sequence(expected[:len(diagnostics)], diagnostics)
    total = sum(map(len, diagnostics))
    reader.need(total - len(diagnostics[-1]) <= MAX_STDERR < total, 'diagnostic cap crossing')
    reader.same((len(diagnostics), total, MAX_STDERR), (50, 16_848_665, 16_777_216), 'reviewed stop')
    print('Interrupted diagnostics:', len(diagnostics), 'frames,', total, 'bytes;', MAX_STDERR, 'allowed')


def compact_slack(item, remaining=128):
    """The Lean selector adds one spare comma per nonempty container."""
    reader.need(remaining > 0, 'depth outside compact subset')
    if isinstance(item, dict):
        for key in item:
            compact_slack(key, remaining)
    if isinstance(item, (list, dict)):
        children = item.values() if isinstance(item, dict) else item
        return int(bool(item)) + sum(compact_slack(x, remaining-1) for x in children)
    if isinstance(item, str):
        reader.need(item.isascii() and item.isprintable() and '"' not in item and '\\' not in item,
                    'string outside compact subset')
    return 0


def widths(root):
    """Reconstruct the inputs and expected output of the retained Lean check
    from semantically accepted attempts. No validator or compiler invocation.
    """
    actual = iter(reader.samples(root / 'schema-input.jsonl'))
    results = iter(reader.samples(root / 'widths.jsonl'))
    families = set()
    for i, report in enumerate(report_file(root / 'heavy-native/0-plain/responses.jsonl')):
        row = report.body
        if row['status'] != 'ok':
            continue
        for a in row['attempts']:
            for name, values in [('legacy', a['transparent']['legacy']), ('pq', a['transparent']['pq']),
                                 ('old', [j['events'] for j in a['old']]),
                                 ('mixed', [j['request'] for j in a['shielded']])]:
                if not values:
                    continue
                families.add(name)
                batch = dict(index=i, family=name, values=values)
                reader.same(wire(next(actual)[0]), wire(batch), 'Lean selector input')
                size = sum(encoded_width(j) + int(name == 'mixed') for j in values)
                bound = size + sum(map(compact_slack, values))
                cap = LIMITS['mixed_request' if name == 'mixed' else name + '_retained']
                reader.need(bound <= cap, name + ' selected budget')
                reader.same(next(results)[0], [i, name, len(values), size, bound, cap], 'Lean selector result')
    reader.same(families, {'legacy', 'old', 'pq', 'mixed'}, 'successful schema witnesses')
    reader.need(next(actual, None) is None and next(results, None) is None, 'extra schema observations')


def faults(root, cases, pins):
    path = root / 'ScriptFailure/run'
    identity = load(path / 'identity.json')
    reader.same(identity['workerSha256'], pins['worker'], 'fault worker')
    for name, label in [('header', 'header'), ('native', 'nativeWrapper'), ('pq', 'pqWrapper')]:
        reader.same(sha256(path / name), identity[label + 'Sha256'], 'reached wrapper ' + name)
    def chain(name, roster):
        previous = load(path / (name + '-initial.json'))
        reader.check_initial(root / 'inputs', previous['observed'])
        for label, block, detach in [('h600', 'h600', 0), *roster]:
            stem = path / (name + '-' + label)
            request = dict(session=previous['session'], generation=previous['generation'], op='switch',
                           detach=previous['issued'][:detach], blocks=[cases[block]])
            reader.same(load(stem.with_suffix('.request.json')), request, name + ' original command')
            result = load(stem.with_suffix('.json'))
            if label in ('h600', 'h601', 'good'):
                reader.same(result['status'], 'ok', name + ' prior success')
            yield result
            previous = result
    good, bad = 'h601-old-good', 'h601-old-bad'
    _, control = chain('baseline', [('good', good, 0)])
    before, refused, healed, invalid, retry = chain('old-limit', [('limit', good, 0), ('continuation', good, 0),
        ('bad-signature', bad, 1), ('after-bad', good, 1)])
    unpublished('old capacity', before, refused)
    reader.same((refused['status'], refused['reason']), ('operational', 'script resource: old-script transcript limit'),
                'reached old capacity')
    continued('refused', refused, healed, control)
    unpublished('semantic failure', healed, invalid)
    reader.same((invalid['status'], invalid['reason']), ('rejected', 'legacy script 4:0'), 'V5 signature error')
    continued('retry', invalid, retry, control)
    calls = [r for batch, _ in reader.samples(path / 'old-calls.jsonl') for r in batch]
    reader.need(any(r['context']['source'].get('session') == refused['session'] and
                    r['context']['job'] == before['generation'] and r['context']['transaction'] == 3 and
                    r['event']['kind'] == 'verify' for r in calls), 'old signature not reached')
    for name, step, status, reason in [('script-capability', 'capability', 'operational', 'script capability:'),
                                        ('script-provider', 'malformed', 'provider', 'script provider:')]:
        before, failed, healthy = chain(name, [(step, good, 0), ('continuation', good, 0)])
        unpublished(name, before, failed)
        reader.need(failed['status'] == status and failed['reason'].startswith(reason), name + ' public outcome')
        continued(name, failed, healthy, control)
    reference = None
    for step in ('capability', 'timeout'):
        name = 'pq-' + step
        _, prev, failed, healthy = chain(name, [('h601', 'h601', 0), (step, 'h602', 0), ('continuation', 'h602', 0)])
        unpublished(name, prev, failed)
        reader.same((failed['status'], failed['reason']), ('operational', 'script ' + step + ': PQ provider'), name)
        attempt, = healthy['attempts']
        # H602 extends H601: keep *both* existing tickets under the new one.
        reader.same((healthy['status'], healthy['session'], healthy['generation'], healthy['issued'],
                     attempt['generation']), ('ok', failed['session'], failed['generation'] + 1,
                     [failed['generation'], *failed['issued']], failed['generation']), name + ' continuation')
        if reference is not None:
            reader.same(healthy['observed'], reference, 'same H602 after either PQ refusal')
        reference = healthy['observed']


def read(root, scope):
    manifest = load(root / review.MANIFEST)
    reader.same(manifest['scope'], scope, 'scope')
    reader.same(manifest['baseline'], BASE, 'review identity')
    reader.same(manifest['contract'], load(ROOT / 'requirements/current-contract.json')['digest'], 'reader contract')
    reader.same(manifest['readers'], readers(), 'reader identities')
    reader.same(manifest['limits'], LIMITS, 'representation subset')
    review.check_members(root, manifest)
    reader.same(set(files(root, scope)), set(manifest['files']), 'required evidence roster')
    pins, cases = load(root / 'pins/actors.json'), load(root / 'inputs/cases.json')
    reader.same(pins['baselineArchive'], BASE, 'actor baseline')
    sites = root / 'probe/sites.json'
    for name, worker in pins['workers'].items():
        reader.same(load(sites)['modules'][name], worker, 'paired binary identity')
    for name, digest in pins['cases'].items():
        raw = bytes.fromhex(cases[name]['sourceHex'])
        reader.same(reader.sha256(raw).hexdigest(), digest, 'mined input ' + name)
        reader.same(cases[name]['receivedAt'], int.from_bytes(raw[100:104], 'little'), 'receipt time')
    if scope == 'checks':
        for module, data in load(root / 'audit1/inventory.json').items():
            reader.same(sha256(ROOT / 'lean' / (module.replace('.', '/') + '.lean')), data['source'], module)
        for name, count, script in [('old', 9, 'nu8-resource-review-controls'),
                                    ('new', 22, 'nu8-resource-second-review-controls')]:
            reader.same(sha256(root / script / 'reviewer_controls.py'), pins['controls'][name], 'review suite')
            controls = load(root / (name + '-review.json'))['controls']
            reader.same([c['outcome'] for c in controls], ['rejected'] * count, name + ' review challenges')
        reader.same(sha256(root / 'nu8-resource-third-review-controls/reviewer_controls.py'),
                    '4f265d0a17c1f7eb8b9dee1723f8ee20ceecda453f56149ef85e2b2395277a0f', 'header review suite')
        third = load(root / 'third-review.json')
        reader.same({k: (v['outcome'], v['actors']) for k, v in third['baselines'].items()},
                    {'paired': ('PASS', 4), 'regression': ('PASS', 2)}, 'header review baselines')
        reader.same([(c['control'], c['outcome'], c['error']) for c in third['controls']], [
            ('header/omit-receipt-and-counters', 'rejected', 'missing header exchange'),
            ('header/false-result-with-correct-byte-volume', 'rejected', 'header verdict'),
            ('header/true-result-but-equihash-rejection', 'rejected', 'header verdict'),
            ('header/foreign-job-positive-rejection-control', 'rejected', 'header source'),
        ], 'semantic header controls')
        extra = load(root / 'extra-controls.json')
        reader.same(extra['selection'], {'distinctEqualTimes': 4, 'duplicate': 'rejected'}, 'selection controls')
        reader.same(set(extra['drops']), {r + f for r in ('header', 'pq', 'shielded', 'recovery')
                                         for f in ('Processes', 'InputBytes', 'OutputBytes')}, 'real pipe drop controls')
        reader.same(load(root / 'pins/integrity.json')['selected'], manifest['contract'], 'audited export')
        faults(root, cases, pins)
        return
    signatures = []
    for key in GROUPS[scope]:
        run = provenance(root, key, pins)
        reader.same(run['samples'], 1 if key == 'regression' else 2, 'selected repetitions')
        report = reader.verify(root / key, root / 'inputs', sites, controls=True)
        reader.same(wire(report), (root / ('checked-' + key + '.json')).read_bytes(), 'independent report ' + key)
        actor = report['actors'][0]
        reader.same(actor['backend'], 'local' if key == 'heavy-local' else 'native', 'selected backend')
        reader.same(actor['origin'], {'selected': 'selection', 'regression': 'expired'}.get(key, 'limits'), 'origin')
        signatures.append([r['semantics'] for r in actor['frames']])
        print(key, report['wallSpread'])
    if scope == 'limits':
        reader.same(*signatures, 'native/local semantic frames')
        mined = load(root / 'OldInputs2/mined.json')
        construction = load(root / 'OldInputs2/construction.json')
        reader.same(construction['generator']['sha256'], sha256(ROOT / 'tools/nu8_resource_old_cases.py'), 'old miner')
        heavy = load(root / 'HeavyInputs/cases2/provenance.json')['cases']
        completed = {name: v['sha256'] for name, v in heavy.items()}
        completed.update({name: v['block']['sha256'] for name, v in mined.items()})
        reader.same(completed, pins['cases'], 'all six mined inputs')
        over_cap(root, cases, pins)
        widths(root)
    else:
        data = load(root / 'growth/manifest.json')
        reader.same(data['backend'], 'local', 'ancestry mode')
        reader.same(data['repetitions'], 2, 'ancestry repetitions')
        reader.same(data['providers'], run['providers'], 'ancestry actors')
        worker = pins['workers']['nu8_selection']
        for name, role in [('plain', 'base'), ('probed', 'worker')]:
            reader.same(data['workers'][name]['sha256'], worker[role], 'ancestry executable')
        growth.readback(root / 'growth', root / 'inputs')
        for sample in data['samples']:
            height = sample['height']
            cmd = sample['command']
            reader.same(cmd[:4], [data['workers'][sample['mode']]['path'], '--local-bonsai', '--legacy-h600',
                                  data['profile']['path']], 'historical launch')
            reader.same(cmd[4], data['inputs']['initialize.jsonl']['path'], 'genesis path')
            reader.same(Path(cmd[5]).name, f'h{height}.jsonl', 'selected historical prefix')
            reader.same(cmd[6:], [*(data['providers'][k]['path'] for k in ('sha', 'blake', 'native', 'pq')),
                                  data['providers']['pq']['sha256'], data['lock']['sha256'],
                                  data['providers']['shielded']['path'], str(height)], 'ancestry provider order')
            if sample['mode'] == 'probed':
                log = reader.Log(root / 'growth' / sample['directory'] / 'counters.jsonl', load(sites)['counters'].keys())
                log.take('replay')
                reader.same(dict(log.take('serialize')), {'stateObservations': 1}, 'ancestral publication')
                reader.need(not log.take('idle') and next(log.rows, None) is None, 'ancestry stage ownership')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('issue', 'read'))
    parser.add_argument('scope', choices=GROUPS)
    parser.add_argument('folder', type=Path)
    parser.add_argument('archive', type=Path)
    parser.add_argument('--manifest')
    args = parser.parse_args()
    if args.action == 'issue':
        issue(args.folder, args.archive, args.scope)
    else:
        if not args.manifest:
            parser.error('read requires an independently selected --manifest digest')
        transport.unpack(args.archive, args.folder, review.MANIFEST, args.manifest)
        read(args.folder, args.scope)
        print('Reconsumed', args.scope, '(not a new validator run)')
