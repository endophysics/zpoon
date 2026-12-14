"""Read the original projected-worker exchanges. No worker, adapter or database is started."""
from copy import deepcopy
import json

from historical_capture import SessionCapture, records
from historical_v5_bytes import _strict_equal
import nu8_capability_qualification as gate
import nu8_native_controls as native
from review_transport import digest, load, relative, require, unique


class _Session:
    def __init__(self, directory, actor):
        self.name = 'nu8-' + actor
        process = load(directory / 'processes' / (self.name + '.json'))
        require(process['label'] == self.name and process['exitCode'] == 0 and process['signal'] is None
                and process['cleanupError'] is None, self.name + ': process did not finish')
        capture = SessionCapture.at(directory, self.name)
        self.stream = capture.messages(1, len(capture.frames) + 1)

    def read(self, direction):
        pair = next(self.stream, None)
        require(pair and pair[0]['direction'] == direction and pair[1]['schemaVersion'] == 2,
                self.name + ': missing or reordered ' + direction)
        return pair[1]

    def call(self, command, **fields):
        _strict_equal(self.read('request'), dict(schemaVersion=2, command=command, **fields),
                      self.name + ' ' + command)
        return self.read('response')

    def close(self):
        require(self.call('close') == {'schemaVersion': 2, 'outcome': 'closed'} and next(self.stream, None) is None,
                self.name + ': incomplete session')


def _snapshot(worker, directory, receipt, row, profile):
    start = worker.call('snapshot')
    state, completion = directory / 'state.json', directory / 'completion.json'
    value = load(state)
    require(start['outcome'] == 'snapshot_begin' and start['state'] == value and value['era'] == 'nu7'
            and value['height'] == row['height'] and value['tip'] == row['blockHash']
            and value['profileSha256'] == profile and digest(state) == receipt['stateSha256']
            and digest(completion) == receipt['completionSha256']
            and all(value[k] == v for k, v in receipt['identity'].items()), 'projected snapshot identity differs')
    size = state.stat().st_size + completion.stat().st_size
    pages = [start]
    counts = {}
    frame = worker.read('response')
    for component in receipt['componentSha256']:
        name = component['component']
        require(name.isalnum() and name not in counts, 'invalid projected snapshot component')
        path = directory / (name + '.jsonl')
        require(digest(path) == component['sha256'], 'projected component digest differs')
        size += path.stat().st_size
        entries, ordinal = [], 0
        while frame['outcome'] == 'snapshot_page' and frame['component'] == name:
            require(frame['ordinal'] == ordinal, 'projected snapshot page order differs')
            entries.extend(frame['entries'])
            ordinal += 1
            pages.append(frame)
            frame = worker.read('response')
        counts[name] = len(entries)
        # Some components contain bare hashes, not protocol objects.
        with path.open('rb') as stream:
            _strict_equal(entries, [json.loads(line, object_pairs_hook=unique) for line in stream],
                          'projected snapshot ' + name)
    require(frame['outcome'] == 'snapshot_end' and frame == load(completion) and frame['counts'] == counts
            and size == receipt['bytes'] and list(counts.values()) == receipt['counts'],
            'projected snapshot completion differs')
    return [*pages, frame]


def _worker(directory, corpus, rows, received, profile, report):
    identities = report['identities']
    worker = _Session(directory, 'lean')
    providers = {}
    for actor, role in (('primitives', 'historical'), ('modern-primitives', 'canopy'), ('phgr', 'phgr')):
        session = _Session(directory, actor)
        hello = session.call('hello')
        require(hello['outcome'] == 'ok' and hello['sourcePin'] == identities['sourceArchives'][role]['revision']
                and hello['profileSha256'] == identities['profileSha256'] and hello['profileId'] == profile['profileId'],
                'projected provider hello differs')
        providers[role] = session
    jobs = 0
    for row in rows:
        h = row['height']
        provider = providers['canopy' if h >= profile['consensus']['activations']['nu5'] else 'historical']
        raw = native.block(corpus, row).hex()
        projected = provider.call('project', rawBlock=raw)
        block = projected['block']
        require(projected['outcome'] == 'ok' and block['hash'] == row['blockHash']
                and block['rawSha256'] == row['rawSha256'], f'H{h}: projection differs')
        if h == 0:
            genesis = report['genesisReceipt']
            requests = [genesis['job']]
        else:
            prepared = worker.call('prepare', block=block, receivedAt=received)
            require(prepared['outcome'] == 'prepared', f'H{h}: preparation failed')
            requests = prepared['jobs']
        response = provider.call('execute', jobs=requests)
        receipts = response['receipts']
        require(response['outcome'] == 'ok' and requests and [r['job'] for r in receipts] == requests
                and all(r['ok'] is True and r['code'] == 'ok' for r in receipts), f'H{h}: provider receipts differ')
        if h == 0:
            # Rust omits None on the wire. The distinct file identities above
            # still bind explicit null and the omitted activation separately.
            consensus = deepcopy(profile['consensus'])
            if consensus['activations'].get('nu8') is None:
                consensus['activations'].pop('nu8', None)
            initialized = worker.call('initialize', block=block, receipt=genesis, consensus=consensus,
                                      profileId=profile['profileId'], profileSha256=identities['profileSha256'],
                                      zebraCompatible=True)
            require(receipts == [genesis] and initialized == report['initialized'] and initialized['height'] == h
                    and initialized['blockHash'] == row['blockHash'], 'projected genesis differs')
        else:
            jobs += len(receipts)
            accepted = worker.call('finalize', receipts=receipts)
            require(accepted['outcome'] == 'accepted' and accepted['height'] == h
                    and accepted['blockHash'] == row['blockHash'], f'H{h}: projected acceptance differs')
    require(jobs == report['primitiveJobs'] and accepted == report['supported']
            and receipts == report['supportedReceipts'], 'projected endpoint differs')
    before = _snapshot(worker, directory / 'snapshots/supported', report['snapshot'], row, identities['profileSha256'])
    for refusal in report['refusals']:
        require(provider.call('project', rawBlock=raw) == projected
                and worker.call('prepare', block=block, receivedAt=received) == refusal['response']
                and worker.call('finalize', receipts=[]) == refusal['pending'] == {
                    'schemaVersion': 2, 'outcome': 'operational', 'reason': 'prepare required'},
                'projected refusal or pending work differs')
        path = directory / 'snapshots' / f"refused-{refusal['attempt']}"
        _strict_equal(_snapshot(worker, path, refusal['snapshot'], row, identities['profileSha256']), before,
                      'projected state changed on refusal')
    worker.close()
    for session in providers.values():
        session.close()


def verify(directory, corpus, base_profile, historical, receipt, source, tools, origin, bound):
    """The earlier native subprocess retained a summary only; do not infer its missing replies."""
    gate.require_inventory(receipt['cases'], receipt['families'])
    context = load(directory / 'nu8-identities.json')
    require(context['sourceSha256'] == source and context['toolchains'] == tools, 'foreign cutoff source')
    for item in [*context['inputs'], *context['executables'].values(), *context['profileVariants'].values(),
                 context['boundedIndex']]:
        bound(item)
    binaries = context['executables']
    for key, info in historical['binaries'].items():
        actual = binaries['native' if key == 'canopy' else key]
        require({k: actual[k] for k in info} == info, 'cutoff executable differs: ' + key)
    labels = ['raw-cutoff', 'native-cutoff', *('projected-' + k for k in gate.VARIANTS)]
    require([c['label'] for c in context['commands']] == labels, 'cutoff launch order differs')
    base = origin.parents[2]
    inputs = base / 'inputs'
    source_root = base / 'source'
    paths = {key: item['path'] for key, item in binaries.items()}
    commands = [
        ([paths['rawProbe']], 30),
        (['/usr/bin/python3', '-B', str(source_root / 'tools/nu8_native_controls.py'),
          '--binary', paths['native'], '--profile', str(origin / 'profile-scheduled.json'),
          '--corpus', str(inputs / 'corpora/nu7'), '--output', str(origin / 'native')], 600),
    ]
    for variant in gate.VARIANTS:
        profile = origin / f'profile-{variant}.json'
        bound(context['profileVariants'][variant], profile)
        commands.append(([paths['runner'], 'history-nu8', '--root', str(source_root),
                          '--profile', str(profile), '--corpus', str(origin / ('corpus-' + variant)),
                          '--adapter', paths['era'], '--legacy-adapter', paths['legacy'],
                          '--canopy-adapter', paths['native'], '--worker', paths['worker'],
                          '--params', str(inputs / 'parameters'), '--source-archives', str(inputs / 'sources'),
                          '--deadline-secs', '550', '--output', str(origin / ('projected-' + variant))], 560))
    for command, (argv, timeout) in zip(context['commands'], commands, strict=True):
        require(command['command'] == argv and command['timeoutSeconds'] == timeout
                and command['exitCode'] == 0 and command['timedOut'] is False, 'cutoff launch failed or changed')
        for stream in ('stdout', 'stderr'):
            bound(command[stream], origin / (command['label'] + '.' + stream + '.log'))
    cases = []
    def record(names, path):
        cases.extend((name, origin / path.relative_to(directory)) for name in names)
    raw = directory / 'raw-cutoff.stdout.log'
    record(gate.raw_cases(raw), raw)
    manifest = load(corpus / 'manifest.json')
    index = corpus / 'prefix.index.jsonl'
    require(digest(index) == native.INDEX_SHA256 and digest(corpus / 'manifest.json') == native.MANIFEST_SHA256
            and digest(base_profile) == native.MANIFEST_SHA_PROFILE, 'cutoff original corpus differs')
    prefix = directory / 'original-prefix'
    selected = b''.join(index.read_bytes().splitlines(keepends=True)[:482])
    require((prefix / 'prefix.index.jsonl').read_bytes() == selected, 'cutoff original index differs')
    rows = records(selected)
    for row in rows:
        require(digest(prefix / relative(row['path'])) == row['rawSha256'], 'cutoff original differs')
    bound(context['boundedIndex'], origin / 'original-prefix/prefix.index.jsonl')
    summary = directory / 'native/native-controls.json'
    record(gate.native_observations(summary, directory / 'profile-scheduled.json',
                                    directory / 'native/configured-nu8-null.json', binaries['native']['sha256'], rows), summary)
    for variant, cutoff in gate.VARIANTS.items():
        profile = directory / f'profile-{variant}.json'
        expected = deepcopy(load(base_profile))
        expected['profileId'] += '-nu8-' + variant
        if variant != 'omitted':
            expected['consensus']['activations']['nu8'] = cutoff
        _strict_equal(load(profile), expected, 'projected ' + variant + ' profile')
        projected = directory / ('projected-' + variant)
        path = projected / 'nu8-projected-worker.json'
        record(gate.projected_cases(path, variant, profile, rows[-1]), path)
        report = load(path)
        identities = dict(historical, profileId=expected['profileId'], profileSha256=digest(profile))
        require(report['identities'] == load(projected / 'identities-after.json') == identities,
                'projected identity differs')
        captured = projected / 'inputs/corpus'
        rebound = directory / f'corpus-{variant}'
        expected_manifest = dict(schemaVersion=2, profileId=expected['profileId'], profileSha256=digest(profile),
                                 sourcePin=native.SOURCE_PIN, firstHeight=0, lastHeight=rows[-1]['height'],
                                 receivedAt=manifest['receivedAt'], indexSha256=native.digest(selected),
                                 controlsSha256=native.digest(b''), selectedSnapshots=[rows[-1]['height']],
                                 generation={'scope': 'byte-identical bounded prefix; only the distinct profile ID and future cutoff differ',
                                             'originalIndexSha256': native.INDEX_SHA256}, coverage={})
        for copy in (rebound, captured):
            require((copy / 'prefix.index.jsonl').read_bytes() == selected
                    and not (copy / 'controls.index.jsonl').stat().st_size
                    and load(copy / 'manifest.json') == expected_manifest, 'projected captured prefix differs')
        # The runner retained the three index/manifest files, not a third copy of the blocks.
        require(all(digest(rebound / relative(r['path'])) == r['rawSha256'] for r in rows),
                'projected rebound block differs')
        _worker(projected, prefix, rows, manifest['receivedAt'], expected, report)
    require([c['id'] for c in receipt['cases']] == [name for name, _ in cases], 'cutoff case order differs')
    for row, (_, path) in zip(receipt['cases'], cases, strict=True):
        bound(row['evidence'], path)
    return {'projectedProfiles': list(gate.VARIANTS), 'native': 'original summary only; no intermediate reply credit'}
