"""Reconcile NU8 worker pairs without executing or rebinding excluded actors."""
import argparse
from collections import Counter
from copy import deepcopy
from hashlib import sha256
from itertools import chain
from pathlib import Path
from statistics import median
from math import isfinite

from bonsai_programs import LOCK, NATIVE, PROFILE, ROOT
from nu8_acceptance_projection import LIVE_PROFILE, check_initial, _table
from nu8_equihash_accounting import HEADER_FLAGS, request as header_request
from nu8_resource_campaign import claim_session, steps, selection_request, worker_options
from nu8_resource_counts import HEADER_RECEIPTS, attempt, check_blocks, exact, intervals, need, same
from nu8_resource_instrument import LEGACY_SHIELDED_SITES, SELECT, SHIELDED, SITES
from nu8_resource_schedule import STAGES
from nu8_resource_frames import LIMITS, encoded_width
from bonsai_session import MAX_FRAME, MAX_STDERR
from nu8_reports import canonical_sha, iter_wire, report_file
from nu8_selection_scenarios import originals, wire
from observations import sha256 as digest, source_digest
from v7_digest_json import load, loads


def samples(path):
    with path.open('rb') as f:
        for line in f:
            need(line.endswith(b'\n') and b'\r' not in line, 'incomplete LF frame')
            yield loads(line), len(line)


def encoded_size(path, size):
    same(size, path.stat().st_size, 'encoded output bytes')


def source_budget(raw):
    # A complete request is the only authority; no count or fit summary.
    same(set(raw), {'sourceHex', 'receivedAt'}, 'candidate fields')
    source = bytes.fromhex(raw['sourceHex'])
    need(source.hex() == raw['sourceHex'] and len(source) <= 2000000, 'canonical raw extent')
    return len(source) // 10


def semantic(row, nonce, selection):
    """Normalize only checked nonce fields, never opaque strings, jobs or proofs.

    This is called after using the original frame for all ownership checks.
    """
    if selection:
        for target in (row, row['ticket']):
            if target:
                same(target['owner'][0], nonce, 'selection owner')
    else:
        same(row['session'], nonce, 'command owner')
    for a in row['attempts']:
        if 'localEquihash' in a:
            same(a['localEquihash']['session'], nonce, 'local Equihash owner')
        if 'scope' in a:
            same(a['scope']['session'], nonce, 'scope owner')
            r = a['resolution']
            for x in chain((r,), (q['signing'] for q in r['rows'] if q['signing'])):
                same(x['id'], f"{nonce}:{a['generation']}", 'typed job')

    def transform(path, value):
        if path in (('diagnostics', 'retainedBytes'), ('diagnostics', 'spoolBytes')):
            return 0
        if selection and (path in (('owner', 0), ('ticket', 'owner', 0))
                          or len(path) == 3 and path[0] == 'issued' and path[-1] == 1):
            same(value, nonce, 'selection owner')
            return 0
        if not selection and path == ('session',):
            return 0
        if len(path) >= 4 and path[0] == 'attempts':
            site = path[2:]
            if site in (('scope', 'session'), ('localEquihash', 'session')):
                return 0
            if (site == ('resolution', 'id') or
                    len(site) == 5 and site[:2] == ('resolution', 'rows') and site[-2:] == ('signing', 'id')):
                return '0:' + value.split(':', 1)[1]
        return value

    return canonical_sha(row, transform=transform)


class Log:
    def __init__(self, path, names):
        self.rows = samples(path)
        self.names = names
        self.times = []
        self.rss = 0
        self.index = 0

    def take(self, stage):
        r, _ = next(self.rows, (None, 0))
        need(r is not None, 'missing ' + stage)
        same(r['stage'], stage, 'stage order')
        c = Counter(r['counts'])
        need(set(c) <= self.names and all(type(v) is int and v > 0 for v in c.values()), 'invalid counter')
        check_blocks(c)
        need(all(type(v) is int and v >= 0 for k, v in r.items() if k not in ('counts', 'stage')), 'stage resource')
        need(r['selfPeakRss'] >= self.rss, 'process peak regression')
        self.rss = r['selfPeakRss']
        self.times.append((stage, r['wallNs']))
        self.index += 1
        return c


def check_request(stream, step, prev, tickets, cases, selection, label):
    if selection:
        line = selection_request(step, prev['owner'], (prev['ticket'] or {}).get('owner'), tickets)
        same(stream.read(len(line)), line, label + ' original command')
        return len(line), loads(line)
    request = step.request(cases, prev)
    size = 0
    for part in iter_wire(request):
        same(stream.read(len(part)), part, label + ' original command')
        size += len(part)
    return size, request


def published(row, prev, label, selection):
    if selection:
        if label == 'extension-over-capacity':
            exact(row['detail'], dict(capacity=0, required=1, withinCapacity=False), label)
        if label in ('extension-over-capacity', 'modern-prefix-fails'):
            exact([row[k] for k in ('tip', 'height', 'state', 'issued')],
                  [prev[k] for k in ('tip', 'height', 'state', 'issued')], 'private rebuild not published')
        if label in ('modern-prefix-fails', 'healthy-rebuild'):
            same(len(row['attempts']), 2 if label == 'modern-prefix-fails' else 3, 'reached private prefix')
    elif row['status'] != 'ok':
        for k in ('observed', 'phase', 'height', 'issued'):
            exact(row[k], prev[k], 'failed switch changed ' + k)
    if label in ('failed-replacement', 'costly-prefix'):
        same(row['progress'], 2 if label == 'costly-prefix' else 1, 'checked private prefix')
    if label == 'h600-sigops-excess':
        same(row['reason'], 'sigops', 'over-limit classification')


def reject(change, match):
    try:
        change()
    except ValueError as err:
        if match not in str(err):
            raise
    else:
        raise ValueError('challenge survived: ' + match)


def challenge_header(args, passed, *, compact=False):
    """Exercise mode-specific receipts and their independent cost channels."""
    key, source, a, session, delta, parent, *_, mode = args
    fields = HEADER_RECEIPTS[mode]

    def mutate(label, error, change):
        if label not in passed:
            changed = deepcopy(a)
            counts = delta['prepared'].copy()
            change(changed, counts)
            reject(lambda: attempt(key, source, changed, session, dict(delta, prepared=counts), *args[5:]), error)
            passed.add(label)

    def wrong_verdict(changed, counts):
        if 'localEquihash' in fields:
            changed['localEquihash']['result']['valid'] = False
        if 'equihashComparison' in fields:
            changed['equihashComparison']['result']['valid'] = False
        if 'equihash' in fields:
            changed['equihash']['valid'] = False
            counts['headerOutputBytes'] = len(wire(changed['equihash']))

    reason = a.get('reason')
    if reason in ('local-future', 'header context'):
        def inject(changed, counts):
            p = parent['consensus']['pow']
            req = header_request(bytes.fromhex(source['sourceHex']), a['generation'], p['equihashN'], p['equihashK'])
            reply = dict(request=req, valid=True)
            if 'localEquihash' in fields:
                changed['localEquihash'] = dict(request=req, result=reply, session=session)
                counts['localEquihashChecks'] = 1
            if 'equihash' in fields:
                changed['equihash'] = reply
                counts.update(headerProcesses=1, headerInputBytes=len(wire(req)), headerOutputBytes=len(wire(reply)))
            if 'equihashComparison' in fields:
                changed['equihashComparison'] = dict(implementation='native-equihash', result=reply)
        mutate('spurious-header-' + reason.removeprefix('header '), 'unexpected header exchange', inject)
    elif reason == 'equihash':
        def omit_extract(_, counts):
            # Lose only the original request's extraction, not the local parse.
            pow_params = parent['consensus']['pow']
            raw = bytes.fromhex(source['sourceHex'])
            req = header_request(raw, a['generation'], pow_params['equihashN'], pow_params['equihashK'])
            counts['sliceBytes'] -= len(req['raw']) // 2
        mutate('missing-rejected-header-extract', 'prepared sliceBytes outside source interval', omit_extract)
    elif key in ('h601-old-bad', 'h601-bad-legacy-auth'):
        def omit(changed, counts):
            for field in fields:
                del changed[field]
            for field in ('Processes', 'InputBytes', 'OutputBytes', 'ErrorBytes'):
                counts.pop('header' + field, None)
        mutate('missing-header-before-script-error', 'missing header exchange', omit)
    elif key == 'h603-duplicate-nullifiers' or (compact and key == 'h600'):
        label = 'false-header-before-accepted' if compact else 'false-header-before-duplicate'
        mutate(label, 'header verdict' if mode == 'native' else 'local Equihash result', wrong_verdict)

    if compact and key == 'h600':
        if mode != 'native':
            mutate('missing-physical-compression', 'reached Equihash BLAKE compressions',
                   lambda _, c: c.subtract(bBlocks=1))
            mutate('foreign-local-header-owner', 'local Equihash session',
                   lambda r, _: r['localEquihash'].update(session=session ^ 1))
        if mode == 'local':
            mutate('hidden-native-header-frame', 'header processes',
                   lambda _, c: c.update(headerProcesses=1))
        if mode == 'comparison':
            mutate('missing-comparison-receipt', 'missing header exchange',
                   lambda r, _: r.pop('equihashComparison'))


def challenge(args, passed):
    key, source, a, _, delta, *_ = args
    if key not in ('h601-bad-legacy-auth', 'h602', 'h603-v7', 'h600-sigops-limit', 'h601-forward-reference',
                   'h601-old-good', 'pq20', 'pq20-late-invalid') or key in passed:
        return
    def mutate(name, modify, expected):
        # The unmodified invocation has already succeeded. Mutate after reading
        # the evidence, not in the file manifest or an upstream framing digest.
        trial = list(args)
        trial[2], trial[4] = deepcopy(a), deepcopy(delta)
        modify(trial[2], trial[4])
        reject(lambda: attempt(*trial), expected)
        passed.add(name)
    if key == 'h601-bad-legacy-auth':
        mutate('failed-trial', lambda x, _: x['transparent']['legacy'][0]['events'].pop(), 'legacy trace')
        mutate('lost-visit', lambda _, d: d['planned'].subtract(legacyCandidates=1), 'candidate visits')
    if key == 'h601-forward-reference':
        mutate('early-inventory', lambda _, d: d['admitted'].pop('rowVisits'), 'rowVisits')
        mutate('early-materialization', lambda _, d: d['admitted'].pop('slices'), 'slices')
    if key == 'h601-old-good':
        mutate('old-omission', lambda x, _: x['old'].pop(), 'old script trace')
        mutate('old-false-trial', lambda x, _: x['old'][1]['events'].pop(1), 'old script trace')
        mutate('old-occurrence', lambda x, _: x['old'][1].update(transaction=4), 'old script trace')
        mutate('old-input', lambda x, _: x['old'][1].update(input=1), 'old script trace')
        mutate('old-ordinal', lambda x, _: x['old'][1]['events'][1].update(ordinal=1000), 'old script trace')
    if key in ('pq20', 'pq20-late-invalid'):
        mutate(key + '-trial', lambda x, _: x['transparent']['pq'][0]['events'].pop(), 'PQ trace')
    if key == 'pq20-late-invalid':
        # No authorization after this verdict. Remove just one of the two
        # diagnostic traversals, retaining every receipt and the same result.
        steps = delta['planned']['pqSteps']
        need(steps > 0 and steps % 4 == 0 and 'collected' not in delta, 'diagnosed failure prefix')
        mutate('missing-diagnosis-pass', lambda _, d: d['planned'].subtract(pqSteps=steps // 4), 'pqSteps')
    if key == 'h602':
        def drop(_, d):
            for counts in d.values():
                counts.pop('slices', None)
                counts.pop('sliceBytes', None)
        mutate('coupled-loss', drop, 'slices')
        # Alter only VM advances at the successful authorization site. The
        # expected count is independently reconstructed from instructions.
        need(delta['collected']['pqSteps'] > 0, 'nonempty replay')
        mutate('doubled-pass', lambda _, d: d['collected'].update(pqSteps=d['collected']['pqSteps']), 'pqSteps')
        mutate('missing-pass', lambda _, d: d['collected'].subtract(pqSteps=d['collected']['pqSteps']), 'pqSteps')
        p = a['transparent']['pq'][0]
        reject(lambda: intervals(bytes.fromhex(source['sourceHex']), [p, p]), 'overlapping PQ intervals')
        passed.add('overlap')
        def stale(x, _):
            row = x['resolution']['rows'][1]
            row['signing']['signatures'][0]['digest'] = x['resolution']['rows'][0]['signing']['signatures'][0]['digest']
        mutate('stale-cache', stale, 'cache dependencies')
        mutate('wrong-input', lambda x, _: x['transparent']['pq'][0].update(index=1), 'PQ trace')
    if key == 'h603-v7':
        mutate('wrong-pool', lambda x, _: x['shielded'][0]['request'].update(pool='ironwood'), 'sapling request')
        mutate('lost-output', lambda _, d: d['planned'].subtract(shieldedOutputBytes=1), 'shielded OutputBytes')
    if key == 'h600-sigops-limit':
        mutate('double-count', lambda _, d: d['admitted'].update(transactionReads=1), 'transactionReads')
        mutate('missing-stage', lambda x, _: x['stages'].pop(2), 'stage order')
        reject(lambda: source_budget(dict(source, countBudget=1)), 'candidate fields')
        passed.add('untrusted-budget')
    passed.add(key)


def check_wall(info):
    """Startup, exchanges and shutdown are disjoint subsets of total wall.
    Convert the lower endpoint exactly as the legacy producer converted its
    total: monotone rounding allows ties in one float bin, no timing slack.
    """
    intervals = sum(frame['wallNs'] for frame in info['frames'])
    seconds = info['wallSeconds']
    need(type(seconds) in (int, float) and isfinite(seconds) and seconds >= 0, 'wallSeconds')
    if 'wallNs' in info:
        total = info['wallNs']
        need(type(total) is int and total >= intervals, 'wallNs below recorded intervals')
        need(total / 1e9 == seconds, 'inconsistent wallSeconds and wallNs')
    else:
        need(seconds >= intervals / 1e9, 'wallSeconds below recorded intervals')


def read_actor(folder, run, sample, probed, sites, inputs, cases, controls, sessions):
    with (folder / 'requests.jsonl').open('rb') as requests, (folder / 'diagnostics.log').open('rb') as diagnostics:
        return read_actor_tapes(folder, run, sample, probed, sites, inputs, cases, controls, sessions,
                                requests, diagnostics)


def read_actor_tapes(folder, run, sample, probed, sites, inputs, cases, controls, sessions, requests, diagnostics):
    info = load(folder / 'sample.json')
    if 'origin' in run:
        same(info['origin'], run['origin'], 'campaign origin')
    header_mode = run.get('headerMode', 'native')
    if 'headerMode' in run or 'headerMode' in info:
        same(info.get('headerMode'), header_mode, 'campaign header mode')
    selection = info['origin'] == 'selection'
    executable = 'nu8_selection' if selection else 'nu8_acceptance'
    files = {'requests.jsonl', 'responses.jsonl', 'diagnostics.log'}
    if probed:
        files.add('counters.jsonl')
    same({p.name for p in folder.iterdir()}, files | {'sample.json'}, 'sample inventory')
    exact(info['files'], {f: digest(folder / f) for f in files}, 'sample digests')
    same(info['tracing'], 'operations' if probed else 'standard', 'observer selection')
    same(info['sample'], sample, 'sample number')
    same(info['executable']['sha256'], sites['modules'][executable]['worker' if probed else 'base'], 'linked actor')
    same(Path(info['executable']['path']).name, executable, 'executable role')
    funded = info['origin'] == 'funded'
    history = inputs / ('LivePrefix' if funded else 'Prefix-complete')
    sources = [LIVE_PROFILE if funded else ROOT / PROFILE, history / 'initialize.jsonl', history / 'advance.jsonl']
    for recorded, f in zip(info['inputs'], sources, strict=True):
        same(recorded['sha256'], digest(f), 'profile/origin digest')
        same(recorded['bytes'], f.stat().st_size, 'original size')
    providers = run['providers']
    argv = [info['executable']['path'], *worker_options(info['origin'], info['backend'], header_mode)]
    argv.extend(x['path'] for x in info['inputs'])
    argv.extend(providers[k]['path'] for k in ('sha', 'blake', 'native', 'pq'))
    argv.extend([providers['pq']['sha256'], digest(LOCK), providers['shielded']['path']])
    same(info['argv'], argv + (['599'] if selection else []), 'excluded executable association')
    expected = steps(inputs, info['origin'])
    inventory = {v['sourceHex']: k for k, v in originals(ROOT, inputs, 'legacy').items()} if selection else None
    if selection:
        by_hash = {sha256(bytes.fromhex(k)).hexdigest(): (v, k) for k, v in inventory.items()}
    log = Log(folder / 'counters.jsonl', sites['counters'].keys()) if probed else None
    diagnostic_path = folder / 'diagnostics.log'
    need(diagnostic_path.stat().st_size <= MAX_STDERR, 'session diagnostic limit')
    transport = info.get('transport')
    if transport is not None:
        same(transport['stdoutBytes'], (folder / 'responses.jsonl').stat().st_size, 'captured physical stdout')
        same(transport['stderrRetainedBytes'], diagnostic_path.stat().st_size, 'captured diagnostic bytes')
        same(transport['stderrBytes'], transport['stderrRetainedBytes'] + transport['stderrDroppedBytes'],
             'diagnostic retention accounting')
        need(transport['stderrDroppedBytes'] == 0, 'incomplete diagnostics for the resource evidence')
    same(len(info['frames']), len(expected)+2, 'timed commands')
    state_key = 'state' if selection else 'observed'
    tickets, parents, rows, prev = {}, {}, [], None
    for index, (report, step) in enumerate(zip(report_file(folder / 'responses.jsonl'), [None, *expected], strict=True)):
        response, volume = report.body, report.wire_bytes
        attempts = response['attempts']
        if step is None:
            label, size = 'startup', 0
            same(response['status'], 'checked' if selection else 'initialized', label)
            nonce = response['owner'][0] if selection else response['session']
            claim_session(sessions, nonce)
            initial = response[state_key]
            check_initial(inputs, initial, 'live-h599' if funded else 'h599')
            historical = initial['historical']
            snapshot = historical['snapshot'][0]['state']
            parents[snapshot['tip']] = dict(entries=initial['entries'], snapshot=snapshot, profile=snapshot['profileSha256'],
                consensus=historical['profile']['consensus'],
                nullifiers={p: {k for k, _ in historical['maps'][p + 'Nullifiers']} for p in ('sapling', 'orchard', 'ironwood')})
            subsidy = historical['profile']['consensus']['subsidy']
            state = dict(maps={k: len(v) for k, v in historical['maps'].items()},
                         founders=len(subsidy['founders']), recipients=[len(x['recipients']) for x in subsidy['fundingStreams']],
                         disbursements=len(subsidy['lockboxDisbursements']), headerWindow=len(historical['headerWork']),
                         workBits=int(snapshot['chainWork']).bit_length(), peaks=snapshot['history']['leafCount'].bit_count())
        else:
            label = step.label if selection else step.name
            size, request = check_request(requests, step, prev, tickets, cases, selection, label)
            same(response['status'], step.status, label + ' verdict')
            if selection:
                same(response['progress'], step.progress, label + ' progress')
                if step.request['op'] == 'plan' and response['ticket']:
                    tickets[label] = response['ticket']['owner'].copy()
            else:
                same(len(attempts), len(step.blocks), 'replacement occurrence count')
                same(response['progress'], sum(a['status'] == 'ok' for a in attempts), 'actual successful prefix')
            published(response, prev, label, selection)
        frame = info['frames'][index]
        same(frame['case'], label, 'timed label')
        same(frame['status'], response['status'], 'timed status')
        need(type(frame['wallNs']) is int and frame['wallNs'] > 0, 'elapsed time')
        metric = dict(frame, requestBytes=size, responseBytes=volume)
        if report.outcome is None:
            if step:
                same(encoded_width(request) + 1, size, 'command rendering')
                need(size - 1 <= LIMITS['command_body'], 'legacy command capacity')
            same(encoded_width(response) + 1, volume, 'publication rendering')
            need(volume <= MAX_FRAME, 'legacy publication capacity')
        else:
            metric.update(highWater=report.high_water, committed=report.outcome['committed'])
        if probed:
            begin = log.index
            command = log.take('command' if step else 'replay')
            work = []
            for ordinal, a in enumerate(attempts):
                if selection:
                    fp = a.get('earlySource') or a['scope']['fingerprint']
                    key, original = by_hash[fp]
                    source = dict(sourceHex=original, receivedAt=a['receivedAt'])
                    if step.request['op'] == 'check':
                        exact(source, step.request['block'], 'selection candidate bytes/time')
                else:
                    key = step.blocks[ordinal]
                    source = cases[key]
                    same(a['generation'], prev['generation'] + ordinal, 'issued generation')
                source_budget(source)
                delta = {stage: log.take(stage) for stage in ['attempt', *a['stages']]}
                args = (key, source, a, nonce, delta, parents[a['parent']], info['backend'],
                        providers['pq']['sha256'], diagnostics, run['baseline'], header_mode)
                result, child = attempt(*args)
                if controls is not None:
                    challenge_header(args, controls, compact=info['origin'] == 'header-sample')
                    if not selection:
                        challenge(args, controls)
                    if label == 'costly-prefix' and ordinal == 1:
                        same(response['status'], 'rejected', 'failed replacement control')
                        same(response['progress'], 2, 'successful private edges')
                        before = len(parents[attempts[0]['parent']]['entries'])
                        need(before != len(parents[a['parent']]['entries']), 'distinct private parent sizes')
                        altered = deepcopy(delta)
                        altered['admitted']['parentVisits'] = before
                        reject(lambda: attempt(*args[:4], altered, *args[5:]), 'parentVisits')
                        controls.add('stale-private-parent')
                if child:
                    parents[child['snapshot']['tip']] = child
                work.append(result)
            render = log.take('serialize')
            same(dict(log.take('idle')), {}, 'unassigned work')
            if step:
                need(set(command) <= {'stateObservations', 'switches', 'rewinds'}, 'unassigned command counters')
                inspect = selection and step.request['op'] == 'inspect' and step.status == 'checked'
                same(command['stateObservations'], int(inspect), 'inspected state')
                same(render['stateObservations'], int(response[state_key] is not None), 'materialized state')
            else:
                same(render['stateObservations'], 1, 'initial materialized state')
            need(set(render) <= {'stateObservations'}, 'unassigned rendering work')
            metric.update(firstStage=begin, stopStage=log.index, attempts=work, command=dict(command),
                          workNs=sum(ns for _, ns in log.times[begin:-2]), serializeNs=log.times[-2][1])
            if response[state_key]:
                active = response[state_key]
                tip = active['historical']['snapshot'][0]['state']['tip']
                exact(_table(active['entries']), _table(parents[tip]['entries']), 'published coin inventory')
        # Keep the original ownership for constructing subsequent requests.
        if prev is not None:
            rows[-1]['semantics'] = semantic(prev, nonce, selection)
        rows.append(metric)
        prev = response
    rows[-1]['semantics'] = semantic(prev, nonce, selection)
    need(not requests.read(1), 'extra requests')
    if log:
        need(next(log.rows, None) is None and next(diagnostics, None) is None, 'extra stages or diagnostics')
    encoded_size(folder / 'responses.jsonl', sum(x['responseBytes'] for x in rows))
    encoded_size(folder / 'requests.jsonl', sum(x['requestBytes'] for x in rows))
    shutdown = info['frames'][-1]
    same([shutdown['case'], shutdown['status']], ['shutdown', 'exit0'], 'clean shutdown')
    need(type(shutdown['wallNs']) is int and shutdown['wallNs'] >= 0, 'shutdown wall time')
    check_wall(info)
    cpu = info['reapedChildCpuSeconds']
    need(type(cpu) in (int, float) and isfinite(cpu) and cpu >= 0, 'reapedChildCpuSeconds')
    return dict(sample=sample, session=nonce, tracing=info['tracing'], backend=info['backend'], origin=info['origin'],
                wallSeconds=info['wallSeconds'], reapedChildCpuSeconds=info['reapedChildCpuSeconds'],
                selfPeakRss=log.rss if log else None, shutdownNs=shutdown['wallNs'], initial=state,
                diagnosticBytes=diagnostic_path.stat().st_size, frames=rows,
                **({'transport': transport} if transport is not None else {}))


def spread(values):
    return [min(values), median(values), max(values)]


def verify(run_dir, inputs, sites_path, controls=False, *, header_mode=None):
    run, sites = load(run_dir / 'run.json'), load(sites_path)
    same(run['schema'], 'nu8-cost/1', 'producer schema')
    recorded_mode = run.get('headerMode', 'native')
    need(recorded_mode in HEADER_FLAGS, 'campaign header mode')
    if header_mode is not None:
        same(recorded_mode, header_mode, 'requested header mode')
    same(run['sitesSha256'], digest(sites_path), 'instrumentation manifest')
    same(run['cases'], digest(inputs / 'cases.json'), 'case identity')
    same(set(run['providers']), set(NATIVE), 'provider inventory')
    for role, name in NATIVE.items():
        same(Path(run['providers'][role]['path']).name, name, 'provider role')
    same(set(sites['counters']), set.union(*STAGES.values()) | {'stateObservations', 'switches', 'rewinds'},
         'classified probe counters')
    for module, roles in SITES.items():
        if module == SELECT and 'nu8_selection' not in sites['modules']:
            continue
        observed = sites['modules'][module]['sites']
        if module == SHIELDED and observed == LEGACY_SHIELDED_SITES:
            continue
        exact(observed, roles, 'counter coverage')
    sources = load(run_dir / 'producer.json')
    same(source_digest(sources), run['sourceSha256'], 'recorded producer closure')
    if not run['baseline']:
        same(run['signing'], dict(sources)['lean/Zcash/Experimental/NU8/Coins/SigningExec.lean'], 'signing version')
    cases = load(inputs / 'cases.json')
    for key, block in cases.items():
        source_budget(block)
        if key.startswith('new-'):
            expected = load(inputs / 'Generated' / (key[4:] + '.json'))['sourceHex']
        else:
            original = 'h600' if key == 'h600-local-future' else key
            expected = (inputs / 'MixedFixtures' / (original + '.raw')).read_bytes().hex()
        same(block['sourceHex'], expected, key + ' immutable original')
    measured, signature, passed = [], None, set() if controls else None
    need(type(run['samples']) is int and run['samples'] > 0, 'pair count')
    expected_dirs = {f'{i}-{kind}' for i in range(run['samples']) for kind in ('plain', 'probed')}
    same({p.name for p in run_dir.iterdir() if p.is_dir()}, expected_dirs, 'sample directory roster')
    sessions = set()
    for i in range(run['samples']):
        for active in (True, False):
            directory = run_dir / (str(i) + ('-probed' if active else '-plain'))
            actor = read_actor(directory, run, i, active, sites, inputs, cases, passed if i == 0 else None, sessions)
            current = (actor['origin'], actor['backend'], [frame['semantics'] for frame in actor['frames']])
            if signature is None:
                signature = current
            same(current, signature, 'observer noninterference: full semantic frames')
            measured.append(actor)
    if controls:
        if signature[0] == 'header-sample':
            expected = {'missing-rejected-header-extract', 'false-header-before-accepted'}
            if recorded_mode != 'native':
                expected |= {'missing-physical-compression', 'foreign-local-header-owner'}
                expected.add('hidden-native-header-frame' if recorded_mode == 'local' else 'missing-comparison-receipt')
            same(passed, expected, 'compact header challenges')
        elif signature[0] == 'selection':
            same(passed, {'spurious-header-local-future', 'spurious-header-context',
                          'missing-header-before-script-error'}, 'selection challenges')
        elif signature[0] == 'limits':
            same(len(passed), 20, 'limits challenges')
        else:
            same(len(passed), 23, 'regression challenges')
    report = dict(runSha256=digest(run_dir / 'run.json'), challenges=sorted(passed or []), actors=measured,
                  wallSpread={m: spread([x['wallSeconds'] for x in measured if x['tracing'] == m])
                              for m in ('operations', 'standard')})
    if 'headerMode' in run:
        report['headerMode'] = recorded_mode
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    parser.add_argument('inputs', type=Path)
    parser.add_argument('sites', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--controls', action='store_true', help='run on limits, expired, selection or header-sample campaigns')
    parser.add_argument('--header-mode', choices=HEADER_FLAGS, help='require this Equihash mode in the recorded campaign')
    args = parser.parse_args()
    report = verify(args.run, args.inputs, args.sites, args.controls, header_mode=args.header_mode)
    encoded = wire(report)
    if args.output.exists():
        same(args.output.read_bytes(), encoded, 'derived cost report')
    else:
        args.output.write_bytes(encoded)
    print(report['wallSpread'], report['challenges'])
