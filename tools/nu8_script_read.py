#!/usr/bin/env python3
"""Relocatable NU8 §6 reader: actual capture, independent expectations, prior witnesses."""
import argparse
from pathlib import Path
import re
import shutil
import tempfile

from nu8_acceptance_bundles import legacy_plan
from nu8_acceptance_scripts import check_scripts
from nu8_acceptance_stages import modern_scope, original_tx
from nu8_local_recovery_cases import (OLD_SEALS, OVERLAY, decode, digest, emit, frame, identity, launch_options,
                                     load, need, rows, same, source, tip, wire)
from nu8_local_recovery_read import ACCEPT, LATE, local_row, outcome_state, sdk_positive
from nu8_parallel_schedule import FAMILIES, FIELDS, MARKS
from nu8_reports import canonical_sha, captured, iter_wire, logical_file
from nu8_resource_counts import signing_sites
from nu8_script_mixed import BAD, GOOD, HEIGHT, MINER_SOURCE, MODES, old_digest, templates, valid
from nu8_script_run import (AUTHORITY, BOUND, HISTORY_LANES, LOCK, MIXED_PINS, ORIGINALS, PROXY, REFUSAL,
                            REUSED_STATES, SHIELDED_PROXY, TRANSPORT, VECTOR_ACTOR, WORKERS, history_anchor,
                            raw_inputs, schedule)
import nu8_script_vectors as vectors
import nu8_acceptance_projection as projection
import v7_authorization_reference as authorization
import v7_legacy_reference as reference

MODES_BY_LANE = {'native': None, 'hashes': 'hashes', 'ecdsa': 'ecdsa', 'combined': 'combined',
                 'hashes-ecdsa': 'combined', 'ecdsa-hashes': 'combined'}
HEX = re.compile(r'[a-f0-9]{64}')


def files(root):
    seen = {}
    for path in root.rglob('*'):
        name = path.relative_to(root).as_posix()
        need(not path.is_symlink() and (path.is_dir() or path.is_file()), 'irregular packet member ' + name)
        if path.is_file() and name != 'seal.json':
            with path.open('rb') as stream:
                head = stream.read(4)
                need(head not in (b'\xca\xfe\xba\xbe', b'\xca\xfe\xba\xbf', b'\xcf\xfa\xed\xfe', b'\xfe\xed\xfa\xcf', b'\x7fELF'),
                     'portable packet does not contain executable build artifacts: ' + name)
            seen[name] = identity(path)
    return seen


def check_seal(root, pin):
    need(HEX.fullmatch(pin), 'expected external seal digest')
    same(identity(root / 'seal.json')['sha256'], pin, 'external seal')
    same(load(root / 'seal.json'), files(root), 'exact sealed member inventory')


def legacy_jobs(occurrences, frames, resolved):
    observed = []
    for j, (occ, parsed, row) in enumerate(zip(occurrences, frames, resolved, strict=True)):
        ver, _, cb, _, _, tr = parsed
        if ver != 7 or cb or tr is None:
            continue
        for i, (inp, coin) in enumerate(zip(tr['inputs'], (c for c in row['spent'] if c['kind'] == 'legacy'), strict=True)):
            message, = [e['digest'] for e in row['signing']['signatures'] if e['kind'] == 'legacy' and e['index'] == i]
            ctx = {'unlock': inp['auth']['scriptSig'][2], 'lock': coin['script'], 'inputIndex': i,
                   'lockTime': 0 if tr['lockTime'] is None else int(tr['lockTime'][0]), 'outputCount': len(tr['outputs']),
                   'sequence': int(inp['sequence'][0]), 'message': message}
            result = reference.execute(ctx)
            observed.append({k: ctx[k] for k in ('unlock', 'lock', 'lockTime', 'sequence', 'message')} |
                            {'occurrence': j, 'index': i, 'events': result['events'], 'outcome': result['status']})
            if result['status'] != 'ok':
                return observed
    return observed


def old_jobs(occurrences, frames, resolved):
    """Independent exact reference for the two 1-of-2 old-mode fixture layouts."""
    expected = [{'transaction': 2, 'input': 0, 'events': []}]
    for j, (version, tag) in MODES.items():
        raw = bytes.fromhex(occurrences[j]['rawHex'])
        frame = frames[j]
        same(frame[0], version, 'independent V5 versus V6 raw dispatch')
        coin, = resolved[j]['spent']
        lock = coin['script']
        source, = frame[-1]['transparent']['inputs']
        unlock = bytes.fromhex(source['scriptSig']['wireHex'])
        dummy, sig = list(reference.instructions(unlock))
        same([dummy[3], sig[3][-1]], [b'', tag], 'exact old Script layout and hash type')
        op = list(reference.instructions(bytes.fromhex(lock)))
        one, good, wrong, two, last = op
        pc, ordinal, opcode, data = last
        same([one[2], two[2], opcode, data], [0x51, 0x52, 0xae, None], 'old multisig opcode layout')
        message = old_digest(version, raw, [coin], tag)
        need(message != old_digest(version, raw, [coin], 1), 'dynamic old-format message not ALL')
        der = sig[3][:-1]
        trials = []
        for k, (key, result) in enumerate(zip((wrong[3], good[3]), (False, True), strict=True)):
            same(reference.verify(key, der, message), result, 'independent old-format trial result')
            fields = {'phase': 'lock', 'program': lock, 'pc': pc, 'ordinal': ordinal,
                      'opcode': opcode, 'signatureIndex': 0, 'keyIndex': k, 'operand': sig[3].hex(), 'key': key.hex()}
            trials.extend((dict(kind='attempt', **fields),
                           dict(kind='verify', **fields, der=der.hex(), tag=tag, digest=message.hex(), result=result)))
        expected.append({'transaction': j, 'input': 0, 'events': trials})
    return expected


def check_mixed_pq(a, occurrences, frames, resolved, prior):
    # The Bonsai job is unchanged in both siblings, including the late
    # legacy refusal: the policy verdict is chosen after all VM collectors.
    same(a['transparent']['pq'], prior, 'unchanged original Bonsai spend and reached trial')
    p, = prior
    occ, i = p['occurrence'], p['index']
    tr = frames[occ][-1]
    inp = tr['pqInputs'][i]
    start, stop, script = inp['auth']['scriptSig']
    offset = int(occurrences[occ]['span'][0])
    row = resolved[occ]
    coin = [c for c in row['spent'] if c['kind'] == 'pq'][i]
    message, = [e['digest'] for e in row['signing']['signatures'] if e['kind'] == 'pq' and e['index'] == i]
    same([p[k] for k in ('start', 'stop', 'script', 'commitment', 'lockTime', 'sequence', 'message')],
         [offset + int(start), offset + int(stop), script, coin['commitment'], int(tr['lockTime'][0]),
          int(inp['sequence'][0]), message], 'Bonsai observation binds the actual mixed occurrence and message')


def shielded_jobs(a, data, occurrences, frames, resolved, q, cut):
    """Derive every reached bundle and call from the original occurrence and spent vector."""
    jobs = []
    for i, (occ, parsed, row) in enumerate(zip(occurrences, frames, resolved, strict=True)):
        version, _, _, _, _, body = parsed
        if version == 7:
            request = {**q, 'transactions': [original_tx(occ, i)], 'context': cut,
                       'entries': [{'coin': c} for c in row['spent']]}
            plans = authorization.inventory(request, 0)
        else:
            plans = [legacy_plan(bytes.fromhex(occ['rawHex']), version, pool, row['spent'])
                     for pool in projection.POOLS if pool in body and body[pool]['bindingSig'] is not None]
        for plan in plans:
            pool = plan['pool']
            if version == 7:
                scope = modern_scope(data, occ, q, row, cut, pool)
            else:
                start, stop = map(int, occ['span'])
                scope = dict(cut=cut, job=a['generation'], ordinal=i, start=start, stop=stop, source=occ['rawHex'],
                             header=projection._display(a['scope']['block']),
                             fingerprint=projection._display(a['scope']['fingerprint']),
                             previous=[{'value': int(c['value']), 'scriptPubKey': c['script']} for c in row['spent']])
            scope['owner'] = dict(a['scope'], cut=cut, jobIndex=len(jobs), transaction=i, version=version,
                                  original=occ['rawHex'], spent=row['spent'])
            request = dict(scope=scope, pool=pool, revision=plan['revision'], bundle=plan['bundle'])
            calls = plan['calls']
            jobs.append(dict(request=request, response=dict(request=request, derived=calls[-1]['args']['key'], calls=calls)))
    return jobs


def parallel_tasks(a, frames, shielded, recovery_actions, name):
    """Replay the reached collector schedule, not merely the tasks it chose to report."""
    p = a['parallel']
    workers = 2
    same(set(p), {'session', 'generation', 'workers', 'startedNs', 'finishedNs', 'tasks', 'stages'},
         'parallel report fields')
    same([p['session'], p['generation'], p['workers']], [a['scope']['session'], a['generation'], workers],
         'parallel ownership')

    def clock(*stamps):
        need(all(type(t) is int and t >= 0 for t in stamps)
             and all(x <= y for x, y in zip(stamps, stamps[1:])), 'ordered parallel lifecycle: ' + name)

    marks = [] if name == BAD else MARKS
    same([k for k, _ in p['stages']], marks, 'parallel phase barriers: ' + name)
    start, end = p['startedNs'], p['finishedNs']
    times = [t for _, t in p['stages']]
    clock(start, *times, end)
    # These pinned histories have no unreported speculative slot: the only
    # refusal closes the legacy family at its sole job, then PQ and old run.
    # Check the VM transcripts' coordinates against the *original* input roster.
    sites = {family: [] for family in FAMILIES[:3]}
    for i, (version, _, _, inputs, _, _) in enumerate(frames):
        for kind in ('legacy', 'pq') if version == 7 else ('old',):
            count = len(inputs) if kind == 'old' else sum(k == kind for _, _, k in inputs)
            sites[kind].extend((i, j) for j in range(count))

    expected = []
    for kind in FAMILIES[:3]:
        old = kind == 'old'
        records = a['old'] if old else a['transparent'][kind]
        coordinates = [(r['transaction'], r['input']) if old else (r['occurrence'], r['index']) for r in records]
        same(coordinates, sites[kind], 'source VM input inventory: ' + name)
        for slot, (r, (i, j)) in enumerate(zip(records, coordinates, strict=True)):
            expected.append(dict(family=kind, slot=slot, occurrence=i, input=j, operations=len(r['events']),
                                 status='ok' if old or r['outcome'] == 'ok' else 'rejected',
                                 requestBytes=0, responseBytes=0,
                                 retainedBytes=sum(map(len, iter_wire(r['events'] if old else r, lf=False)))))
    for slot, call in enumerate(shielded):
        q, r = call['request'], call['response']
        n = sum(map(len, iter_wire(r)))
        expected.append(dict(family='shielded', slot=slot, occurrence=q['scope']['owner']['transaction'],
                             input=0, operations=len(r['calls']), status='received',
                             requestBytes=sum(map(len, iter_wire(q))), responseBytes=n, retainedBytes=n))
    if recovery_actions:
        local, = a['recovery']
        expected.append(dict(family='recovery', slot=0, occurrence=0, input=0, operations=recovery_actions,
                             status='received', requestBytes=0, responseBytes=0, retainedBytes=0,
                             localDiagnosticBytes=sum(map(len, iter_wire(local)))))

    coordinates = ('family', 'slot', 'occurrence', 'input')
    same(len(p['tasks']), len(expected), 'ordered parallel task identities: ' + name)
    # Check the whole roster first so omitted, duplicated and substituted
    # identities remain distinct from malformed telemetry on a valid task.
    need(all(all(type(t[k]) is type(want[k]) and t[k] == want[k] for k in coordinates)
             for t, want in zip(p['tasks'], expected, strict=True)), 'ordered parallel task identities: ' + name)
    wave_start = sent = joined = start
    for t, want in zip(p['tasks'], expected, strict=True):
        family = want['family']
        keys = FIELDS | ({'localDiagnosticBytes'} if family == 'recovery' else set())
        same(set(t), keys, 'parallel task fields: ' + name)
        same({k: t[k] for k in want if k not in coordinates}, {k: v for k, v in want.items() if k not in coordinates},
             'parallel task operation, outcome and byte counts: ' + name)
        same([t['speculative'], t['extra']], [False, None], 'unexpected speculative task: ' + name)
        dispatch, begin, finish, join = (t[k] for k in ('dispatchNs', 'startNs', 'endNs', 'joinNs'))
        if t['slot'] % workers == 0:
            wave_start = sent = joined
        clock(sent, dispatch, begin, finish, join, end)
        clock(joined, join)
        if t['slot'] % workers == 0:
            first_join = join
        clock(wave_start, dispatch, first_join)
        if times:
            if family in FAMILIES[:3]:
                clock(join, times[0])
            elif family == 'shielded':
                clock(times[1], dispatch, join, times[2])
            else:
                clock(times[3], dispatch)
        sent, joined = dispatch, join


def state_of(row):
    return row['state'] if 'state' in row else row['observed']


def detail(state):
    return state['historical']['snapshot'][0]['state']


def installed(row):
    return [row[k] for k in ('height', 'phase', 'issued')] + [row.get('tip'), row.get('work'), state_of(row)]


def compare_attempt(a, name, data, parents, history, session, generation, parallel):
    height = HEIGHT if name in MIXED_PINS else int(name[1:4])
    status = 'rejected' if name == BAD else 'ok'
    received = history['receivedAt'] if name == 'h599' else frame(data)['receivedAt']
    same([a['profile'], a['parent'], a['receivedAt'], a['generation'], a['height'], a['status']],
         [OVERLAY, data[4:36][::-1].hex(), received, generation, height, status], 'attempt source and generation: ' + name)
    if name == 'h599':
        same([a['session'], a['raw']], [session, digest(data)], 'historical source occurrence')
        need('parallel' not in a, 'historical prefix does not enter the NU8 task pool')
        return None
    same(a.get('scriptMode'), 'combined', 'installed Script profile')
    same(a['scope'], dict(block=tip(data), fingerprint=digest(data), session=session, generation=generation), 'exact proposed scope')
    same([a['stages'], a.get('reason')], [LATE, REFUSAL] if name == BAD else [ACCEPT, None], 'exact reached acceptance barrier')
    need(('parallel' in a) == parallel, 'actual serial/parallel execution route')
    eq = a['localEquihash']
    same([eq['implementation'], eq['session'], eq['request']['raw'], eq['result']['valid']],
         ['lean-equihash-counted', session, data[:1487].hex(), True], 'local header reached on original bytes')
    parent = parents[a['parent']]
    q, occurrences, frames, _, cut, _, child = signing_sites(data, a, session, parent['entries'])
    resolved = a['resolution']['rows']
    same(set(a['transparent']), {'legacy', 'pq'}, 'transparent report fields')
    if name in MIXED_PINS:
        same([f[0] for f in frames], [7, 7, 5, 5, 6, 7], 'mixed original-format coverage')
        same(a['old'], old_jobs(occurrences, frames, resolved), 'original V5/V6 trial order, site and dynamic signing demand')
        reached = legacy_jobs(occurrences, frames, resolved)
        same(a['transparent']['legacy'], reached, 'original V7 site and variant-0 message')
        one, = reached
        same([one['occurrence'], one['index'], one['outcome'], [e['result'] for e in one['events'] if e['kind'] == 'verify']],
             [5, 0, 'falseTop' if name == BAD else 'ok', [name == GOOD]], 'selected V7 late verdict')
        for j in (2, 3, 4, 5):
            r = resolved[j]
            c, = r['spent']
            same([r['grossIn'], r['grossOut'], r['fee']], [c['value'], c['value'], '0'],
                 'same typed coin binds old/new accounting and signing')
        check_mixed_pq(a, occurrences, frames, resolved, parents['pq'])
    else:
        check_scripts(name, name, a, occurrences, frames, resolved, broad=True)
    shielded, recovery_actions = [], 0
    if status == 'ok':
        shielded = shielded_jobs(a, data, occurrences, frames, resolved, q, cut)
        same(a['shielded'], shielded, 'source-bound ordered shielded requests and calls: ' + name)
        same([a['actionMode'], a['saplingTreeMode']], ['local-sinsemilla', 'local-pedersen'], 'selected tree choices')
        coordinate = source(data, height)
        rec, = a['recovery']
        same(set(rec), {'implementation', 'revision', 'generation', 'coinbaseStart', 'coinbaseStop', 'request', 'response'},
             'only local recovery diagnostics')
        local_row(rec, data, a, coordinate, {digest(data): parents['recovery']}, False)
        recovery_actions = len(coordinate[2])
        if recovery_actions:
            same([(x['pool'], x['role'], x['index'], x['accepted'], x['native']) for x in a['redpallas']],
                 [('ironwood', 'actionSignature', 0, True, True), ('ironwood', 'actionSignature', 1, True, True),
                  ('ironwood', 'binding', None, True, True)], 'local and native Ironwood signature observations')
    else:
        need('shielded' not in a and 'recovery' not in a, 'Script refusal precedes shielded and recovery providers')
    if parallel:
        parallel_tasks(a, frames, shielded, recovery_actions, name)
    return child


def native_calls(folder, command, required):
    requests, replies = [], []
    unrelated = []
    for p in sorted((folder / 'native').iterdir()):
        row = load(p / 'launch.json')
        name, *argv = row['argv']
        same(name, command['paths']['@native'], 'actual pinned native invocation')
        same(row['script'], argv == ['--script-primitive-lines'], 'native process role')
        same(row['denied'], False, 'unneeded Script worker was never even invoked')
        if row['script']:
            same({f.name for f in p.iterdir()}, {'launch.json', 'stdin', 'stdout'}, 'captured native Script pipes')
            requests.extend(rows(p / 'stdin')); replies.extend(rows(p / 'stdout'))
        else:
            same({f.name for f in p.iterdir()}, {'launch.json'}, 'separately scoped native launches')
            unrelated.append(argv)
    same(list(zip(requests, replies, strict=True)), required, 'exact residual provider requests and replies')
    return {'nativeScriptExchanges': len(requests), 'otherNativeProcesses': len(unrelated)}


def shielded_calls(folder, command, expected):
    order = []
    for p in (folder / 'shielded').iterdir():
        same({x.name for x in p.iterdir()}, {'launch.json', 'stdin', 'stdout', 'stderr'}, 'actual native shielded pipe closure')
        same(load(p / 'launch.json'), {'argv': [command['paths']['@shielded']], 'exit': 0}, 'pinned native shielded invocation')
        same((p / 'stderr').read_bytes(), b'', 'no native shielded stream errors')
        request = (p / 'stdin').read_bytes()
        response = identity(p / 'stdout')
        owner = decode(request)['scope']['owner']
        key = (owner['generation'], owner['jobIndex'])
        need(key in expected, 'unexpected or duplicate native shielded exchange')
        call, task = expected.pop(key)
        same([digest(request), response['sha256']], [canonical_sha(call['request']), canonical_sha(call['response'])],
             'actual native shielded frames versus original task owner')
        stamp, pid = p.name.split('-')
        stamp = int(stamp)
        if task is not None:
            need(task['startNs'] <= stamp <= task['endNs'], 'native shielded launch outside its joined task')
            same([task['requestBytes'], task['responseBytes']], [len(request), response['bytes']], 'native shielded traffic bytes')
        order.append((stamp, int(pid), key))
    need(not expected, 'missing native shielded exchange')
    if folder.name == 'retained-serial':
        keys = [key for _, _, key in sorted(order)]
        same(keys, sorted(keys), 'serial native shielded source order')
    return len(order)


def command(root, lane, backend):
    folder = root / 'lanes' / lane
    cmd = load(folder / 'command.json')
    vector = lane in MODES_BY_LANE
    if vector:
        actor = VECTOR_ACTOR
        deny = lane in ('combined', 'hashes-ecdsa', 'ecdsa-hashes')
        roles = ['@actor', *vectors.FLAGS[lane], '@missing' if deny else '@spy']
        inputs = {}
        programs = {'native': backend['programs']['native']}
    else:
        parallel, selected = HISTORY_LANES[lane]
        actor = 'nu8_selection' if selected else 'nu8_acceptance'
        deny = True
        programs = {k: backend['programs'][k] for k in WORKERS}
        fs = root / 'inputs'
        inputs = {k: identity(fs / n) for k,n in [('profile','profile.json'),('initialize','initialize.jsonl'),
                  ('advance','through598.jsonl' if selected else 'advance.jsonl')]}
        roles = ['@actor', '--local-script', *launch_options('local', parallel, legacy=True), '@profile', '@initialize',
                 '@advance', '@sha', '@blake', '@spy', '@pq', programs['pq']['sha256'], backend['source'][LOCK]['sha256'],
                 '@shielded-spy', *(['598'] if selected else [])]
    same([cmd['actor']['name'], cmd['roles'], cmd['providers'], cmd['stdinRoles'], cmd['timeout']],
         [actor, roles, programs, inputs, BOUND], 'original actor invocation and pinned inputs: ' + lane)
    same(cmd['argv'], [cmd['paths'].get(x, x) for x in roles], 'actual resolved invocation')
    same(cmd['environment']['NU8_SCRIPT_DENY'], str(int(deny)), 'sentinel execution policy')
    same(cmd['environment']['NU8_SCRIPT_NATIVE'], cmd['paths']['@native'], 'sentinel pins native actor')
    same(cmd['environment']['LEAN_NUM_THREADS'], '2', 'bounded run environment')
    if not vector:
        same(cmd['environment']['NU8_SCRIPT_SHIELDED'], cmd['paths']['@shielded'], 'shielded transport pins native actor')
    termination = load(folder / 'exit.json')
    same(termination.get('exit'), 0, 'actual actor exit')
    same(set(termination) - ({'reports'} if not vector else set()), {'exit'}, 'actor exit fields')
    if 'reports' in termination:
        need(type(termination['reports']) is list, 'Script report digest roster')
    return cmd, termination.get('reports')


def check_vectors(root, backend):
    q = vectors.vectors(load(root / 'inputs/v7-original-controls.json'))
    expected = [reference.expected(request) for _,_,request in q]
    report, actual = {}, {}
    for name, mode in MODES_BY_LANE.items():
        p = root / 'lanes' / name
        cmd, _ = command(root, name, backend)
        same((p / 'requests.jsonl').read_bytes(), b''.join(wire(r) for _,_,r in q), 'exact original vector input')
        same(list(rows(p / 'steps.jsonl')), [dict(label=n, status=None, sources=[]) for n,_,_ in q], 'vector occurrence roster')
        same((p / 'stderr').read_bytes(), b'', 'no vector transport refusal')
        with (p / 'stdout.jsonl').open('rb') as stream:
            got = []
            for report, _ in zip(captured(stream), q, strict=True):
                need(report.outcome is None, name + ': unexpected streamed vector reply')
                got.append(report.body)
        same([d.get('scriptMode') for d in got], [mode] * len(q), 'selected V7 probe Script profile')
        plain = [{k: v for k,v in d.items() if k != 'scriptMode'} for d in got]
        report[name] = vectors.compare(q, expected, plain) | native_calls(p, cmd, vectors.residual(q, expected, name))
        actual[name] = plain
    report['semanticControls'] = vectors.challenges(q, expected, actual['combined'])
    return report


def history_reports(stream, digests):
    """Stream complete history reports; pre-report evidence has the legacy limits."""
    reports = captured(stream)
    if digests is None:
        for report in reports:
            need(report.outcome is None, 'missing streamed Script report receipts')
            yield report.body
    else:
        need(type(digests) is list, 'Script report digest roster')
        for report, pin in zip(reports, digests, strict=True):
            same(report.copy_logical(), pin, 'Script logical report digest')
            yield report.body


def check_history(root, backend, name, references, *, control=None):
    p = root / 'lanes' / name
    cmd, digests = command(root, name, backend)
    with (p / 'stdout.jsonl').open('rb') as stream:
        return _check_history(root, p, name, cmd, history_reports(stream, digests), references, control)


def _check_history(root, p, name, cmd, attempts, references, control):
    parallel, selected = HISTORY_LANES[name]
    requests = iter(rows(p / 'requests.jsonl'))
    steps = iter(rows(p / 'steps.jsonl'))
    init = last = next(attempts, None)
    need(init is not None, 'missing Script replay anchor')
    history_anchor(init, selected, name)
    acct = 'h598' if selected else 'h599'
    same(state_of(init), state_of(references[acct]), 'actual replayed original prefix state')
    raw = raw_inputs(root)
    history = load(root / 'inputs/h599.json')
    raw['h599'] = bytes.fromhex(history['request']['sourceHex'])
    exact_parents = {detail(state_of(r))['tip']: state_of(r) for r in references.values()}
    exact_parents['pq'] = references['h602']['attempts'][0]['transparent']['pq']
    # The retained native comparison supplies exact projected outputs, joined
    # below to unchanged original H602 coinbase action bytes in both siblings.
    old_recovery = references['h602']['attempts'][0]['recovery']
    native, = old_recovery
    _, _, _, request = source(raw['h602'], HEIGHT)
    same([native['exit'], native['request']], [0, request], 'original native Ironwood recovery provenance')
    exact_parents['recovery'] = sdk_positive(native['response'], request)
    gen = init['owner'][1] if selected else init['generation']
    session = init['owner'][0] if selected else init['session']
    ranks = {}
    mixed_report = None
    count = 0
    installed_sources = []
    expected_shielded = {}
    finished = 0

    def compare_reply(label, q, status, blocks):
        nonlocal last, gen, installed_sources, finished, mixed_report, count
        count += 1
        same(next(requests), q, 'exact command/source ticket: ' + label)
        same(next(steps), dict(label=label, status=status, sources=list(blocks)), 'required case inventory: ' + label)
        row = next(attempts, None)
        need(row is not None, 'missing Script reply: ' + label)
        if control is not None:
            row = control(label, row)
        same(row['status'], status, 'public result: ' + label)
        child = None
        for a,b in zip(row['attempts'], blocks, strict=True):
            child = compare_attempt(a, b, raw[b], exact_parents, history, session, gen, parallel)
            calls = a.get('shielded', [])
            if 'parallel' in a:
                p = a['parallel']
                need(finished <= p['startedNs'], 'prior attempt not drained')
                finished = p['finishedNs']
                tasks = [t for t in p['tasks'] if t['family'] == 'shielded']
            else:
                tasks = [None] * len(calls)
            for i, (call, task) in enumerate(zip(calls, tasks, strict=True)):
                expected_shielded[gen, i] = (call, task)
            gen += 1
        same(row['owner'][:2] if selected else [row['session'], row['generation']], [session, gen], 'fresh producer ownership')
        if selected:
            coordinates = detail(state_of(row))
            same([row['tip'], row['work']], [coordinates['tip'], str(coordinates['chainWork'])], 'selector public tip and work')
            rev = last['owner'][2] + int(q['op'] in ('receive', 'policy', 'check'))
            same(row['owner'][2], rev, 'exact selector journal revision')
            if q['op'] == 'plan':
                same(row['ticket']['owner'], row['owner'], 'original source-bound plan owner')
                same(row['ticket']['cut'], 598 if label.endswith(GOOD) else 601, 'greatest work fork cut')
                candidates = [int(x['work']) for x in row['checked'] if x['status'] == 'checked']
                picked, = [x for x in row['checked'] if x['rank'] == row['ticket']['rank']]
                same(int(picked['work']), max(candidates), 'greatest admitted branch work')
        if status in ('ok', 'published'):
            b = blocks[-1]
            if selected:
                cut = 0 if b == GOOD else 3
                installed_sources = installed_sources[:cut] + [[ranks[n], session, att['generation'], att['receivedAt']]
                                   for n,att in zip(blocks, row['attempts'], strict=True)]
            else:
                installed_sources = [att['generation'] for att in reversed(row['attempts'])] + installed_sources[len(q['detach']):]
            same([row['issued'], row['progress']], [installed_sources, len(blocks)], 'exact installed occurrences and progress')
            s = state_of(row)
            outcome_state(s, raw[b], HEIGHT if b == GOOD else int(b[1:4]), OVERLAY)
            projection._check_inventory('independent installed typed inventory', s['entries'], child)
            if b in references:
                same(s, state_of(references[b]), 'full unchanged original child state')
            else:
                expected = detail(state_of(references['h602']))
                actual = detail(s)
                fields = [k for k in expected if k.endswith(('Balance','Root','Frontier','LeafCount'))]
                same({k: actual[k] for k in fields}, {k: expected[k] for k in fields}, 'unchanged funded/transparent/tree accounting')
        else:
            same(installed(row), installed(last), 'full published state survives private/failed work: ' + label)
        if selected and label.startswith('receive-'):
            ranks[label[8:]] = row['rank']
        if label == ('publish-' + GOOD if selected else 'mixed'):
            mixed_report = row
        last = row
        return row

    schedule(selected, init, compare_reply, raw, history)
    need(next(attempts, None) is None and next(requests, None) is None and next(steps, None) is None, 'complete ordered capture')
    record, end = mixed_report, last
    mixed = record['attempts'][-1]
    continuation = end['attempts'][-1]
    same([len(mixed['recovery'][0]['response']['outputs']), len(mixed['redpallas'])], [2, 3], 'consequential mixed recovery and signatures')
    need(len(mixed['action']) > 96 and all(r['source'] == 'local-sinsemilla' for r in mixed['action']),
         'consequential mixed local Action tree')
    need(len(continuation['sapling']) > 64 and
         all(r['source'] == 'local-pedersen' for r in continuation['sapling']), 'consequential continuation Sapling tree')
    same(continuation['redjubjub'], references['h603-v7']['attempts'][-1]['redjubjub'], 'original local/native RedJubjub spend and binding')
    same([(r['role'], r['native'], r['accepted']) for r in continuation['redjubjub']],
         [('spendSignature', True, True), ('binding', True, True)], 'consequential local Sapling signature checks')
    stats = native_calls(p, cmd, [])
    same(stats['otherNativeProcesses'], 0, 'no additional native launches in the combined history')
    stats['nativeShieldedExchanges'] = shielded_calls(p, cmd, expected_shielded)
    return record, end, {'cases': count, 'installedHeight': end['height'], 'localIronwoodOutputs': 2,
                         'localSaplingSignatures': 2, **stats}


REUSED_COMPONENTS = {
    '02/index.json': 'b9cc2da194809965ec8b21294927f14ed249dd72075bf8b68795800237b80850',
    '02/readback.json': '04a48cb8a95eb3996adda83132926b0f97eb3cd26cc234722abe636c00084bbf',
    '02/semantic-controls.json': 'd7cc88b729c2c533d0887c6c4a55429dc2ecbf0c4416d30306ba44c990f1b0e9',
    '03/readback.json': '840952c3c97a636104df4b0a644dbc83755cc03c50387f2a42534f214cf793e9',
    '03/reader-controls.json': 'c19806d39b3522c63abbbaa3e951ee66419b48c04e90b34c9f66bb0be0ebae2f',
    '03/script-ecdsa-component.tar.xz.sha256': 'c2a647f085f71eccd80b874be2be38ca3d3a41c5613b2a64d669f2e6c65f0fe1',
}


def inputs(root):
    fs = root / 'inputs'
    same(identity(fs / AUTHORITY)['sha256'], OLD_SEALS['overlay/producer.json'], 'retained producer authority')
    retained = load(fs / AUTHORITY)
    same(identity(fs / 'profile.json')['sha256'], OVERLAY, 'selected immutable profile contract')
    same(identity(root / 'deployment/profiles/configured-regtest-nu7.json')['sha256'], OVERLAY, 'probe profile bytes')
    same(identity(root / 'deployment' / LOCK), retained['source'][LOCK], 'actual Bonsai lock')
    same((root / 'deployment/native-spy').read_text(), PROXY, 'actual native pass-through/sentinel helper')
    same((root / 'deployment/shielded-spy').read_text(), SHIELDED_PROXY, 'actual native shielded stream wrapper')
    same(identity(root / 'deployment' / TRANSPORT), retained['source'][TRANSPORT], 'actual historical transport helper')
    for f in ORIGINALS:
        same(identity(fs / f), retained['inputs'][f], 'original protocol occurrence ' + f)
    for name, (_, _, pin) in REUSED_STATES.items():
        same(identity(fs / 'reconsumed' / (name + '.json'))['sha256'], pin, 'immutable earlier state witness ' + name)
    for name, pin in REUSED_COMPONENTS.items():
        same(identity(fs / 'reused-components' / name)['sha256'], pin, 'reused primitive readback ' + name)
    return retained, {n: logical_file(fs / 'reconsumed' / (n + '.json')) for n in REUSED_STATES}


def mining(root):
    fs = root / 'inputs'
    mixed = fs / 'mixed'
    templates_by_name, expected = templates(fs)
    actual = load(mixed / 'construction.json')
    same({k: actual[k] for k in expected}, expected, 'deterministic fixture derivation with retained witness binding')
    same(actual['minerSource'], {f: identity(mixed / 'miner-source' / f) for f in MINER_SOURCE}, 'miner source and locked builds')
    need(HEX.fullmatch(actual['miner']['sha256']) and 'arm64' in actual['miner']['architecture'], 'excluded actual miner identity')
    for name, (candidate, recipe) in templates_by_name.items():
        raw = (mixed / (name + '.raw')).read_bytes()
        same(digest(raw), MIXED_PINS[name], 'independently selected mined original')
        same((mixed / (name + '.candidate')).read_bytes(), candidate, 'committed header and transaction template')
        same(bytes.fromhex((mixed / (name + '.stdout')).read_text().strip()) + candidate[1487:], raw,
             'original miner output binds block bytes')
        result = load(mixed / (name + '.mining.json'))
        same([result['argv'][1:], result['exit'], result['roots']],
             [[candidate[:140].hex(), str(actual['workers'])], 0, recipe], 'exact miner invocation and commitments')
        same(Path(result['argv'][0]).name, actual['miner']['name'], 'same recorded miner')
        valid(candidate, raw)


def actors(root):
    d = root / 'actors'
    info = load(d / 'measured.json')
    same(info['track'], 'nu8', 'current actor branch')
    need(re.fullmatch(r'[a-f0-9]{40}', info['sourceRevision']), 'current actor source identity')
    need('Lean (version 4.37.1,' in info['compiler']['version'] and
         '6be762c4573d467cf3159beda61a8e74cc269a36' in info['compiler']['version'], 'current pinned compiler')
    graph = info['source']
    original = load(d / 'build/build.json')
    build = load(d / 'build/exit.json')
    same([original['revision'], build['exit'], build['log']],
         [info['sourceRevision'], 0, identity(d / 'build/build.log')['sha256']], 'actual successful deployment link provenance')
    for entry in graph['modules'].values():
        same(identity(d / 'source' / entry['source'])['sha256'], entry['sha256'], 'deployed transitive source ' + entry['source'])
    for name, pin in graph['locks'].items():
        same(identity(d / 'source/lean' / name)['sha256'], pin, 'deployed build pin ' + name)
    same(identity(d / 'source/lean/lakefile.toml')['sha256'], graph['configuration'], 'deployed package configuration')
    for lane in (*MODES_BY_LANE, *HISTORY_LANES):
        observed = load(root / 'lanes' / lane / 'command.json')['actor']
        name = observed['name']
        target = graph['targets'][name]['root']
        expect = info['workers'][name]
        same({k: observed[k] for k in ('sha256', 'bytes')}, expect['binary'], 'actual deployed executable hash')
        same(observed['architecture'], expect['architecture'], 'deployed binary architecture (not shipped)')
        original_info = original['programs'][name]
        same({k: observed[k] for k in ('sha256', 'bytes', 'architecture')},
             {k: original_info[k] for k in ('sha256', 'bytes', 'architecture')}, 'original build and deployment identify one actor')
        for ext, key in [('trace', 'trace'), ('rsp', 'response')]:
            same(identity(d / 'build' / (name + '.' + ext))['sha256'], original_info[key], 'original native link ' + key)
        trace = load(d / (name + '.trace'))
        same([trace['synthetic'], trace['outputs'], trace['inputs'][0][0]], [False, expect['output'], target + ':linkInfo'],
             'deployed target descriptor')
        rsp = (d / (name + '.rsp')).read_text()
        need(target.replace('.', '/') + '.c.o.export' in rsp, 'deployed root reached during link')
    return info['sourceRevision']


def validate(root, report_vectors=True):
    backend, refs = inputs(root)
    mining(root)
    revision = actors(root)
    vs = check_vectors(root, backend) if report_vectors else None
    h = {name: check_history(root, backend, name, refs) for name in HISTORY_LANES}
    serial_mixed, serial_last, _ = h['retained-serial']
    for name in ('retained-parallel', 'selection'):
        mixed, last, _ = h[name]
        same(state_of(mixed), state_of(serial_mixed), 'whole mixed state across actual consumers')
        same(state_of(last), state_of(serial_last), 'whole continuation state across actual consumers')
        for field in ('transparent', 'old'):
            same(mixed['attempts'][-1][field], serial_mixed['attempts'][-1][field], 'exact source-order transcript across actual consumers')
    applicability = {
        'lean/Zcash/Validation/Historical/ScriptHashes.lean': '0ee82e60a4f75b09fa22c31a5b6e7b8a7de2479a4214fb5761387a4781367edf',
        'lean/Zcash/Primitives/ScriptHash/Sha1.lean': 'aedba4ef74827defe18a9ea3d131d42bdad4ae5c8ce0153f7ea802a8f148c4aa',
        'lean/Zcash/Primitives/ScriptHash/Ripemd160.lean': '8dba3b74ca9a04bf3ef2bb287edc085d88059ffd26779853c04ab93c6097bcbb',
        'lean/Zcash/Validation/Historical/ScriptEcdsa.lean': 'c03aea00c41a72e63843982e160e3eafb568ecb8378b2fc6b670d9054d8fd9df',
    }
    for path, pin in applicability.items():
        same(identity(root / 'actors/source' / path)['sha256'], pin, 'unchanged original primitive owner')
    return {'scope': 'original native comparisons, current local executions, and prior scoped reconsumption; no universal equivalence',
            'actorRevision': revision, 'vectors': vs, 'history': {n: v[2] for n,v in h.items()},
            'mixedSource': MIXED_PINS,
            'reusedComponents': 'authenticated component reports for byte-identical selected primitive owners; full campaigns retained in prior archives',
            'identicalPrimitiveOwners': applicability}


def controls(root):
    backend, refs = inputs(root)
    passed = []

    def reseal(label, relative, update, check, expected):
        with tempfile.TemporaryDirectory(prefix='nu8-script-resealed-') as scratch:
            from os import link
            test = Path(scratch) / 'packet'
            shutil.copytree(root, test, copy_function=link)
            changed = test / relative
            replacement = changed.with_name(changed.name + '.change')
            if update is None:
                changed.unlink()
            else:
                update(changed, replacement)
                replacement.replace(changed)
            original = load(test / 'seal.json')
            (test / 'seal.json').unlink()
            if update is None:
                del original[relative]
            else:
                original[relative] = identity(changed)
            emit(test / 'seal.json', original)
            check_seal(test, identity(test / 'seal.json')['sha256'])
            try:
                check(test)
            except ValueError as exc:
                same(str(exc), expected, 're-sealed ' + label + ' discriminator')
            except FileNotFoundError as exc:
                if update is not None:
                    raise
                same(Path(exc.filename).relative_to(test).as_posix(), relative, 'required absent role')
            else:
                raise ValueError('re-sealed control survived: ' + label)
        passed.append(label)

    def jsonl(transform):
        def replace(old, new):
            original = list(rows(old))
            transform(original)
            new.write_bytes(b''.join(map(wire, original)))
        return replace

    vec = 'lanes/combined/stdout.jsonl'
    reseal('omit-required-vector-role', vec, None, lambda r: check_vectors(r, backend), None)
    def exchange(records):
        records[-1] = dict(records[-2], id=records[-1]['id'])
    reseal('equal-count-vector-substitution', vec, jsonl(exchange), lambda r: check_vectors(r, backend),
           'local-untried-restored-suffix: different legacy execution response')
    reseal('stale-deployment-contract', 'inputs/profile.json',
           lambda old,new: new.write_bytes(old.read_bytes() + b' '), inputs, 'selected immutable profile contract')

    def challenge_history(label, lane, target, change, error):
        # Apply the semantic counterfactual only after validating the real
        # transport report and its receipt. Never flatten a history capture.
        def control(case, row):
            return change(row) if case == target else row

        try:
            check_history(root, backend, lane, refs, control=control)
        except ValueError as exc:
            same(str(exc), error, label + ' discriminator')
        else:
            raise ValueError('semantic control survived: ' + label)
        passed.append(label)

    def wrong_old_message(row):
        a, = row['attempts']
        old = list(a['old'])  # fixed mixed-input fixture
        old5, old6 = (r for r in old if r['transaction'] in MODES)
        event5, event6 = old5['events'][1], old6['events'][1]
        need(event5['digest'] != event6['digest'] and event5['result'] == event6['result'] is False,
             'old source-blind countermodel still has same shape/result')
        old6['events'] = [dict(e, digest=event5['digest']) if i == 1 else e
                          for i, e in enumerate(old6['events'])]
        return dict(row, attempts=[dict(a, old=old)])

    challenge_history('foreign-old-format-message-repaired-coordinate', 'retained-serial', 'mixed', wrong_old_message,
                      'original V5/V6 trial order, site and dynamic signing demand')

    def bypass(row):
        state = projection._patch(state_of(row), ('entries', 0, 'payload', 'value'), lambda value: value + 1)
        return dict(row, observed=state)

    challenge_history('unpublished-state-bypass', 'retained-serial', 'late-refusal', bypass,
                      'full published state survives private/failed work: late-refusal')
    lane = 'retained-parallel'
    challenge = lambda r: check_history(r, backend, lane, refs)
    raw = raw_inputs(root)

    def task_control(label, name, change, error='ordered parallel task identities'):
        fingerprint = digest(raw[name])
        target = {GOOD: 'mixed', BAD: 'late-refusal', 'h603-v7': 'healthy-replacement'}[name]

        def mutate(row):
            attempts = []
            for a in row['attempts']:
                if a['scope']['fingerprint'] == fingerprint:
                    tasks = list(a['parallel']['tasks'])  # fixed Script fixture task roster
                    change(tasks)
                    a = dict(a, parallel=dict(a['parallel'], tasks=tasks))
                attempts.append(a)
            return dict(row, attempts=attempts)

        challenge_history(label, lane, target, mutate, error + ': ' + name)

    task_control('omit-mixed-success-tasks', GOOD, list.clear)
    task_control('omit-mixed-late-pq-task', BAD, lambda tasks: tasks.remove(next(t for t in tasks if t['family'] == 'pq')))

    def duplicate(tasks):
        first, second = [i for i, t in enumerate(tasks) if t['family'] == 'old'][:2]
        tasks[second] = tasks[first].copy()

    task_control('equal-count-duplicate-mixed-old-task', GOOD, duplicate)

    def zero_counts(tasks):
        for task in tasks:
            task['operations'] = 0

    task_control('zero-mixed-operation-counts', GOOD, zero_counts, 'parallel task operation, outcome and byte counts')
    task_control('foreign-h603-task-coordinate', 'h603-v7', lambda tasks: tasks[-1].update(occurrence=0))
    task_control('reverse-h603-shielded-slots', 'h603-v7', list.reverse)
    task_control('native-bytes-substitution', 'h603-v7', lambda tasks: tasks[0].update(requestBytes=0),
                 'parallel task operation, outcome and byte counts')

    native = min((root / 'lanes' / lane / 'shielded').iterdir()) / 'stdout'
    reseal('contradictory-native-shielded-frame', native.relative_to(root).as_posix(),
           lambda old, new: new.write_bytes(old.read_bytes().replace(b'"accepted":true', b'"accepted":false', 1)),
           challenge, 'actual native shielded frames versus original task owner')
    return {'scope': 'resealed evidence controls and Script counterfactuals after transport binding; not rebuilt mutants',
            'rejected': passed}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('packet', type=Path)
    p.add_argument('--pin', required=True)
    p.add_argument('--controls', action='store_true')
    a = p.parse_args()
    check_seal(a.packet, a.pin)
    result = controls(a.packet) if a.controls else validate(a.packet)
    print(wire(result).decode().rstrip())


if __name__ == '__main__':
    main()
