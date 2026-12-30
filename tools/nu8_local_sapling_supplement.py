#!/usr/bin/env python3
"""Run and reconsume the focused NU8 Sapling activation supplement."""
import argparse
import json
import os
from pathlib import Path
import platform
import shlex
import signal
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import nu8_local_sapling_cases as c
import nu8_local_sapling_fixtures as f
from delivery_local import launch_path
from nu8_local_sapling_supplement_issue import (DESTINATIONS, NEXT, ORIGINALS, WINNER,
    continuation_coinbase, creator, history, message, old_authorizer, previous_output)
from nu8_redjubjub_read import independent, sapling_calls
import nu8_sapling_lifecycle_issue as l
from nu8_sapling_lifecycle_reference import frame, need, original_rows, reverse, same, sha
from nu8_sapling_lifecycle_worker import meta

HOSTS = {'darwin-arm64': ('Darwin', 'arm64'), 'linux-x86_64': ('Linux', 'x86_64')}
STARTUP = ('profile.json', 'initialize.jsonl', 'replay-residual.jsonl')
RETAINED = ('state', 'issued', 'height', 'tip', 'work', 'phase')
PROBES = {'historical': ({'command': 'execute', 'jobs': [{'kind': 6}]}, ['--primitives']),
          'shielded': ({'pool': 'sapling'}, [])}


def projection(row):
    return {n: row[n] for n in ('tip', 'height', 'work', 'phase')} | {'state': c.state_pin(row['state'])}


def schedule(root, exchange, authorize=lambda *_: None):
    last = exchange()
    same((last['status'], last['height'], last['phase'], last['issued']),
         ('checked', 505, 'historical', []), 'original common H505')
    common = last
    candidates = {}
    crossing_raw = c.block(root, WINNER)

    def send(op, status, *, observe=False, **fields):
        nonlocal last
        before = last
        last = exchange(dict(op=op, owner=before['owner'], observe=observe, **fields))
        same(last['status'], status, (op, fields.get('rank'), [(a.get('status'), a.get('reason')) for a in last['attempts']]))
        same(last['owner'][0], common['owner'][0], 'foreign selector session')
        if status != 'published':
            same({n: last[n] for n in RETAINED[2:]}, {n: before[n] for n in RETAINED[2:]}, 'private check advanced active cut')
        return last

    def validate(row, raw, h, clock, generation):
        owner = row['scope'] if 'scope' in row else row
        same((row['receivedAt'], owner['session']), (clock, common['owner'][0]), 'attempt uses a foreign clock or session')
        observed = c.attempt(row, raw, h, generation, 'local')
        if h == 600 and raw == crossing_raw:
            authorize(row, raw, generation)
            same([(job['transaction'], job['version'], job['spends'], job['outputs']) for job in row['localSapling']],
                 [(1, 7, 1, 2), (2, 5, 0, 2), (3, 6, 0, 2)], 'actual mixed modern local authorization jobs')
        return observed

    def admit(name, raw, h, parent, envelope):
        clock = envelope['receivedAt']
        received = send('receive', 'pending', parent=parent, notice=frame(raw) | dict(receivedAt=clock))
        rank = received['rank']
        same(rank, len(candidates) + 1, 'source receipt rank')
        checked = send('check', 'checked', rank=rank, block=envelope, budget=1)
        tr, = checked['attempts']
        observed = validate(tr, raw, h, clock, received['owner'][1])
        candidates[rank] = (name, raw, h, clock, observed)
        return rank

    def branch(family, modern):
        ranks = []
        parent = 0
        for h, envelope in enumerate(f.lines(root / f'{family}-residual.jsonl'), 506):
            old, = envelope['blocks']
            parent = admit(f'{family}{h}', bytes.fromhex(old['request']['sourceHex']), h, parent, old)
            ranks.append(parent)
        same(h, 599, 'original historic fork interval')
        for h, name in enumerate(modern, 600):
            raw = c.block(root, name)
            parent = admit(name, raw, h, parent, frame(raw))
            ranks.append(parent)
        return ranks

    def plan(ranks):
        ticket = send('plan', 'checked', observe=True)['ticket']
        same((ticket['rank'], ticket['cut'], ticket['length'], ticket['modern']),
             (ranks[-1], 505, 0, True), 'greatest-work crossing ticket')
        return ticket

    def publish(ranks, ticket, *, stop=False):
        before = last
        generation = before['owner'][1]
        budget = len(ranks) - int(stop)
        row = send('publish', 'blocked' if stop else 'published', observe=True, ticket=ticket['owner'], budget=budget)
        same(row['progress'], budget, 'private work and successful publication progress')
        for i, (rank, tr) in enumerate(zip(ranks[:budget], row['attempts'], strict=True)):
            _, raw, h, clock, staged = candidates[rank]
            same(validate(tr, raw, h, clock, generation+i), staged, 'fresh reapplication differs from contender check')
        if stop:
            same({k: row[k] for k in RETAINED}, {k: before[k] for k in RETAINED}, 'stopped replacement published state or edges')
            same(candidates[ranks[budget-1]][0], WINNER, 'stop did not run the crossing Spend privately')
        else:
            same(row['issued'], [[rank, row['owner'][0], generation+i, candidates[rank][3]] for i, rank in enumerate(ranks)],
                 'same fresh chronological issued spine')
            _, raw, h, _, _ = candidates[ranks[-1]]
            c.state_fields(row['state'], raw, h)
            same(int(row['work']), int(common['work']) + sum(c.work(candidates[r][1]) for r in ranks), 'original accumulated work')
        return row

    baseline = f.load(root / 'baseline-states.json')
    send('policy', 'checked', limits=dict(anchor='research', retainedFrom=505, maxUndo=None))
    light = branch('light', ('live-h600', 'live-h601', 'live-h602'))
    first = publish(light, plan(light))
    same(first['state'], baseline[first['tip']], 'original funded light branch state')
    heavy = branch('heavy', (WINNER, NEXT))
    h600 = send('inspect', 'checked', rank=heavy[-2])['detail']
    h601 = send('inspect', 'checked', rank=heavy[-1])['detail']
    ticket = plan(heavy)
    stopped = publish(heavy, ticket, stop=True)
    stale = send('publish', 'stale', observe=True, ticket=ticket['owner'], budget=len(heavy))
    same((stale['attempts'], stale['progress'], stale['state'], stale['issued']), ([], 0, first['state'], first['issued']),
         'discarded ticket did further work or published')
    installed = publish(heavy, plan(heavy))
    same(installed['state'], h601, 'reapplication did not reproduce the independently checked successor')
    need(first['height'] > installed['height'] and int(first['work']) < int(installed['work']), 'height and work must disagree')
    parent = baseline[crossing_raw[4:36][::-1].hex()]
    crossed = c.state_fields(h600, crossing_raw, 600, parent)
    c.state_fields(h601, c.block(root, NEXT), 601, h600)
    need(meta(first['state'])['ironwoodValueBalance'] != crossed['ironwoodValueBalance'] and
         meta(first['state'])['saplingRoot'] != crossed['saplingRoot'], 'replacement did not change nonempty shielded state')
    return dict(light=first, stopped=stopped, crossing=h600, installed=installed, common=common)


def _bin_paths(bins):
    root = launch_path(bins)
    return {role: str(root / name) for role, name in c.ACTOR_NAMES.items() if role != 'acceptance'}


def selected_launch(prior, bins=None):
    original = f.load(prior / 'launch.json')
    argv = original['argv']
    same((argv[1], argv[-1]), ('--local-sapling', '505'), 'prior selector mode and common height')
    paths = dict(zip(('selection', 'sha', 'blake', 'pq'), (argv[0], argv[5], argv[6], argv[8]), strict=True))
    for role, name in [('historical', 'native'), ('shielded', 'shielded')]:
        script = shlex.split((prior / ('relay-' + role)).read_text().splitlines()[1])
        same((script[-2], script[-5]), ('--refuse', role), 'prior fail-on-call guard command')
        paths[name] = script[-4]
    if bins is not None:
        paths = _bin_paths(bins)
    paths = {k: Path(p) for k, p in paths.items()}
    same({k: f.seal(p) for k, p in paths.items()}, {k: original['actors'][k] for k in paths},
         'actual activation executables changed')
    return original, paths


def run(root, out, source, prior, timeout, bins=None):
    previous, paths = selected_launch(prior, bins)
    actors = {k: previous['actors'][k] for k in paths}
    same((platform.system(), platform.machine()), (previous['platform'], previous['arch']), 'not the original target platform')
    same(c.source_seals(source), previous['sources'], 'unchanged selected runtime and guard sources')
    out.mkdir(parents=True, exist_ok=False)
    historical = c.wrapper(source, out, 'historical', paths, True)
    shielded = c.wrapper(source, out, 'shielded', paths, True)
    argv = [str(paths['selection']), '--local-sapling', *[str(root / name) for name in STARTUP], str(paths['sha']),
            str(paths['blake']), historical, str(paths['pq']), actors['pq']['sha256'], f.seal(source / c.LOCK)['sha256'],
            shielded, '505']
    host = tuple(platform.uname())
    f.save(out / 'launch.json', dict(argv=argv, cwd=str(source), environment={'LEAN_NUM_THREADS': '2'}, host=host,
        platform=host[0], arch=host[4], actors=actors, inputs={n: f.seal(root / n) for n in STARTUP}, sources=previous['sources'],
        reusedLaunch=previous, **({'bins': bins} if bins is not None else {})))
    with (out / 'requests.jsonl').open('xb') as sent, (out / 'replies.jsonl').open('xb') as received, \
         (out / 'stderr.log').open('xb') as errors:
        process = subprocess.Popen(argv, cwd=source, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=errors, start_new_session=True, env=os.environ | {'LEAN_NUM_THREADS': '2'})
        try:
            pipe = c.Pipe(process, received, timeout)

            def exchange(request=None):
                if request is not None:
                    raw = c.wire(request)
                    sent.write(raw)
                    sent.flush()
                    process.stdin.write(raw)
                    process.stdin.flush()
                return pipe.read()

            schedule(root, exchange)
            status = pipe.finish()
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
        same(status, 0, 'genuine selected worker failed')
    f.save(out / 'exit.json', {'exit': status})


def read_inputs(root, original):
    same({n: f.seal(root / n) for n in ORIGINALS}, {n: f.seal(original / n) for n in ORIGINALS},
         'fork source subset does not match the previous selected checkpoint')
    prefix = history(root)
    origin = creator(prefix)
    parent = f.load(root / 'baseline-states.json')[reverse(prefix.tip.hex())]
    baseline = c.block(root, 'heavy600')
    winner = c.block(root, WINNER)
    successor = c.block(root, NEXT)
    profile_bytes = (root / 'profile.json').read_bytes()
    profile = json.loads(profile_bytes)
    profile_hash = sha(profile_bytes)
    before = meta(parent)
    old_trees = l.projection._pool_trees(before)
    where = l.cut(profile_hash, prefix.tip_header, 600, 600)
    same((winner[:36], winner[100:108]), (baseline[:36], baseline[100:108]), 'replacement changed the original heavy header context')
    txs = f.transactions(winner)
    same(txs[:1], f.transactions(baseline), 'altered the original activation coinbase')
    parsed = l.projection._parsed(winner)
    _, resolved, _, _ = l.projection._project_transactions(parent['entries'], parsed, 600)
    same([(row[0], row[3][0], row[4], row[5]) for row in resolved],
         [(True, 0, 0, 0), (False, 13000, 0, 0), (False, 0, 0, 0), (False, 0, 0, 0)], 'original mixed value flows')
    same([len(r[1]) for r in resolved], [0, 0, 1, 1], 'exact previous-output inventory')
    auth = {}
    issuers = f.load(root / 'issuers.json')
    with l.Trees(transcript=f.load(root / 'compressions.json')) as oracle:
        l.same_tree(old_trees['sapling'], prefix.tree(oracle, 599).observe())
        for ordinal, (version, row) in enumerate(zip((7, 5, 6), original_rows(winner, 600)[1:], strict=True), 1):
            start, stop = row['txSpan']
            tx = winner[start:stop]
            spent = resolved[ordinal][1]
            same((row['ordinal'], row['format'], row['transactionSha256']), (ordinal, f'v{version}', sha(tx)),
                 'original physical transaction site')
            name = f'v{version}-heavy600'
            factory = root / 'factory' / name
            specs = [origin] if version == 7 else []
            same(f.load(factory.with_suffix('.json')),
                 l.factory_input(prefix, 599, specs, name=name, outputs=DESTINATIONS[version]),
                 'factory source does not open the original creator/frontier')
            unsigned, signed = f.lines(factory.with_suffix('.jsonl'))
            record = signed['response']
            same(unsigned['request'], {'messages': []}, 'unsigned fixture factory input')
            same({k: unsigned['response'][k] for k in ('effect', 'balance', 'spends', 'outputs')},
                 {k: record[k] for k in ('effect', 'balance', 'spends', 'outputs')}, 'signing changed proved occurrences')
            if version == 7:
                rebuilt = l.make_tx(version, 600, 0, record)
                messages = l.signer_messages(version, tx, txs[0], where)
                need(len(set(messages)) == 2, 'crossing SpendAuth and Binding are not distinct')
                anchor = reverse(row['spends'][0]['anchor']['wire'])
                same(dict(parent['historical']['maps']['saplingAnchors']).get(anchor), anchor,
                     'the historical anchor is not in the winning predecessor')
            else:
                coin, = spent
                same(coin, previous_output(txs[ordinal-1], ordinal-1, 600), 'typed prevout is not the previous authorized transaction output')
                rebuilt = old_authorizer(version, 600, coin, record)
                messages = [message(version, tx, coin)]
                wrong = coin | {'value': str(int(coin['value']) + 1)}
                need(message(version, tx, wrong) != messages[0], 'common digest did not commit to the original previous output')
            same((rebuilt, signed['request']), (tx, {'messages': messages}), 'original transaction and signer message receipt')
            same(factory.with_suffix('.stderr').read_bytes(), b'', 'unexpected fixture diagnostics')
            l.verify_openings(oracle, prefix, 599, row, specs, record, DESTINATIONS[version])
            bundle, _ = independent(dict(transaction=ordinal, original=tx.hex(), version=version,
                                        spent=spent, cut=where), winner)
            _, calls = sapling_calls(bundle)
            signatures = [call for call in calls if call['args']['kind'] == 'signature']
            same([x['args']['message'] for x in signatures], messages, 'independently derived signed original messages')
            need(all(call['accepted'] for call in signatures), 'original signature equation failed')
            same((len(bundle['spends']), len(bundle['outputs']), bundle['balance']),
                 (len(specs), 2, sum(s['value'] for s in specs) - sum(v for _, v in DESTINATIONS[version])),
                 'original proof inventory and balance')
            if version in (5, 6):
                parser = l.projection.v5_cases.parse_v5 if version == 5 else l.projection.v6_reference.parse_v6
                binding = parser(winner, start, stop)['sapling']['bindingSig']
                bounds = list(map(int, binding['location']))
                same(winner[slice(*bounds)].hex(), signatures[-1]['args']['signature'], 'original Binding signature physical span')
            else:
                bounds = list(map(int, f.sapling(winner, ordinal)['binding']['signature'][:2]))
                same(winner[slice(*bounds)].hex(), signatures[-1]['args']['signature'], 'original Binding signature physical span')
            auth[ordinal] = dict(site=dict(job=ordinal-1, ordinal=ordinal, version=version, span=[start, stop],
                                          sha256=sha(tx), bindingSpan=bounds), spent=spent, balance=bundle['balance'],
                anchor=bundle['anchor'], nullifiers=[s['nf']['wire'] for s in row['spends']], signatures=signatures,
                proofs=[dict(role=role, index=r['index'], span=r['proof']['span'], sha256=sha(bytes.fromhex(r['proof']['wire'])))
                        for role in ('spends', 'outputs') for r in row[role]])

        template = f.block_template(baseline, txs, before['history']['root'], where)
        same((winner[:108], winner[1487:]), (template[:108], template[1487:]), 'not the original mixed-source block commitment')
        traces = []
        reserve = before['nsmValueBalance']
        balance = before['saplingValueBalance']
        roots = dict(parent['historical']['maps']['saplingAnchors'])
        mmr, pools = l.HistoryFrontier(l.EPOCH), old_trees
        for height, raw in enumerate((winner, successor), 600):
            cb, reserve = continuation_coinbase(profile, reserve, height)
            same(f.transactions(raw)[0], cb, 'continuation economics and original fee-free coinbase')
            if height == 601:
                same(l.time_bits(raw), (l.time_bits(winner)[0] + 75, l.retarget(list(prefix.recent),
                    int(profile['consensus']['pow']['powLimit'], 16))), 'continuation has the wrong contextual header')
                rebuilt = l.candidate(winner, [cb], mmr.cache()['root'], l.cut(profile_hash, winner, 601, 600), raw[100:108])
                same((raw[:108], raw[1487:]), (rebuilt[:108], rebuilt[1487:]), 'continuation not built from the winning original')
            balance -= sum(r['balance'] for r in original_rows(raw, height))
            mmr, pools = l.modern_history(mmr, pools, raw, height, oracle)
            prefix.append(raw, height)
            l.same_tree(pools['sapling'], prefix.tree(oracle, height).observe())
            root_key = reverse(pools['sapling']['root'])
            roots[root_key] = root_key
            nfs = sorted(reverse(n) for n in prefix.nullifiers)
            traces.append(dict(pools=pools, height=height, balance=balance, reserve=reserve, anchors=sorted(roots.items()),
                               nullifiers=[[nf, nf] for nf in nfs], history={k: v for k, v in mmr.cache().items() if k != 'peaks'}))

    for tag, raw, row in zip((WINNER, NEXT), (winner, successor), f.lines(root / 'mining.jsonl'), strict=True):
        same((row['case'], row['exit'], row['stderr'], bytes.fromhex(row['stdout'].strip())),
             (tag, 0, '', raw[:1487]), 'real mining transcript did not produce the original header')
        same((row['argv'][0], bytes.fromhex(row['argv'][1])[:108], row['argv'][2:]),
             (issuers['miner']['path'], raw[:108], ['2']), 'original mining invocation changed')
        need(l.verify(raw[:1487], 200, 9) and int.from_bytes(l.header(raw), 'little') <= f.decode(l.time_bits(raw)[1]),
             'invalid original Equihash or target')
    return origin, auth, traces


def installed(state, expected):
    s = meta(state)
    maps = state['historical']['maps']
    same((s['height'], s['saplingValueBalance'], s['nsmValueBalance'], s['history'], l.projection._pool_trees(s)),
         (expected['height'], expected['balance'], expected['reserve'], expected['history'], expected['pools']),
         'installed source-specific tree/frontier, value, reserve or history')
    same((maps['saplingNullifiers'], sorted(map(tuple, maps['saplingAnchors']))),
         (expected['nullifiers'], expected['anchors']), 'installed full Sapling nullifier/anchor maps')
    return dict(height=s['height'], tip=s['tip'], work=s['chainWork'], state=c.state_pin(state),
                sapling={k: v for k, v in expected['pools']['sapling'].items() if k != 'frontier'},
                balance=s['saplingValueBalance'], orchardBalance=s['orchardValueBalance'],
                ironwoodBalance=s['ironwoodValueBalance'], reserve=s['nsmValueBalance'],
                anchors=len(expected['anchors']), nullifiers=len(expected['nullifiers']), history=s['history'])


def probe_argv(directory, role):
    return shlex.split((directory / ('relay-' + role)).read_text().splitlines()[1])


def _guard_argv(out, directory, role, flags, locations):
    if locations is None:
        command = probe_argv(out, role)[1:-3]
    else:
        same(set(locations), {'bins', 'python', 'source', 'output'}, 'guard launch roots')
        directory = launch_path(locations['output'])
        provider = _bin_paths(locations['bins'])['native' if role == 'historical' else role]
        script = launch_path(locations['source']) / 'tools/nu8_local_sapling_provider.py'
        command = [str(launch_path(locations['python'])), '-I', '-S', '-B', str(script), role, provider]
    return [*command, str(directory / 'guard-provider.jsonl'), '--refuse', *flags]


def guard(directory, source, bins=None):
    launch = f.load(directory / 'launch.json')
    same(c.source_seals(source), launch['sources'], 'guard sources changed')
    launch_directory = Path(launch['argv'][7]).parent
    locations = None
    if bins is not None:
        locations = dict(bins=bins, python=sys.executable, source=str(source), output=str(directory))
    else:
        same(launch_directory, directory, 'use --bins to run relocated guard controls')
    with (directory / 'guard-control.jsonl').open('xb') as tape:
        for role, (request, flags) in PROBES.items():
            argv = _guard_argv(directory, launch_directory, role, flags, locations)
            tool = 'native' if role == 'historical' else role
            same(argv[:6], [sys.executable, '-I', '-S', '-B', str(source / 'tools/nu8_local_sapling_provider.py'), role],
                 'use --bins to run guard controls from a different installation')
            same(f.seal(Path(argv[6])), launch['actors'][tool], 'guard provider changed')
            run = subprocess.run(argv, input=c.wire(request), capture_output=True, timeout=20)
            tape.write(c.wire(dict(role=role, argv=argv, request=request, status=run.returncode,
                                   stdout=run.stdout.hex(), stderr=run.stderr.hex(),
                                   **({'locations': locations} if locations else {}))))
            same((run.returncode, run.stdout, run.stderr), (86, b'', b''), 'guard did not refuse covered route')


def guard_readback(out, directory):
    historical, shielded = f.lines(out / 'guard-control.jsonl')
    locations = historical.get('locations')
    for (role, (request, flags)), record in zip(PROBES.items(), (historical, shielded), strict=True):
        argv = _guard_argv(out, directory, role, flags, locations)
        same(record, dict(role=role, request=request, argv=argv, status=86, stdout='', stderr='',
                          **({'locations': locations} if locations else {})),
             'guard control changed or returned a covered native verdict')
    same(list(f.lines(out / 'guard-provider.jsonl')), [
        {'provider': 'historical', 'mode': '--primitives'},
        {'provider': 'historical', 'command': 'execute', 'kinds': [6], 'blocked': True},
        {'provider': 'shielded', 'request': [{'pool': 'sapling'}], 'blocked': True}],
         'guard control did not reach both covered-call checks')
    return {'historical': 86, 'modern': 86}


def launch_readback(root, packet, source, prior, host):
    out = packet / host
    launch = f.load(out / 'launch.json')
    identity = HOSTS[host]
    same((launch['platform'], launch['arch']), identity, 'native host identity changed')
    same((launch['host'][0], launch['host'][4]), identity, 'foreign host uname')
    same(launch['inputs'], {n: f.seal(root / n) for n in STARTUP}, 'worker was not launched with retained original startup')
    same(launch['sources'], c.source_seals(source), 'changed runtime or provider sources')
    previous = launch['reusedLaunch']
    prior_providers = f.load(prior / host / 'providers.json')
    original = c.wire(previous)
    same(prior_providers['launches']['fork/launch.json'], dict(bytes=len(original), sha256=sha(original)),
         'foreign previously selected original worker launch')
    same((previous['platform'], previous['arch']), identity, 'foreign previously linked worker')
    same(launch['actors'], {k: v for k, v in previous['actors'].items() if k != 'acceptance'},
         'different worker or residual provider selected')
    previous_argv = previous['argv']
    argv = launch['argv']
    expected = previous_argv.copy()
    relocated = _bin_paths(launch['bins']) if 'bins' in launch else {}
    if relocated:
        for index, role in ((0, 'selection'), (5, 'sha'), (6, 'blake'), (8, 'pq')):
            expected[index] = relocated[role]
    same((len(argv), argv[:2], argv[5:7], argv[8:11], argv[-1]),
         (len(expected), expected[:2], expected[5:7], expected[8:11], expected[-1]),
         'changed selected worker flags, roles or binaries')
    same([Path(p).name for p in argv[2:5]], list(STARTUP), 'startup filenames changed')
    for role, tool, idx in [('historical', 'native', 7), ('shielded', 'shielded', 11)]:
        path = Path(argv[idx])
        same(path.name, 'relay-' + role, 'worker bypassed fail-on-call relay')
        cmd = probe_argv(out, role)
        provider = relocated[tool] if relocated else prior_providers['builds'][tool]['outputs'][tool]['path']
        same(cmd[2:], ['-I', '-S', '-B', str(Path(launch['cwd']) / 'tools/nu8_local_sapling_provider.py'),
             role, provider, str(path.parent / 'providers.jsonl'), '--refuse', '$@'], 'guard bypass or changed underlying provider')
        same(cmd[0], 'exec', 'relay did not exec the guard')
    same(f.load(out / 'exit.json'), {'exit': 0}, 'missing complete worker exit')
    same((packet / f'{host}.status').read_text(), '0\n', 'missing external timed process exit')
    return {k: launch[k] for k in ('host', 'actors')} | {'failOnCallControl': guard_readback(out, Path(argv[7]).parent)}


def read_host(root, out, auth, expected):
    requests, replies = (iter(f.lines(out / (n + '.jsonl'))) for n in ('requests', 'replies'))
    observed = []

    def exchange(request=None):
        if request is not None:
            same(next(requests), request, 'command used a foreign state, owner, original or budget')
        return next(replies)

    def authorize(attempt, raw, generation):
        resolution = attempt['resolution']
        rows = resolution['rows']
        same((resolution['grossFees'], resolution['balances'][2]),
             ('0', str(expected[0]['balance'])), 'actual same-attempt Sapling pool proposal')
        same(resolution['parent']['context']['parentId'], raw[4:36].hex(), 'foreign original resolver parent')
        jobs = []
        for ordinal, receipt in enumerate(attempt['localSapling'], 1):
            want = auth[ordinal]
            row = rows[ordinal]
            same((row['ordinal'], row['version'], row['spent']),
                 (str(ordinal), str(want['site']['version']), want['spent']), 'local authorization has foreign original previous outputs')
            same(receipt, dict(job=want['site']['job'], transaction=ordinal, version=want['site']['version'],
                               accepted=True, spends=len(want['nullifiers']), outputs=2, binding=True),
                 'actual ordered local Binding and proof receipt')
            jobs.append(receipt)
        observed.append(dict(generation=generation, receipts=jobs))

    result = schedule(root, exchange, authorize)
    same((next(requests, None), next(replies, None)), (None, None), 'unassociated commands or replies')
    same(len(observed), 3, 'mixed authorization was not checked, privately reapplied and freshly published')
    need(len({r['generation'] for r in observed}) == 3, 'owner reused for crossing Spend')
    crossing = installed(result['crossing'], expected[0])
    continuation = installed(result['installed']['state'], expected[1])
    continuation['progress'] = result['installed']['progress']
    same(result['installed']['issued'][-2][0] + 1, result['installed']['issued'][-1][0], 'installed continuation did not extend the crossing edge')
    light = projection(result['light'])
    stopped = projection(result['stopped']) | {'progress': result['stopped']['progress'],
        'privateCrossingAuthorization': True, 'consumedTicketStale': True}
    return dict(common=projection(result['common']), light=light, stopped=stopped, crossing=crossing,
                installed=continuation), observed


def check(root, packet, source):
    """Match original fork dependencies and replay both native-host observations (no actors needed)."""
    original = packet / 'inputs'
    evidence = root / 'evidence'
    prior = evidence / 'v7-local'
    if not prior.is_dir():
        prior = evidence / '04-v7-final'
    origin, auth, expected = read_inputs(original, prior / 'inputs' / 'fork')
    same((packet / 'issue.status').read_text(), '0\n', 'incomplete original fixture issuance')
    semantic = None
    hosts = {}
    for host in HOSTS:
        identity = launch_readback(original, packet, source, prior, host)
        lane, observed = read_host(original, packet / host, auth, expected)
        if semantic is not None:
            same(lane, semantic, 'complete deterministic native-host state projections disagree')
        semantic = lane
        providers = c.provider_checks(original, 'fork', packet / host)
        hosts[host] = identity | dict(providers=providers, crossingReceipts=observed)
    return dict(historicalCreator=origin, originalAuthorization=[auth[i] for i in sorted(auth)],
                pairedProjection=semantic, hosts=hosts)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action', choices=('run', 'read', 'guard'))
    ap.add_argument('root', type=lambda p: Path(p).resolve())
    ap.add_argument('packet', type=lambda p: Path(p).resolve())
    ap.add_argument('source', type=lambda p: Path(p).resolve())
    ap.add_argument('--prior', type=lambda p: Path(p).resolve())
    ap.add_argument('--bins', type=lambda p: str(Path(p).resolve(strict=True)),
                    help='use local copies of the selected executables for run or guard')
    ap.add_argument('--timeout', type=int, default=600)
    a = ap.parse_args()
    if a.action == 'run':
        if a.prior is None:
            ap.error('run requires the previous host selection launch directory')
        run(a.root, a.packet, a.source, a.prior, a.timeout, a.bins)
    elif a.action == 'guard':
        guard(a.packet, a.source, a.bins)
    else:
        if a.bins is not None:
            ap.error('read does not use executables')
        sys.stdout.buffer.write(c.wire(check(a.root, a.packet, a.source)))


if __name__ == '__main__':
    main()
