#!/usr/bin/env python3
"""Run/read the same §5 NU8 causal inputs on either supported host.

`run INPUTS OUTPUT --bins ...` is actual JSONL execution; `read INPUTS OUTPUT`
replays the command grammar against the recorded worker and provider streams.
The original receipts in INPUTS are *residual* where local mode was selected.
The comparison lane replaces no native proof or signature obligations.

From the selected source checkout, use the same staged input directory on both
hosts: python3 -B tools/nu8_local_sapling_cases.py run INPUTS OUTPUT --bins BIN
(or override individual actors, e.g. --acceptance and --selection). For
readback, pass the completed host packet as OUTPUT and use the read command.
"""
import argparse
from collections import Counter
from copy import deepcopy
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys

# Also support the repository's isolated-reader convention.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bonsai_session import Session
from nu8_reports import canonical_sha
import nu8_local_sapling_fixtures as f
from nu8_parallel_batch_publication import (ACTOR_NAMES, CAP, FINAL_STAGES, Group,
    LOCK, STATE_SEALS, check_attempt_identity, check_failure, check_group, seal, stream_sources, wire, work)
from report_transport import cause_schema
import nu8_sapling_lifecycle_issue as l
from nu8_sapling_lifecycle_read import build_history
from nu8_sapling_lifecycle_reference import frame, header, need, original_rows, same, sha
from nu8_sapling_lifecycle_worker import compare_native, meta, native_plan
from nu8_acceptance_projection import _pool_trees

ROOT = Path(__file__).resolve().parents[1]
MODES = {
    'serial': ('acceptance', 'local', []),
    'parallel': ('acceptance', 'local', ['--parallel', '2']),
    'conditional': ('acceptance', 'local', ['--parallel', '2', '--spend-batch', 'conditional', '2', '2', '4']),
    'audit': ('acceptance', 'local', ['--parallel', '2', '--spend-batch', 'audit', '1', '2', '2']),
    'native': ('acceptance', 'native', []),
    'comparison': ('acceptance', 'comparison', []),
    'fork': ('selection', 'local', []),
    'stop': ('acceptance', 'local', []),
}
FLAGS = {'local': ['--local-sapling'], 'comparison': ['--local-redjubjub'], 'native': []}
ASSOCIATION = {
    'swap-spend-proofs': ('spendProof', 0), 'swap-output-proofs': ('outputProof', 0),
    'wrong-anchor': ('spendProof', 0), 'swap-spend-signatures': ('spendSignature', 0),
}


def block(root, name):
    return (root / f'{name}.raw').read_bytes()


def state(response):
    return response['observed'] if 'observed' in response else response['state']


def tip(raw):
    return header(raw)[::-1].hex()


def state_pin(observed):
    return canonical_sha(observed)


def state_fields(observed, raw, height, before=None):
    s = meta(observed)
    same((s['tip'], s['height'], observed['nu8Activation']), (tip(raw), height, 600), 'original installed cut')
    if before is not None:
        parent = meta(before)
        same(raw[4:36][::-1].hex(), parent['tip'], 'issued successor used a foreign parent')
        same(int(s['chainWork']), int(parent['chainWork']) + work(raw), 'installed work arithmetic')
        rows = original_rows(raw, height)
        same(s['saplingValueBalance'], parent['saplingValueBalance'] - sum(r['balance'] for r in rows),
             'same-original installed Sapling balance')
        same(s['saplingLeafCount'], parent['saplingLeafCount'] + sum(len(r['outputs']) for r in rows),
             'all original Sapling Output commitments appended')
        expected = deepcopy(before['historical']['maps']['saplingNullifiers'])
        expected += [[n, n] for r in rows for p in r['spends'] for n in [bytes.fromhex(p['nf']['wire'])[::-1].hex()]]
        same(observed['historical']['maps']['saplingNullifiers'], sorted(expected), 'original complete nullifier set')
        same(s['history']['leafCount'], height - 599, 'activation history reset/advance')
    return s


def ancestry(history, expected, raw, name):
    """The known test openings bind each creator to original bytes, not a local extraction claim."""
    row = expected[name]
    actual = original_rows(raw, row['height'])[1]
    same(actual, row['spans'], f'{name}: exact physical Sapling occurrences')
    openings = [row['opening']] if name == l.HISTORICAL else row['opening']['spends']
    answer = []
    for spec, witness in zip(row['old'], openings, strict=True):
        if spec.get('zero'):
            index = witness['index']
        else:
            creator = history.select(spec['position'], spec)
            need(spec['position'] < history.cuts[row['anchorCut']] and spec['height'] < row['height'],
                 'selected creator was not in the original anchor history')
            same(witness['opening']['cmu'], creator['cmu']['wire'], 'selected original creator commitment')
            index = 0 if name == l.HISTORICAL else witness['index']
        if not spec.get('zero'):
            same(witness['position'], spec['position'], 'input witness uses a foreign leaf position')
        same(witness['opening']['value'], spec['value'], 'known fixture opening value')
        same(l.opening(witness['opening'], spec['seed'], witness['position']), actual['spends'][index]['nf']['wire'],
             'known fixture nullifier from selected indexed creator')
        answer.append({k: spec[k] for k in ('height', 'ordinal', 'format', 'index', 'position', 'value') if k in spec})
    return answer


def attempt(trace, raw, height, owner, mode, *, schema, session, status='ok', reason='',
            failure_site=None, pool=None):
    # These are observed publication and authorization gates, not an execute-only helper.
    same(trace['status'], status, 'candidate attempt status')
    fingerprint = sha(raw)
    scope = trace.get('scope')
    block_id = tip(raw) if scope is not None or (schema and status == 'ok' and height >= 600) else None
    if schema:
        check_attempt_identity(trace, fingerprint, session, phase='historical' if height < 600 else 'modern',
                               block=block_id if status == 'ok' and height >= 600 else None)
    same((trace['height'], trace['parent'], trace['generation']), (height, raw[4:36][::-1].hex(), owner), 'original attempt context')
    if scope is not None:
        same((scope['block'], scope['fingerprint'], scope['generation']), (block_id, fingerprint, owner), 'original attempt bytes')
    else:
        same(trace.get('earlySource', trace.get('raw')), fingerprint, 'early original attempt bytes')
    if 'stages' not in trace:
        need(height < 600, 'missing modern stages')
        same(trace['saplingProofMode'], 'local-sapling', 'historical recheck used a different authorization mode')
        if not schema or status == 'ok':
            check_failure(trace, reason, None, 'historical Sapling attempt', schema=schema)
        return {'height': height, 'source': fingerprint, 'status': status}
    if status == 'ok':
        same(trace['stages'], FINAL_STAGES, 'complete modern candidate barriers')
    elif failure_site is not None:
        same(trace['stages'], FINAL_STAGES[:3], 'local refusal did not precede construction')
        same((trace['sapling'], trace['action']), ([], []), 'failed local gate constructed trees')
    original = original_rows(raw, height)
    targets = [r for r in original if r['spends'] or r['outputs']]
    if failure_site is not None:
        role, index = failure_site
        code = {'binding': 'local-sapling-binding', 'spendProof': 'local-sapling-spend-proof',
                'outputProof': 'local-sapling-output-proof', 'spendSignature': 'local-sapling-spend'}[role]
        check_failure(trace, reason, code, 'local Sapling rejection', schema=schema,
                      tx=targets[-1]['ordinal'], item=index)
    elif pool is not None:
        check_failure(trace, reason, 'duplicate nullifier', 'Sapling inventory refusal', schema=schema, pool=pool)
    elif status == 'operational':
        check_failure(trace, reason, 'spend-auth-lifetime', 'SpendAuth lifetime', schema=schema, category='quota')
    else:
        same(status, 'ok', 'unclassified Sapling attempt status')
        check_failure(trace, reason, None, 'successful Sapling attempt', schema=schema)
    native = [p for p in trace.get('shielded', []) if p['request']['pool'] == 'sapling']
    if mode == 'local':
        same(trace['saplingProofMode'], 'local-sapling', 'attempt used selected Sapling mode')
        same(native, [], 'covered native calls leaked into local attempt')
        rows = trace['localSapling']
        if status == 'ok':
            same([(r['transaction'], r['version'], r['spends'], r['outputs'], r['binding'], r['accepted']) for r in rows],
                 [(r['ordinal'], int(r['format'][1]), len(r['spends']), len(r['outputs']), True, True) for r in targets],
                 'complete ordered local Sapling authorization')
        if failure_site is not None:
            row = rows[-1]
            same((row['accepted'], row['transaction'], row['role'], row.get('index')),
                 (False, targets[-1]['ordinal'], *failure_site), 'intended local rejection site')
    else:
        need('localSapling' not in trace, 'native/comparison collapsed into local-only')
        if status == 'ok':
            same(len(native), len(targets), 'native mode did not consume full Sapling jobs')
            for p, r in zip(native, targets, strict=True):
                q = p['request']
                same(int(q['scope']['ordinal']), r['ordinal'], 'native Sapling scope selected a different transaction')
                a, b = r['txSpan']
                scope = q['scope']
                same((int(scope['job']), scope['cut']['height'], scope['cut']['parentId'], scope['cut']['profile']),
                     (owner, str(height), raw[4:36].hex(), trace['profile']), 'native Sapling candidate owner')
                if r['format'] == 'v7':
                    same((scope['source'], scope['key']), ([str(a), str(b)], ['2', '0']), 'V7 Sapling source and key')
                else:
                    same((scope['start'], scope['stop'], scope['source'], scope['fingerprint']),
                         (a, b, raw[a:b].hex(), bytes.fromhex(sha(raw))[::-1].hex()),
                         'old Sapling physical transaction bytes and wire fingerprint')
                if mode == 'comparison':
                    occurrence = scope['owner']
                    same((occurrence['original'], occurrence['transaction'], occurrence['version'], occurrence['generation'],
                          occurrence['fingerprint'], occurrence['block']),
                         (raw[a:b].hex(), r['ordinal'], int(r['format'][1]), owner, sha(raw), tip(raw)),
                         'signature comparison received a different exact original and scope')
                resolved = trace['resolution']['rows'][r['ordinal']]
                same((resolved['ordinal'], resolved['version']), (str(r['ordinal']), r['format'][1:]),
                     'native Sapling previous outputs belong to a different occurrence')
                plan, derived, _ = native_plan(raw, {'height': height, 'sourceSha256': sha(raw), 'spans': r},
                                               trace['profile'], spent=resolved['spent'])
                same(q['bundle'], plan['bundle'], 'native Sapling operands differ from the original occurrence')
                compare_native(q, p['response'], plan, derived)
                calls = p['response']['calls']
                same([(c['role'], c['index'], c['accepted']) for c in calls],
                     [item for i in range(len(r['spends'])) for item in (('spendProof', i, True), ('spendSignature', i, True))]
                     + [('outputProof', i, True) for i in range(len(r['outputs']))] + [('binding', None, True)],
                     'actual reached native Sapling proof and signature call inventory')
                compare = [o for o in trace.get('redjubjub', []) if o['transaction'] == r['ordinal']]
                if mode == 'comparison':
                    same([(o['role'], o['index'], o['key'], o['message'], o['signature'], o['native'], o['accepted']) for o in compare],
                         [(c['role'], c['index'], c['args']['key'], c['args']['message'], c['args']['signature'], True, True)
                          for c in calls if c['args']['kind'] == 'signature'], 'signature-only comparison over actual native jobs')
        rows = []
    return dict(height=height, source=fingerprint, status=status, reason=reason, stages=trace['stages'],
                sapling=rows, proofJobs=len(native), charges=trace.get('charges'),
                residual=[(p['request']['pool'], p['request'].get('skipSpendAuth', False),
                           [c['role'] for c in p['response'].get('residual', p['response']).get('calls', [])])
                          for p in trace.get('shielded', []) if p['request']['pool'] != 'sapling'])


def check_batch(after, before, trace, groups, mode):
    report = after['batch']
    old = before['batch']['rows']
    rows = report['rows']
    same(rows[:len(old)], old, 'charged attempts were removed or altered')
    same((report['mode'], report['attempts'], report['aggregateCalls'], report['pending'], report['individualCalls']),
         (mode, len(old) + len(groups), len(rows), 0, sum(len(r['individual'] or []) for r in rows)),
         'live charged attempts, audit calls and retired pending attempts')
    same(report['logicalCoefficientBytes'], sum(16 * r['prefix'] for r in rows), 'charged coefficient bytes')
    if trace is not None:
        for seq, (row, group) in enumerate(zip(rows[len(old):], groups, strict=True), len(old)):
            check_group(row, group, gen=trace['generation'], mode=mode, seq=seq, chunk=0, history=b'', label='same candidate Ironwood charged group')
    for a, b in zip(rows, rows[1:]):
        need(a['invocation'] < b['invocation'], 'new candidate reused the previous Ironwood batch invocation')
    keep = ('sequence', 'generation', 'mode', 'invocation', 'group', 'chunk', 'members',
            'prefix', 'randomBytes', 'aggregate', 'abort', 'loss', 'individual')
    return [dict((k, row[k]) for k in keep) for row in rows[len(old):]]


def acceptance(root, lane, exchange):
    mode = MODES[lane][1]
    expected = f.load(root / 'expected.json')
    previous = exchange()
    same((previous['status'], previous['phase'], previous['height'], previous['issued']),
         ('initialized', 'historical', 599, []), 'startup replay reached H599 from genesis')
    same(state_pin(state(previous)), STATE_SEALS[('legacy', 'root')], 'complete retained preactivation state')
    results = {'prefix': state_pin(state(previous))}
    history = None if lane in ('conditional', 'audit') else build_history(root)
    sibling_parent = None

    def step(name, *, status='ok', reason='', detach=0, height=None, site=None, pool=None, groups=(), label=None):
        nonlocal previous, history, sibling_parent
        raw = block(root, name)
        h = int(name[1:4]) if height is None else height
        request = dict(op='switch', session=previous['session'], generation=previous['generation'],
                       detach=previous['issued'][:detach], blocks=[frame(raw)])
        after = exchange(request)
        schema = cause_schema(after, cause_schema(previous, None))
        same((after['session'], after['status'], after['progress']),
             (previous['session'], status, int(status == 'ok')), name + ': acceptance verdict')
        tr, = after['attempts']
        if schema:
            same(after['cause'], tr.get('cause'), name + ': selected attempt cause')
        else:
            check_failure(after, reason, None, name, schema=schema)
        observed = attempt(tr, raw, h, previous['generation'], mode, schema=schema, session=previous['session'],
                           status=status, reason=reason, failure_site=site, pool=pool)
        if lane in ('conditional', 'audit'):
            observed['groups'] = check_batch(after, previous, tr, groups, lane)
            if groups:
                reached = [(pool, omitted, calls) for pool, omitted, calls in observed['residual'] if pool == 'ironwood']
                same(reached, [('ironwood', True, ['aggregateProof', 'binding'])],
                     'eligible Ironwood group did not use only its actual residual provider obligations')
                if status == 'ok':
                    same(after['assurance'][0]['mode'], lane, 'published assurance provenance')
        if status == 'ok':
            s = state_fields(state(after), raw, h, state(previous) if not detach else None)
            if ('legacy', name) in STATE_SEALS:
                same(state_pin(state(after)), STATE_SEALS[('legacy', name)], name + ': independently retained whole state')
            if history is not None:
                if name == l.HISTORICAL:
                    sibling_parent = deepcopy(history)
                elif name == l.SUFFIX:
                    history = sibling_parent
                    sibling_parent = None
                if name in expected and name != l.HEALTHY:
                    observed['creators'] = ancestry(history, expected, raw, name)
                history.append(raw, h)
                nfs = sorted(bytes.fromhex(nf)[::-1].hex() for nf in history.nullifiers)
                same(state(after)['historical']['maps']['saplingNullifiers'], [[nf, nf] for nf in nfs],
                     'published nullifiers do not match complete active original ancestry')
            if name in expected:
                e = expected[name]
                same((s['saplingValueBalance'], _pool_trees(s)['sapling'], s['nsmValueBalance'], s['history']),
                     (e['saplingBalance'], e['sapling'], e['reserve'], {k: v for k, v in e['mmr'].items() if k != 'peaks'}),
                     name + ': original Sapling and history bookkeeping')
        else:
            keep = ['observed', 'issued', 'height', 'phase'] + (['assurance'] if 'assurance' in after else [])
            same([after[k] for k in keep], [previous[k] for k in keep], 'failed candidate changed retained state/edges')
        observed['state'] = state_pin(state(after))
        results[label or name] = observed
        previous = after
        return after

    step('h600')
    if lane == 'conditional':
        step(f.BAD_BINDING, status='rejected', reason='local-sapling-binding', site=('binding', None), groups=(Group(),))
        step(f.COMPOSED, groups=(Group(),))
        step(f.COMPOSED, detach=1, status='operational', reason=CAP, label='spent-attempt-cap')
        return results
    if lane == 'audit':
        step(f.COMPOSED, groups=(Group(individuals=(True, True)),))
        return results
    step('h601')
    step('h602')
    step(l.HISTORICAL)
    step(l.SUFFIX, detach=1)
    if mode == 'local':
        for label, reason in f.MUTATIONS.items():
            step('h604-' + label, status='rejected', reason=reason, site=ASSOCIATION[label])
    step(l.FIRST)
    step(l.NEXT)
    step(l.REPEAT, status='rejected', pool='sapling',
         reason='Zcash.Experimental.NU8.ShieldedState.Inventory.Error.duplicate (Zcash.Experimental.NU8.ShieldedState.Pool.sapling)')
    step(l.HEALTHY)
    return results


def selection(root, exchange):
    base = f.load(root / 'baseline-states.json')
    previous = exchange()
    same((previous['status'], previous['height'], previous['phase'], previous['issued']),
         ('checked', 505, 'historical', []), 'fork replay through original common H505')
    common = previous
    candidates = {}
    result = {'common': state_pin(state(previous))}

    def send(op, status, *, observe=False, **fields):
        nonlocal previous
        before = previous
        previous = exchange(dict(op=op, owner=before['owner'], observe=observe, **fields))
        same(previous['status'], status, (op, fields.get('rank'), [(a.get('status'), a.get('reason')) for a in previous['attempts']]))
        same(previous['owner'][0], common['owner'][0], 'fork reused a different session')
        if status != 'published':
            same((previous['tip'], previous['height'], previous['work']), (before['tip'], before['height'], before['work']),
                 'uninstalled selector work changed the active branch')
        return previous

    def admit(name, raw, candidate, h, parent):
        pending = send('receive', 'pending', parent=parent, notice=frame(raw) | dict(receivedAt=candidate['receivedAt']))
        rank = pending['rank']
        generation = pending['owner'][1]
        ok = send('check', 'checked', rank=rank, block=candidate, budget=1)
        row, = ok['attempts']
        obs = attempt(row, raw, h, generation, 'local', schema=cause_schema(ok, None), session=ok['owner'][0])
        candidates[rank] = (name, raw, h, candidate['receivedAt'], obs)
        return rank

    def branch(family, modern):
        path = []
        parent = 0
        for h, envelope in enumerate(f.lines(root / f'{family}-residual.jsonl'), 506):
            old, = envelope['blocks']
            raw = bytes.fromhex(old['request']['sourceHex'])
            if family == 'light' and h == 599:
                early = block(root, f.PRE_V7)
                same(early[4:36], raw[4:36], 'same genuine H598 parent')
                same(f.transactions(early)[:-1], f.transactions(raw), 'V7 control replaced historical members')
                same(f.transactions(early)[-1], f.transactions(block(root.parent / 'legacy', f.COMPOSED))[-1],
                     'inactive V7 control did not retain the actual accepted Output-only transaction')
                n = send('receive', 'pending', parent=parent, notice=frame(early))
                refusal = send('check', 'blocked', rank=n['rank'], block=frame(early), budget=1, observe=True)
                tr, = refusal['attempts']
                result[f.PRE_V7] = attempt(tr, early, 599, n['owner'][1], 'local', schema=cause_schema(refusal, None),
                                           session=n['owner'][0], status='prepare')
                need(all(t['rank'] != n['rank'] for t in refusal['checked']), 'V7 admitted below activation')
            parent = admit(f'{family}{h}', raw, old, h, parent)
            path.append(parent)
        for h, name in enumerate(modern, 600):
            raw = block(root, name)
            parent = admit(name, raw, frame(raw), h, parent)
            path.append(parent)
        return path

    def plan(path):
        row = send('plan', 'checked', observe=True)
        ticket = row['ticket']
        same(ticket['rank'], path[-1], 'actual greatest eligible retained work')
        return ticket

    def publish(path, ticket, *, stop=False):
        generation = previous['owner'][1]
        before = previous
        budget = len(path) - int(stop)
        row = send('publish', 'blocked' if stop else 'published', observe=True, ticket=ticket['owner'], budget=budget)
        same(row['progress'], budget, 'fork private versus published progress')
        observed = []
        for i, (rank, tra) in enumerate(zip(path[:budget], row['attempts'], strict=True)):
            _, raw, h, clock, staged = candidates[rank]
            same(tra['receivedAt'], clock, 'fork recheck received time')
            seen = attempt(tra, raw, h, generation+i, 'local', schema=cause_schema(row, None), session=row['owner'][0])
            same(seen, staged, 'retained recheck used different actual semantics from the same declared original')
            observed.append(seen)
        if stop:
            same((row['state'], row['issued']), (before['state'], before['issued']), 'stopped replacement published something')
        else:
            same(row['issued'],
                 [[rank, row['owner'][0], generation+i, candidates[rank][3]] for i, rank in enumerate(path)],
                 'published issued spine from exact common ancestor')
            name, raw, h, _, _ = candidates[path[-1]]
            state_fields(state(row), raw, h)
            same(int(row['work']), int(common['work']) + sum(work(candidates[r][1]) for r in path), 'original cumulative chain work')
        return dict(state=state_pin(state(row)), observations=observed, progress=budget, height=row['height'], work=row['work'])

    send('policy', 'checked', limits=dict(anchor='research', retainedFrom=505, maxUndo=None))
    light = branch('light', ('live-h600', 'live-h601', 'live-h602'))
    result['light'] = publish(light, plan(light))
    first = state(previous)
    same(first, base[previous['tip']], 'original funded light branch state')
    heavy = branch('heavy', (f.HEAVY,))
    ticket = plan(heavy)
    same(ticket['cut'], 505, 'fork crossed activation at genuine common ancestor')
    inspected = send('inspect', 'checked', rank=heavy[-1], observe=True)['detail']
    result['stopped'] = publish(heavy, ticket, stop=True)
    stale = send('publish', 'stale', observe=True, ticket=ticket['owner'], budget=len(heavy))
    same((stale['attempts'], stale['progress'], state(stale)), ([], 0, first), 'stopped ticket later published')
    result['heavy'] = publish(heavy, plan(heavy))
    second = state(previous)
    same(second, inspected, 'reapply reproduced the independently checked retained contender')
    need(result['light']['height'] > result['heavy']['height'] and int(result['light']['work']) < int(result['heavy']['work']),
         'height and cumulative work did not disagree')
    heavy_raw = candidates[heavy[-1]][1]
    parent = base[heavy_raw[4:36][::-1].hex()]
    s = state_fields(second, heavy_raw, 600, parent)
    need(meta(first)['ironwoodValueBalance'] != s['ironwoodValueBalance'] and meta(first)['saplingRoot'] != s['saplingRoot'],
         'replacement did not change nonempty shielded state')
    return result


def history_inputs(inputs, domain, mode):
    name = 'replay' if domain == 'fork' else 'advance'
    folder = inputs / domain
    tape = folder / (name + ('-residual' if mode == 'local' else '') + '.jsonl')
    return folder, tape


def launch_inputs(inputs, lane):
    role, mode, _ = MODES[lane]
    root, tape = history_inputs(inputs, 'fork' if role == 'selection' else 'legacy', mode)
    return root, (root / 'profile.json', root / 'initialize.jsonl', tape)


def history_receipts(path):
    """Bind historical local observations to the original typed job inventory."""
    rows = {}
    tapes = ('advance',) if path.name == 'legacy' else ('replay', 'light', 'heavy')
    for name in tapes:
        for old, new in zip(f.lines(path / f'{name}.jsonl'), f.lines(path / f'{name}-residual.jsonl'), strict=True):
            same(new, f.residual(old), 'residual tape changed more than Sapling authorization')
            frame, = old['blocks']
            jobs = frame['finalize']['receipts']
            if jobs:
                key = (jobs[0]['job']['height'], jobs[0]['job']['blockHash'])
                expected = ([r['job'] for r in jobs if r['job']['kind'] != 6],
                            [r['job'] for r in jobs if r['job']['kind'] == 6])
                same(rows.setdefault(key, expected), expected, 'duplicate historical original with foreign job inventory')
    need(any(covered for _, covered in rows.values()), 'unexercised historical Sapling authorization')
    return rows


def provider_checks(root, lane, folder):
    _, mode, _ = MODES[lane]
    calls = Counter()
    exchanges = Counter()
    for r in f.lines(folder / 'providers.jsonl'):
        need(not r.get('blocked'), 'covered Sapling authorization reached fail-on-call backend')
        if r['provider'] == 'historical':
            calls[r.get('mode', r.get('command'))] += 1
            need(mode != 'local' or 6 not in r.get('kinds', []), 'historical Sapling batch bypassed fail-on-call')
        else:
            same(r['exit'], 0, 'real shielded provider failed')
            for q, a in zip(r['request'], r['response'], strict=True):
                if 'pool' in q:
                    same(a['request'], q, 'native shielded echo changed')
                    calls[q['pool']] += 1
                    exchanges[sha(wire([q, a]))] += 1
                else:
                    need('recovery' in q, 'unclassified shielded call')
                    calls[q['recovery']] += 1
    for reply in f.lines(folder / 'replies.jsonl'):
        for attempt_row in reply['attempts']:
            for observation in attempt_row.get('shielded', []):
                key = sha(wire([observation['request'], observation['response']]))
                need(exchanges[key] > 0, 'worker relied on a shielded reply not observed at the provider')
                exchanges[key] -= 1
    need(calls['--sapling-tree-lines'] > 0, 'residual Sapling tree provider was not exercised')
    need(calls['ironwood'] > 0, 'unrelated Ironwood native authorization was not exercised')
    if mode == 'local':
        same(calls['sapling'], 0, 'modern Sapling provider received a covered job')
        wanted = history_receipts(root)
        seen = set()
        for row in f.lines(folder / 'stderr.log'):
            if row.get('saplingProofMode') != 'local-sapling':
                continue
            same(row['finished'], True, 'historical local gate did not finish')
            jobs = row['receiptJobs']
            need(bool(jobs), 'missing historical residual jobs')
            owner = (row['height'], jobs[0]['blockHash'])
            residual, covered = wanted[owner]
            same(jobs, residual, 'historical residual jobs lost their original order/owner')
            same([v['job'] for v in row['localSapling']], covered, 'historical local gate changed original covered occurrences')
            seen.add(owner)
        same(seen, set(wanted), 'original historical cuts not checked in local mode')
    else:
        need(calls['sapling'] > 0, 'native/comparison mode did not call real Sapling backend')
    return dict(calls, coveredHistoricalJobs=0 if mode == 'local' else None,
                signatureComparisonOnly=mode == 'comparison')


def wrapper(source, directory, role, paths, local):
    path = directory / ('relay-' + role)
    command = [sys.executable, '-I', '-S', '-B', str(source / 'tools/nu8_local_sapling_provider.py'), role,
               str(paths['native' if role == 'historical' else role]), str(directory / 'providers.jsonl')]
    if local:
        command.append('--refuse')
    path.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n')
    path.chmod(0o755)
    return str(path)


def run_stop(inputs, out, source, worker, timeout):
    profile = inputs / 'legacy' / 'stopped-profile.json'
    out.mkdir()
    with (out / 'replies.jsonl').open('xb') as replies, (out / 'stderr.log').open('xb') as err:
        commands = []
        for h in (599, 600, 601):
            argv = [str(worker), '--deployment', str(profile), str(h)]
            run = subprocess.run(argv, cwd=source, stdout=subprocess.PIPE, stderr=err, timeout=timeout, check=True)
            replies.write(run.stdout)
            commands.append(dict(argv=argv, exit=run.returncode))
    f.save(out / 'launch.json', dict(commands=commands, actors={'acceptance': seal(worker)},
           sources=source_seals(source), inputs={profile.name: seal(profile)},
           platform=platform.system(), arch=platform.machine()))


def read_stop(inputs, out, source):
    profile = inputs / 'legacy' / 'stopped-profile.json'
    launch = f.load(out / 'launch.json')
    same(launch['inputs'], {profile.name: seal(profile)}, 'exclusive-stop profile bytes')
    same(launch['sources'], source_seals(source), 'exact producer/reader sources')
    result = {}
    for h, status, reason, cmd, row in zip((599, 600, 601), ('historical', 'modern', 'unsupported'),
            ('', '', 'successor'), launch['commands'], f.lines(out / 'replies.jsonl'), strict=True):
        same(cmd['argv'][1:2] + [Path(cmd['argv'][2]).name, cmd['argv'][3], cmd['exit']],
             ['--deployment', profile.name, str(h), 0], 'real deployment capability process')
        same(row, dict(status=status, reason=reason, activation=600, stop=601), 'exclusive-stop capability result')
        result[str(h)] = row
    return {'capability': result}


def run_lane(inputs, out, source, paths, lane, timeout):
    if lane == 'stop':
        return run_stop(inputs, out, source, paths['acceptance'], timeout)
    role, mode, options = MODES[lane]
    root, startup = launch_inputs(inputs, lane)
    out.mkdir()
    actors = {k: seal(p) for k, p in paths.items()}
    native = wrapper(source, out, 'historical', paths, mode == 'local')
    shielded = wrapper(source, out, 'shielded', paths, mode == 'local')
    overlay = ['--legacy-h600'] if role == 'acceptance' else []
    argv = [str(paths[role]), *options, *FLAGS[mode], *overlay,
            *map(str, startup), str(paths['sha']), str(paths['blake']),
            native, str(paths['pq']), actors['pq']['sha256'], seal(source / LOCK)['sha256'], shielded]
    if role == 'selection':
        argv.append('505')
    f.save(out / 'launch.json', dict(platform=platform.system(), arch=platform.machine(), argv=argv, actors=actors,
           sources=source_seals(source), inputs={p.name: seal(p) for p in startup}))
    with (out / 'requests.jsonl').open('xb') as sent, Session(
            argv, cwd=source, env=dict(os.environ, LEAN_NUM_THREADS='2'), timeout=None, step_timeout=timeout,
            stdout_path=out / 'replies.jsonl', stderr_path=out / 'stderr.log') as worker:
        def exchange(request=None):
            return worker.receive() if request is None else worker.exchange_json(request, capture=sent)

        if role == 'selection':
            selection(root, exchange)
        else:
            acceptance(root, lane, exchange)
        worker.finish()
    f.save(out / 'exit.json', {'exit': 0})


def source_seals(source):
    names = ('tools/nu8_local_sapling_cases.py', 'tools/nu8_local_sapling_provider.py',
             'tools/nu8_local_sapling_fixtures.py', 'lean/Zcash/Runtime/NU8Acceptance.lean',
             'lean/Zcash/Runtime/NU8Prefix.lean', 'lean/Zcash/Runtime/NU8Selection.lean',
             'lean/lean-toolchain', 'lean/lake-manifest.json', LOCK)
    names += stream_sources(source)
    return {n: seal(source / n) for n in names}


def read_lane(inputs, out, source, lane):
    if lane == 'stop':
        return read_stop(inputs, out, source)
    role, mode, _ = MODES[lane]
    root, startup = launch_inputs(inputs, lane)
    launch = f.load(out / 'launch.json')
    same(launch['inputs'], {p.name: seal(p) for p in startup}, 'exact replay input')
    same(launch['sources'], source_seals(source), 'exact producer/reader sources')
    same(f.load(out / 'exit.json'), {'exit': 0}, 'missing complete worker process exit')
    requests = iter(f.lines(out / 'requests.jsonl'))
    replies = iter(f.lines(out / 'replies.jsonl'))

    def exchange(request=None):
        if request is not None:
            same(next(requests), request, 'command used a foreign state, owner, bytes or budget')
        return next(replies)

    result = selection(root, exchange) if role == 'selection' else acceptance(root, lane, exchange)
    same((next(requests, None), next(replies, None)), (None, None), 'surplus unassociated worker commands or replies')
    return dict(result=result, providers=provider_checks(root, lane, out))


def check(root, packet, source=ROOT, lanes=tuple(MODES)):
    """Deterministic detached semantic readback, including actual charged attempts."""
    f.check_inputs(root)
    result = {lane: read_lane(root, packet / lane, source, lane) for lane in lanes}
    views = {name: result[name]['result'] for name in result if name not in ('fork', 'stop')}
    if {'serial', 'parallel'} <= views.keys():
        same(views['serial'], views['parallel'], 'serial/parallel changed reached semantics or complete state')
    if 'serial' in views:
        for name in ('native', 'comparison'):
            if name in views:
                same({n: r['state'] for n, r in views[name].items() if n != 'prefix'},
                     {n: views['serial'][n]['state'] for n in views[name] if n != 'prefix'}, 'same-byte reference whole states')
    if {'conditional', 'audit'} <= views.keys():
        same(views['conditional'][f.COMPOSED]['state'], views['audit'][f.COMPOSED]['state'], 'conditional/audit genuine state agreement')
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=('run', 'read'))
    p.add_argument('inputs', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--source', type=Path, default=ROOT)
    p.add_argument('--bins', type=Path, help='directory containing worker and native executables')
    p.add_argument('--lane', choices=MODES, action='append')
    p.add_argument('--timeout', type=int, default=240)
    for role, name in ACTOR_NAMES.items():
        p.add_argument('--' + role, type=Path, help='override path to ' + name)
    a = p.parse_args()
    inputs, out, source = (p.resolve() for p in (a.inputs, a.output, a.source))
    lanes = a.lane or tuple(MODES)
    if a.action == 'run':
        out.mkdir(exist_ok=True, parents=True)
        paths = {role: (getattr(a, role) or (a.bins / name if a.bins is not None else p.error('supply --bins or explicit actor paths'))).resolve(strict=True)
                 for role, name in ACTOR_NAMES.items() if role not in ('acceptance', 'selection') or any(MODES[n][0] == role for n in lanes)}
        for name in lanes:
            run_lane(inputs, out / name, source, paths, name, a.timeout)
    sys.stdout.buffer.write(wire(check(inputs, out, source, lanes)))


if __name__ == '__main__':
    main()
