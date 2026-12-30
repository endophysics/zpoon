#!/usr/bin/env python3
"""Focused full-local Action + Sapling worker check on retained NU8 fixtures.

Pass v7-local/inputs and v7-activation/inputs from the existing fixture packet.
Use --miner to produce the two H601 controls, or --controls to reuse them on
another host. --prepare-only requires only --inputs, --miner and --output.
"""
import argparse
from contextlib import ExitStack
from pathlib import Path
import os
import shlex
import signal
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import nu8_acceptance_projection as projection
import nu8_local_sapling_cases as sapling
import nu8_local_sapling_fixtures as fixtures
import nu8_local_sapling_supplement as crossing
from nu8_local_sapling_provider import covered_historical, covered_shielded
from nu8_parallel_batch_publication import ACTOR_NAMES, CAP, Group, H601_ACTIONS, LOCK, Pipe, STATE_SEALS, seal
import nu8_sapling_lifecycle_issue as lifecycle
from nu8_sapling_lifecycle_reference import frame, header, need, original_rows, reverse, same, sha, wire
from nu8_suffix_cases import _created
from nu8_header_provider import verify

ROOT = Path(__file__).resolve().parents[1]
MODES = ('--local-action-authorization', '--local-sapling')
COMPOSED = 'h601-sapling-ironwood'
CONTROLS = ('h601-bad-action-spend', 'h601-bad-action-proof')
CREATOR = (483, 1, 1, 21, 723380)
CREATOR_SHA = '4ba71642a752e2c3c44b3357c6a74e9d633a7a89c41422abcd03c11d4b66775d'
CREATOR_COMMITMENT = '021e2d68773cb031fa8eb492397fd718359bf5198098dabd719667172f53a33a'
SPENDER_NF = '6338ec31035e8ffd13eb06b06b6ee539ff33ef758f7486303b713590ce849f3b'


def block(root, name):
    return (root / f'{name}.raw').read_bytes()


def actions(raw):
    """Read exact nonempty Action occurrences and balance from original bytes."""
    for t in projection._parsed(raw)['occurrences']:
        a, b = t['span']
        ordinal, version = t['ordinal'], int(t['format'][1])
        if version == 7:
            source = dict(bytes=raw.hex(), start=str(a), limit=str(b))
            for p in projection._modern_pools(source):
                if p['status'] == 'projected' and p['type'] in ('3', '4'):
                    pool = 'orchard' if p['type'] == '3' else 'ironwood'
                    yield ordinal, version, pool, len(p['actions']), int(p['balance']), p
        elif version in (5, 6):
            tx = raw[a:b]
            old = (projection.v5_cases.parse_v5 if version == 5 else projection.v6_reference.parse_v6)(tx, 0, len(tx))
            for pool in ('orchard', 'ironwood') if version == 6 else ('orchard',):
                p = old[pool]
                if p['actions']:
                    yield ordinal, version, pool, len(p['actions']), p['valueBalance']['value'], p


def control_templates(legacy):
    raw, parent, donor = (block(legacy, n) for n in (COMPOSED, 'h600', 'h602'))
    (ordinal, version, pool, count, _, original), = actions(raw)
    same((ordinal, version, pool, count, original['enableSpends']), (3, 7, 'ironwood', 2, True), 'control target')
    (_, _, _, _, _, other), = actions(donor)
    cut = lifecycle.cut(sha((legacy / 'profile.json').read_bytes()), parent, 601, 600)
    h599 = lifecycle.previous_state(legacy / 'retained-h599.json')
    same(h599['tip'], parent[4:36][::-1].hex(), 'original H600 cut')
    roots = tuple(bytes.fromhex(t['root']) for t in projection._pool_trees(h599).values())
    leaf = lifecycle.HistorySource(header(parent), parent[100:108], (0, 0, 0), (0, 0)).leaf(600, roots, lifecycle.EPOCH)
    history = lifecycle.HistoryFrontier(lifecycle.EPOCH).append(leaf).cache()['root']
    txs = fixtures.transactions(raw)
    same(fixtures.block_template(raw, txs, history, cut), raw, 'original H601 commitments')
    # Tx 3 spends the original output of Tx 2. Verify the true per-site messages
    # independently for all three variants before supplying them to the worker.
    coin = _created(txs[2], lifecycle.BRANCH, 601, 2, 0)

    def plan(tx):
        answer, = lifecycle.inventory(lifecycle.auth_request([tx], cut, coin), 0)
        return answer

    base = plan(txs[ordinal])
    messages = [row['args']['message'] for row in base['calls'] if row['args']['kind'] == 'signature']
    same(messages[:2], [r[2] for r in H601_ACTIONS], 'exact original per-site messages')
    need(len(set(messages)) == len(messages) == 3, 'indistinguishable signature sites')
    for name in CONTROLS:
        changed = bytearray(raw)
        if name == CONTROLS[0]:
            fixtures.swap(changed, [s['signature'] for s in original['signatures']])
        else:
            # Both transcripts are genuine; the donor verifies different rows.
            fixtures.change(changed, original['proof'], bytes.fromhex(other['proof'][2]))
        sibling = fixtures.transactions(bytes(changed))
        changed_plan = plan(sibling[ordinal])
        expected = [r['args'].copy() for r in base['calls']]
        if name == CONTROLS[0]:
            expected[1]['signature'], expected[2]['signature'] = expected[2]['signature'], expected[1]['signature']
        else:
            expected[0]['proof'] = other['proof'][2]
        same([r['args'] for r in changed_plan['calls']], expected, 'control changed unrelated proof or signature inputs')
        template = fixtures.block_template(raw, sibling, history, cut)
        same(template[36:68], raw[36:68], 'control changed effects root')
        need(template[68:100] != raw[68:100], 'control did not change authorization commitment')
        yield f'{name}.raw', template


def prepare_controls(legacy, out, miner):
    out.mkdir()
    args = argparse.Namespace(out=out, miner=miner)
    fixtures.siblings(args, list(control_templates(legacy)))


def control_blocks(legacy, controls):
    result = {}
    for name, template in control_templates(legacy):
        raw = (controls / name).read_bytes()
        same((raw[:108], raw[1487:]), (template[:108], template[1487:]), f'{name}: exact control sibling')
        target = fixtures.decode(int.from_bytes(raw[104:108], 'little'))
        need(verify(raw[:1487], 200, 9) and int.from_bytes(header(raw), 'little') <= target,
             f'{name}: invalid mined header')
        result[Path(name).stem] = raw
    return result


def residual(candidate, activation):
    finalized = candidate['finalize']
    previous = finalized['receipts']
    receipts = [row for row in previous if not covered_historical(row['job'], True, activation)]
    return candidate | {'finalize': finalized | {'receipts': receipts}}


def prefix(root, tape, out, height):
    activation = fixtures.load(root / 'profile.json')['consensus']['activations']['nu6_3']
    covered = []
    position = 0
    creator_found = False
    i = 0
    with out.open('xb') as stream:
        for i, row in enumerate(fixtures.lines(root / tape), 1):
            candidate, = row['blocks']
            original_jobs = [r['job'] for r in candidate['finalize']['receipts']]
            if height == 599 and i <= CREATOR[0] and any(j['kind'] == 11 for j in original_jobs):
                original = bytes.fromhex(candidate['request']['sourceHex'])
                for tx, version, pool, count, _, site in actions(original):
                    if pool != 'orchard':
                        continue
                    if (i, tx) == CREATOR[:2]:
                        action_index = CREATOR[2]
                        same((sha(original), version, position + action_index, site['actions'][action_index]['cmx']['wireHex']),
                             (CREATOR_SHA, 6, CREATOR[3], CREATOR_COMMITMENT), 'original indexed Orchard creator')
                        creator_found = True
                    position += count
            covered.extend(job for job in original_jobs if covered_historical(job, False, activation))
            stream.write(wire(row | {'blocks': [residual(candidate, activation)]}))
    same(i, height, 'prefix height')
    need(covered, 'prefix has no original covered authorization jobs')
    if height == 599:
        need(creator_found and any(j['kind'] == 11 and (j['height'], j['txIndex']) == CREATOR[:2] for j in covered),
             'covered creator was not an original historical verification job')
    return activation, covered


def action_rows(attempt, raw, mode):
    same(attempt['actionAuthorizationMode'], MODES[0][2:], 'selected Action authorization')
    actual = attempt['localAction']
    inventory = [job[:4] for job in actions(raw)]
    sapling_sites = [(r['ordinal'], int(r['format'][1]), 'sapling', len(r['spends']))
                     for r in original_rows(raw, attempt['height']) if r['spends'] or r['outputs']]
    order = {'sapling': 0, 'orchard': 1, 'ironwood': 2}
    jobs = sorted(inventory + sapling_sites, key=lambda job: (job[0], order[job[2]]))
    same([(r['job'], r['transaction'], r['version'], r['pool'], r['spends']) for r in actual],
         [(i, *job) for i, job in enumerate(jobs) if job[2] != 'sapling'], 'ordered, exhaustive local Action inventory')
    for row in actual:
        same((row['accepted'], row['proof'], row['binding'], row['spendAuth'], row['individualChecks']),
             (True, True, True, mode, 0 if mode == 'conditional' else row['spends']),
             'actual local proof, Binding, and SpendAuth assurance')
    return actual


def scope(attempt, raw, height, owner, session, status, reason=''):
    same((attempt['generation'], attempt['height'], attempt['parent'], attempt['status'], attempt.get('reason', '')),
         (owner, height, reverse(raw[4:36].hex()), status, reason), 'exact reached attempt')
    original = attempt['scope']
    same((original['session'], original['generation'], original['block'], original['fingerprint']),
         (session, owner, sapling.tip(raw), sha(raw)), 'same live source')
    need(not any(covered_shielded(q['request'], True, True) for q in attempt.get('shielded', [])),
         'native shielded authorization entered a local attempt')


def installed_actions(before, after, raw):
    effects, _ = projection._note_effects(projection._parsed(raw))
    old, new = sapling.meta(before), sapling.meta(after)
    for pool in ('orchard', 'ironwood'):
        inventory = [job for job in actions(raw) if job[2] == pool]
        delta = sum(job[4] for job in inventory)
        commitments = effects[pool]['leaves']
        same((new[pool + 'ValueBalance'], new[pool + 'LeafCount']),
             (old[pool + 'ValueBalance'] - delta, old[pool + 'LeafCount'] + len(commitments)),
             'actual installed Action balance and commitment count')
        prior = dict(before['historical']['maps'][pool + 'Nullifiers'])
        added = {reverse(n): reverse(n) for n in effects[pool]['nullifiers']}
        need(not (prior.keys() & added.keys()), 'original nullifier is not fresh at the owning parent')
        same(dict(after['historical']['maps'][pool + 'Nullifiers']), prior | added,
             'actual installed original nullifier namespace')


def acceptance(legacy, controls, exchange):
    current = exchange()
    same((current['status'], current['height'], current['phase'], current['issued']),
         ('initialized', 599, 'historical', []), 'original activation predecessor')
    same(sapling.state_pin(current['observed']), STATE_SEALS[('legacy', 'root')], 'original whole prefix state')
    session = current['session']

    def retained(row):
        return [row[k] for k in ('observed', 'issued', 'height', 'phase', 'assurance')]

    def mode(name):
        nonlocal current
        before = current
        current = exchange(dict(op='batchMode', session=session, generation=before['generation'], mode=name))
        same((current['status'], current['progress'], retained(current)), ('ok', 0, retained(before)), 'mode change installed an edge')
        sapling.check_batch(current, before, None, (), 'serial' if name == 'individual' else name)

    def step(raw, height, *, batch_mode='serial', spend='individual', status='ok', reason='',
             role=None, index=None, group=None, replace=False):
        nonlocal current
        before = current
        current = exchange(dict(op='switch', session=session, generation=before['generation'],
                                detach=before['issued'][:int(replace)], blocks=[frame(raw)]))
        same((current['session'], current['status'], current['reason'], current['progress']),
             (session, status, reason, int(status == 'ok')), 'worker response')
        attempt, = current['attempts']
        scope(attempt, raw, height, before['generation'], session, status, reason)
        sapling.check_batch(current, before, attempt, (group,) if group is not None else (), batch_mode)
        if status != 'ok':
            same(retained(current), retained(before), 'failed candidate changed retained state/edges')
            same((attempt['action'], attempt['sapling']), ([], []), 'failed Action gate constructed trees')
            row, = attempt['localAction']
            same((attempt['actionAuthorizationMode'], row['job'], row['transaction'], row['version'], row['pool'],
                  row['accepted'], row['role'], row.get('index')),
                 (MODES[0][2:], 0, 3, 7, 'ironwood', False, role, index), 'distinguishing local Action rejection')
        else:
            sapling.attempt(attempt, raw, height, before['generation'], 'local')
            action_rows(attempt, raw, spend)
            sapling.state_fields(current['observed'], raw, height, None if replace else before['observed'])
            if not replace:
                installed_actions(before['observed'], current['observed'], raw)
            edge = current['assurance'][0]
            same((edge['generation'], edge['parent'], edge['mode'], len(edge['tickets'])),
                 (before['generation'], attempt['parent'], spend, int(spend == 'conditional')), 'installed assurance')

    # One replay and one owner for all modes. Start at the true activation
    # edge and use mined siblings to distinguish the reached failure sites.
    mode('individual')
    step(block(legacy, 'h600'), 600)
    step(controls[CONTROLS[0]], 601, status='rejected', reason='local-action-spend', role='spendAuth', index=0)
    mode('audit')
    mixed = block(legacy, COMPOSED)
    step(mixed, 601, batch_mode='audit', spend='audit', group=Group(individuals=(True, True)))
    audit = current['observed']
    mode('conditional')
    step(controls[CONTROLS[0]], 601, replace=True, batch_mode='conditional', status='rejected',
         reason='Ironwood SpendAuth Action 3:0', role='spendAuthOwner',
         group=Group(aggregate=False, individuals=(False, False)))
    step(controls[CONTROLS[1]], 601, replace=True, batch_mode='conditional', status='rejected',
         reason='local-action-proof', role='proof', group=Group())
    step(mixed, 601, replace=True, batch_mode='conditional', spend='conditional', group=Group())
    same(current['observed'], audit, 'same original published different consensus state by batch policy')
    step(mixed, 601, replace=True, batch_mode='conditional', status='operational', reason=CAP, role='spendAuthOwner')
    conditional_edge = current['assurance'][0]
    mode('individual')
    same(current['assurance'][0], conditional_edge, 'mode change relabelled retained assurance')
    step(block(legacy, 'h601'), 601, replace=True)
    same(sapling.state_pin(current['observed']), STATE_SEALS[('legacy', 'h601')], 'exact original continuation')
    h602 = block(legacy, 'h602')
    (_, _, _, _, _, coinbase_action), = actions(h602)
    same(coinbase_action['enableSpends'], False, 'disabled-spend coinbase control')
    step(h602, 602)
    parent = current['observed']
    raw = block(legacy, 'h603-v7')
    step(raw, 603)
    (_, version, pool, _, balance, spender), = actions(raw)
    same((version, pool, balance, spender['actions'][1][1][1][2]),
         (7, 'orchard', CREATOR[-1], SPENDER_NF), 'genuine positive Action spend across activation')
    anchor = reverse(spender['anchor'][2])
    same(dict(parent['historical']['maps']['orchardAnchors']).get(anchor), anchor, 'branch-local historical Orchard anchor')
    need(CREATOR[3] < sapling.meta(parent)['orchardLeafCount'], 'historical creator position absent at spend')
    same((current['batch']['attempts'], current['batch']['individualCalls']), (4, 4), 'lifetime charges survived failures and policy changes')
    return {'tip': sapling.tip(raw), 'orchardAnchor': anchor, 'historicalCreator': CREATOR,
            'nullifier': SPENDER_NF, 'chargedAttempts': 4}


def selection(root, activation, exchange):
    current = exchange()
    same((current['status'], current['height'], current['phase'], current['issued']),
         ('checked', 505, 'historical', []), 'original common H505')
    session = current['owner'][0]
    base = fixtures.load(root / 'baseline-states.json')
    common_work = int(current['work'])
    candidates = {}

    def send(op, status='checked', *, observe=False, **fields):
        nonlocal current
        before = current
        current = exchange(dict(op=op, owner=before['owner'], observe=observe, **fields))
        same((current['status'], current['owner'][0]), (status, session),
             (op, fields.get('rank'), [a.get('reason') for a in current['attempts'][-1:]]))
        if status != 'published':
            same([current[k] for k in ('tip', 'height', 'work', 'phase')],
                 [before[k] for k in ('tip', 'height', 'work', 'phase')], 'private selector changed installed cut')
        return current

    def check_attempt(tr, raw, height, generation, clock):
        same(tr['receivedAt'], clock, 'recheck used a different notice clock')
        if height < 600:
            same((tr['session'], tr['generation'], tr['height'], tr['parent'], tr['raw'], tr['status'],
                  tr['saplingProofMode'], tr['ironwoodProofMode']),
                 (session, generation, height, reverse(raw[4:36].hex()), sha(raw), 'ok', 'local-sapling', MODES[0][2:]),
                 'historical replacement used a different source or mode')
        else:
            scope(tr, raw, height, generation, session, 'ok')
            action_rows(tr, raw, 'individual')
            sapling.attempt(tr, raw, height, generation, 'local')
            if raw == winner:
                same([(s['transaction'], s['version'], s['spends'], s['outputs']) for s in tr['localSapling']],
                     [(1, 7, 1, 2), (2, 5, 0, 2), (3, 6, 0, 2)], 'mixed activation Sapling authorization')

    def admit(raw, height, parent, candidate):
        clock = candidate['receivedAt']
        notice = frame(raw) | {'receivedAt': clock}
        pending = send('receive', 'pending', parent=parent, notice=notice)
        rank = pending['rank']
        generation = pending['owner'][1]
        checked = send('check', rank=rank, block=candidate, budget=1)
        tr, = checked['attempts']
        check_attempt(tr, raw, height, generation, clock)
        candidates[rank] = (raw, height, clock)
        return rank

    def branch(family, modern):
        path = [0]
        for height, row in enumerate(fixtures.lines(root / f'{family}.jsonl'), 506):
            candidate, = row['blocks']
            raw = bytes.fromhex(candidate['request']['sourceHex'])
            path.append(admit(raw, height, path[-1], residual(candidate, activation)))
        same(height, 599, 'original historic fork interval')
        for height, raw in enumerate(modern, 600):
            path.append(admit(raw, height, path[-1], frame(raw)))
        return path[1:]

    def publish(path, *, interrupt=False):
        ticket = send('plan')['ticket']
        same((ticket['rank'], ticket['cut'], ticket['length'], ticket['modern']),
             (path[-1], 505, 0, True), 'greatest-work crossing ticket')
        generation = current['owner'][1]
        budget = len(path) - int(interrupt)
        row = send('publish', 'blocked' if interrupt else 'published', observe=True, ticket=ticket['owner'], budget=budget)
        same(row['progress'], budget, 'private versus published progress')
        for i, (tr, rank) in enumerate(zip(row['attempts'], path[:budget], strict=True)):
            check_attempt(tr, *candidates[rank][:2], generation+i, candidates[rank][2])
        if interrupt:
            return row, ticket
        same(row['issued'], [[rank, session, generation+i, candidates[rank][2]] for i, rank in enumerate(path)],
             'fresh retained publication of the exact chronological spine')
        same(int(row['work']), common_work + sum(sapling.work(candidates[r][0]) for r in path), 'original accumulated work')
        sapling.state_fields(row['state'], *candidates[path[-1]][:2])
        return row

    winner = block(root, crossing.WINNER)
    send('policy', limits=dict(anchor='research', retainedFrom=505, maxUndo=None))
    light = branch('light', [block(root, f'live-h{h}') for h in range(600, 603)])
    first = publish(light)
    same(first['state'], base[first['tip']], 'original funded light branch state')
    heavy = branch('heavy', [winner, block(root, crossing.NEXT)])
    h600 = send('inspect', rank=heavy[-2])['detail']
    h601 = send('inspect', rank=heavy[-1])['detail']
    stopped, stale = publish(heavy, interrupt=True)
    same((stopped['state'], stopped['issued']), (first['state'], first['issued']), 'partial replacement installed consensus state')
    stale = send('publish', 'stale', observe=True, ticket=stale['owner'], budget=len(heavy))
    same((stale['attempts'], stale['progress'], stale['state'], stale['issued']), ([], 0, first['state'], first['issued']),
         'retired ticket reentered validation')
    installed = publish(heavy)
    same(installed['state'], h601, 'fresh publication differs from checked contender')
    need(first['height'] > installed['height'] and int(first['work']) < int(installed['work']),
         'replacement did not select greater cumulative work over height')
    before = base[reverse(winner[4:36].hex())]
    sibling = block(root, 'live-h600')
    need(sapling.tip(winner) != sapling.tip(sibling) and winner[4:36] != sibling[4:36],
         'fixture did not cross on distinct same-height branches')
    crossed = sapling.state_fields(h600, winner, 600, before)
    sapling.state_fields(h601, block(root, crossing.NEXT), 601, h600)
    old = sapling.meta(first['state'])
    need(old['saplingRoot'] != crossed['saplingRoot'] and old['ironwoodValueBalance'] != crossed['ironwoodValueBalance'],
         'cross-activation replacement did not change installed shielded state')
    return {'lightTip': first['tip'], 'replacementTip': installed['tip'], 'crossingTip': sapling.tip(winner)}


def guarded_launch(out, role, paths, activation):
    executable = paths['native' if role == 'historical' else role]
    wrapper = out / ('relay-' + role)
    command = [sys.executable, '-I', '-S', '-B', str(ROOT / 'tools/nu8_local_sapling_provider.py'),
               role, str(executable), str(out / 'providers.jsonl'), '--refuse', '--action-activation', str(activation)]
    wrapper.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n')
    wrapper.chmod(0o755)
    return wrapper


def provider_checks(out, activation, covered):
    residual_calls = set()
    for row in fixtures.lines(out / 'providers.jsonl'):
        need(not row.get('blocked'), 'covered authorization reached guarded provider')
        if row['provider'] == 'historical':
            residual_calls.add(row.get('mode'))
        else:
            same(row['exit'], 0, 'unrelated shielded provider failed')
            for q in row['request']:
                need(not covered_shielded(q, True, True), 'native authorization left the local worker')
                residual_calls.add(q.get('recovery'))
    need({'--sapling-tree-lines', '--note-tree-lines'} <= residual_calls, 'independent tree providers were not exercised')
    need('ironwood-v3' in residual_calls, 'independent Ironwood recovery was not exercised')
    # Historical execution can consume a replay receipt rather than spawn a
    # primitive process. Verify the actual installed trace at covered sites too.
    expected = {wire(job) for job in covered}
    reached = set()
    for row in fixtures.lines(out / 'stderr.log'):
        if row.get('ironwoodProofMode') != MODES[0][2:]:
            continue
        same(row['finished'], True, 'historical local gate did not finish')
        for job in row['receiptJobs']:
            need(not covered_historical(job, True, activation),
                 'historical authorization reappeared as a native verdict')
        for site in row['localAction']:
            job = site['job']
            same((site['revision'], site['signaturePolicy']), ('PostNu6_3', 'local-redpallas'),
                 'historical Action evidence was not full local')
            reached.add(wire(job))
    same(reached, expected, 'startup/retained historical authorization evidence')


def run_worker(out, role, paths, fixture, tape, timeout, schedule):
    out.mkdir()
    accept = role == 'acceptance'
    activation, covered = prefix(fixture, tape, out / 'prefix.jsonl', 599 if accept else 505)
    native = guarded_launch(out, 'historical', paths, activation)
    shielded = guarded_launch(out, 'shielded', paths, activation)
    options = ['--parallel', '2', '--spend-batch', 'audit', '4', '2', '2'] if accept else []
    argv = [str(paths[role]), *options, *MODES, *(['--legacy-h600'] if accept else []),
            str(fixture / 'profile.json'), str(fixture / 'initialize.jsonl'), str(out / 'prefix.jsonl'),
            str(paths['sha']), str(paths['blake']), str(native), str(paths['pq']), seal(paths['pq'])['sha256'],
            seal(ROOT / LOCK)['sha256'], str(shielded), *([] if accept else ['505'])]
    fixtures.save(out / 'launch.json', {'argv': argv})
    with ExitStack() as stack:
        requests = stack.enter_context((out / 'requests.jsonl').open('xb'))
        replies = stack.enter_context((out / 'replies.jsonl').open('xb'))
        err = stack.enter_context((out / 'stderr.log').open('xb'))
        process = subprocess.Popen(argv, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=err, start_new_session=True, env=dict(os.environ, LEAN_NUM_THREADS='2'))
        try:
            pipe = Pipe(process, replies, timeout)

            def exchange(request=None):
                if request is not None:
                    raw = wire(request)
                    requests.write(raw)
                    requests.flush()
                    process.stdin.write(raw)
                    process.stdin.flush()
                return pipe.read()

            result = schedule(activation, exchange)
            same(pipe.finish(), 0, f'{role} worker exit')
        finally:
            if process.poll() is None:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.wait()
            process.stdout.close()
            process.stdin.close()
    # Fork receipts are replacement input, not its startup prefix.
    if not accept:
        covered.extend(entry['job'] for family in ('light', 'heavy')
                       for row in fixtures.lines(fixture / f'{family}.jsonl') for b in row['blocks']
                       for entry in b['finalize']['receipts'] if covered_historical(entry['job'], False, activation))
    provider_checks(out, activation, covered)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs', 'crossing', 'output', 'bins', *ACTOR_NAMES):
        parser.add_argument('--' + name, type=lambda s: Path(s).resolve(), required=name in ('inputs', 'output'))
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--controls', type=lambda s: Path(s).resolve())
    source.add_argument('--miner', type=lambda s: Path(s).resolve(), help='existing nu8-suffix-miner executable')
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--timeout', type=float, default=1200)
    args = parser.parse_args()
    legacy = args.inputs / 'legacy'
    if args.prepare_only:
        if args.miner is None:
            parser.error('--prepare-only needs --miner')
        prepare_controls(legacy, args.output, args.miner)
        result = {name: sha(raw) for name, raw in control_blocks(legacy, args.output).items()}
    else:
        if args.crossing is None:
            parser.error('--crossing is required when running the workers')
        paths = {role: getattr(args, role) or (args.bins / exe if args.bins else None)
                 for role, exe in ACTOR_NAMES.items()}
        for role, path in paths.items():
            if path is None or not path.is_file() or not os.access(path, os.X_OK):
                parser.error(f'provide executable --{role} or set --bins ({path})')
        args.output.mkdir()
        controls = args.controls
        if controls is None:
            controls = args.output / 'controls'
            prepare_controls(legacy, controls, args.miner)
        siblings = control_blocks(legacy, controls)
        result = {
            'acceptance': run_worker(args.output / 'acceptance', 'acceptance', paths, legacy, 'advance.jsonl',
                                     args.timeout, lambda _, exchange: acceptance(legacy, siblings, exchange)),
            'selection': run_worker(args.output / 'selection', 'selection', paths, args.crossing, 'replay.jsonl',
                                    args.timeout, lambda height, exchange: selection(args.crossing, height, exchange)),
        }
        fixtures.save(args.output / 'result.json', result)
    sys.stdout.buffer.write(wire(result))


if __name__ == '__main__':
    main()
