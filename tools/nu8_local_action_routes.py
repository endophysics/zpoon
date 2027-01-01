#!/usr/bin/env python3
"""Focused local Action, Sapling and historical Sprout proof worker checks.

Pass v7-local/inputs and v7-activation/inputs from the existing fixture packet.
Use --role selection-economics for a native mixed activation and funding refusal. Acceptance uses --miner to
produce the two H601 controls, or --controls to reuse them on another host.
--prepare-only requires only --inputs, --miner and --output.
"""
import argparse
from pathlib import Path
import json
import os
import shlex
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bonsai_session import Session
from nu8_reports import IncompleteReport, LEGACY_TOTAL_BYTES, ReportReader
import nu8_acceptance_projection as projection
import nu8_local_sapling_cases as sapling
import nu8_local_recovery_cases as recovery
import nu8_local_sapling_fixtures as fixtures
import nu8_local_sapling_supplement as crossing
from nu8_local_sapling_provider import ACTION_AUTHORIZATION_KINDS, covered_historical, covered_shielded, original_action
from nu8_parallel_batch_publication import (ACTOR_NAMES, CAP, Group, H601_ACTIONS, LOCK, Lane, STATE_SEALS,
                                            batch_report, check_attempt_identity, check_failure, seal)
from report_transport import cause_schema
import nu8_sapling_lifecycle_issue as lifecycle
from nu8_sapling_lifecycle_read import PINS as LEGACY_PINS
from nu8_sapling_lifecycle_reference import frame, header, need, original_rows, reverse, same, sha, wire
from nu8_suffix_cases import _created
from nu8_header_provider import verify

ROOT = Path(__file__).resolve().parents[1]
MODES = ('--local-action-authorization', '--local-sapling', '--local-sprout-groth16')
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


def skipped_template(legacy):
    """Keep the real creator spend and replace only the H603 coinbase output script."""
    raw, parent = (block(legacy, n) for n in ('h603-v7', 'h602'))
    cb, *payments = fixtures.transactions(raw)
    out, = projection.v6_reference.parse_v6(cb, 0, len(cb))['transparent']['outputs']
    start, stop = out['scriptPubKey']['location']
    same(cb[start:stop], b'Q', 'distinguishing one-byte spendable legacy output')
    need(int(out['value']['value']) > 0, 'zero skipped payment')
    history = fixtures.load(legacy / 'retained-h602.json')['mmr']['root']
    cut = lifecycle.cut(sha((legacy / 'profile.json').read_bytes()), parent, 603, 600)
    same(fixtures.block_template(raw, [cb, *payments], history, cut), raw, 'original H603 commitments')
    return fixtures.block_template(raw, [cb[:start] + b'\x6a' + cb[stop:], *payments], history, cut)


def balances(state):
    s = sapling.meta(state)

    def pool(name):
        key = name + 'ValueBalance'
        if name in s['inactiveComponents']:
            need(key not in s, f'inactive {name} has a reported balance')
            return 0
        return s[key]

    return dict(height=s['height'], tip=s['tip'], profile=s['profileSha256'],
                typedCoinValue=sum(e['payload']['value'] for e in state['entries']),
                transparent=s['transparentValueBalance'], frozenSprout=s['sproutValueBalance'],
                sapling=s['saplingValueBalance'], orchard=pool('orchard'), ironwood=pool('ironwood'),
                deferred=s['deferredValueBalance'], fdldf=state['fdldf'], storedReserve=state['historical']['nsmRaw'])


def assets(m):
    # Public pool coordinates, not purported knowledge of private openings.
    return sum(m[k] for k in ('typedCoinValue', 'frozenSprout', 'sapling', 'orchard', 'ironwood',
                              'deferred', 'fdldf', 'storedReserve'))


def monetary(state, report, predecessor, modern, historical=()):
    """Rebuild the *selected* typed table and settlement from original physical rows."""
    before, after = balances(predecessor), balances(state)
    boundary = before if predecessor['nu8Activation'] == before['height'] + 1 else None
    same((report['activationPredecessor'], report['selected']), (boundary, after), 'actual installed asset coordinates')
    same((report['historicalTip'], report['historicalHeight'], before['fdldf'], report['storedSeedCredit']),
         (before['tip'], before['height'], 0, 0), 'historical predecessor and no duplicate reserve seed')
    same(report['historicalSources'], [sha(r) for r in historical], 'selected historical source occurrences')
    same(report['historicalSkippedOutputValue'], 0, 'captured historical suffix has only eligible outputs')
    if not historical:
        same(report['historicalClaimLoss'], 0, 'empty historical suffix')
    consensus = predecessor['historical']['profile']['consensus']
    entries, reserve = predecessor['entries'], before['storedReserve']
    skipped = issuance = 0
    deferred, fdldf = before['deferred'], before['fdldf']
    for i, (raw, edge) in enumerate(zip(modern, report['modernEdges'], strict=True), before['height'] + 1):
        same((edge['height'], edge['parent'], edge['block'], edge['fingerprint']),
             (i, reverse(raw[4:36].hex()), sapling.tip(raw), sha(raw)), 'installed edge owner, not a displaced source')
        parsed = projection._parsed(raw)
        entries, frames, _, _ = projection._project_transactions(entries, parsed, i)
        loss = sum(int(o['value']) for row in frames for o in row[2] if not projection.coins._eligible(o))
        scheduled, extra, locks = projection.subsidy_terms(consensus, i, reserve)
        gross = sum(row[4] for row in frames)
        delta = 6 * gross // 10 + sum(row[5] for row in frames) - extra
        projection.check_coinbase(consensus, i, parsed['occurrences'][0], frames[0], scheduled + extra, locks, gross)
        same((edge['scheduledIssuance'], edge['publicLedgerDelta'], edge['skippedOutputValue'],
              edge['reserveDelta'], edge['deferredDelta'], edge['fdldfDelta']),
             (scheduled, scheduled, loss, delta, *locks), 'settled original payouts, skips, lockboxes and reserve')
        reserve += delta
        deferred += locks[0]
        fdldf += locks[1]
        skipped += loss
        issuance += scheduled
    same(projection._table(state['entries']), projection._table(entries), 'selected typed legacy and PQ outpoints')
    same((report['modernSkippedOutputValue'], after['storedReserve'], after['deferred'], after['fdldf']),
         (skipped, reserve, deferred, fdldf), 'installed physical losses, reserve and distinct lockboxes')
    same(assets(after) + skipped, assets(before) + issuance, 'typed assets plus pool ledgers and actual skipped outputs')
    same(after['transparent'] - after['typedCoinValue'], before['transparent'] - before['typedCoinValue'] + skipped,
         'preserved historical discrepancy, not an inferred balancing loss')


def local_recovery(attempt, raw, *, schema, invalid=False):
    _, (start, stop), spans, request = recovery.source(raw, attempt['height'])
    result, = attempt['recovery']
    same((result['implementation'], result['generation'], result['revision'], result['coinbaseStart'],
          result['coinbaseStop'], result['request']),
         ('lean-ironwood-v3', attempt['generation'], attempt['revision'], start, stop, request),
         'independent local execution at original coinbase intervals')
    response = result['response']
    if invalid:
        same(attempt['status'], 'rejected', 'recovery refusal status')
        check_failure(attempt, 'invalid-note', 'invalid-note', 'local recovery', schema=schema, tx=0, item=0)
        same((response['ok'], response['outputs'], response['actionIndex'], response['stage'], response['operation'],
              [c['role'] for c in response['calls']], attempt['action'], attempt['sapling']),
             (False, [], 0, 'authenticationFailure', 'out', ['ock'], [], []), 'first failed decryption before tree work')
    else:
        same(response['ok'], True, 'local recovery accepted')
        for i, ((a, b), note) in enumerate(zip(spans, response['outputs'], strict=True)):
            same((note['actionIndex'], note['actionStart'], note['actionStop'], len(bytes.fromhex(note['plaintext']))),
                 (i, a, b, 564), 'full plaintext and action order')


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
    fixtures.siblings(args, [*control_templates(legacy), ('h603-skipped-legacy.raw', skipped_template(legacy))])


def control_blocks(legacy, controls):
    result = {}
    for name, template in [*control_templates(legacy), ('h603-skipped-legacy.raw', skipped_template(legacy))]:
        raw = (controls / name).read_bytes()
        same((raw[:108], raw[1487:]), (template[:108], template[1487:]), f'{name}: exact control sibling')
        target = fixtures.decode(int.from_bytes(raw[104:108], 'little'))
        need(verify(raw[:1487], 200, 9) and int.from_bytes(header(raw), 'little') <= target,
             f'{name}: invalid mined header')
        result[Path(name).stem] = raw
    return result


def residual(candidate, native_comparison=False):
    finalized = candidate['finalize']
    previous = finalized['receipts']
    receipts = [row for row in previous if not covered_historical(row['job'], not native_comparison, True, not native_comparison)]
    return candidate | {'finalize': finalized | {'receipts': receipts}}


def sprout_inventory(candidate):
    for row in candidate['finalize']['receipts']:
        j = row['job']
        if j['kind'] == 5:
            proof = row['sproutProof'].copy()
            same(proof.pop('source'), 'sprout-proof-v1', 'original proof attestation')
            yield j['height'], proof | {k: j[k] for k in ('txIndex', 'joinSplitIndex')}


def prefix(root, tape, out, height, native_comparison=False):
    deployment = fixtures.load(root / 'profile.json')['consensus']['activations']
    covered, proofs = [], []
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
            covered.extend(job for job in original_jobs if original_action(job))
            proofs.extend(sprout_inventory(candidate))
            stream.write(wire(row | {'blocks': [residual(candidate, native_comparison)]}))
    same(i, height, 'prefix height')
    if height >= deployment['nu5']:
        need(covered, 'prefix has no original covered authorization jobs')
    if height >= deployment['sapling']:
        need(proofs, 'prefix has no original Sprout Groth16 verification')
    if height == 599:
        need(creator_found and any(j['kind'] == 11 and (j['height'], j['txIndex']) == CREATOR[:2] for j in covered),
             'covered creator was not an original historical verification job')
    return deployment, covered, proofs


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


def scope(attempt, raw, height, owner, session, status, *, schema, native_sapling=False):
    same((attempt['generation'], attempt['height'], attempt['parent'], attempt['status']),
         (owner, height, reverse(raw[4:36].hex()), status), 'exact reached attempt')
    fingerprint, block_id = sha(raw), sapling.tip(raw)
    if schema:
        check_attempt_identity(attempt, fingerprint, session, block=block_id if status == 'ok' else None)
    original = attempt['scope']
    same((original['session'], original['generation'], original['block'], original['fingerprint']),
         (session, owner, block_id, fingerprint), 'same live source')
    need(not any(covered_shielded(q['request'], not native_sapling, True) for q in attempt.get('shielded', [])),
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


def activation_spend(parent, raw):
    (tx, version, pool, count, balance, spender), = actions(raw)
    same((tx, version, pool, count, balance, spender['enableSpends'], spender['actions'][1][1][1][2]),
         (1, 7, 'orchard', 2, CREATOR[-1], True, SPENDER_NF), 'genuine positive Action spend across activation')
    anchor = reverse(spender['anchor'][2])
    same(dict(parent['historical']['maps']['orchardAnchors']).get(anchor), anchor, 'branch-local historical Orchard anchor')
    need(CREATOR[3] < sapling.meta(parent)['orchardLeafCount'], 'historical creator position absent at spend')
    return anchor


def acceptance(legacy, controls, exchange):
    current = exchange()
    same((current['status'], current['height'], current['phase'], current['issued']),
         ('initialized', 599, 'historical', []), 'original activation predecessor')
    same(sapling.state_pin(current['observed']), STATE_SEALS[('legacy', 'root')], 'original whole prefix state')
    session = current['session']
    predecessor, selected = current['observed'], []
    monetary(predecessor, current['monetary'], predecessor, [])

    def retained(row):
        return [row[k] for k in ('observed', 'issued', 'height', 'phase', 'assurance', 'monetary')]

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
        same((current['session'], current['status'], current['progress']),
             (session, status, int(status == 'ok')), 'worker response')
        attempt, = current['attempts']
        schema = cause_schema(current, cause_schema(before, None))
        if status != 'ok':
            if status == 'operational':
                check_failure(attempt, reason, 'spend-auth-lifetime', 'batch cap', schema=schema, category='quota')
            elif role == 'proof':
                check_failure(attempt, reason, 'local-action-proof', 'Action proof', schema=schema, tx=3, pool='ironwood')
            else:
                check_failure(attempt, reason, 'local-action-spend', 'SpendAuth', schema=schema, tx=3, item=0, pool='ironwood')
        if schema:
            same(current['cause'], attempt.get('cause'), 'selected attempt cause')
        else:
            check_failure(current, reason, None, 'acceptance verdict', schema=schema)
        scope(attempt, raw, height, before['generation'], session, status, schema=schema)
        sapling.check_batch(current, before, attempt, (group,) if group is not None else (), batch_mode)
        if status != 'ok':
            same(retained(current), retained(before), 'failed candidate changed retained state/edges')
            same((attempt['action'], attempt['sapling']), ([], []), 'failed Action gate constructed trees')
            row, = attempt['localAction']
            same((attempt['actionAuthorizationMode'], row['job'], row['transaction'], row['version'], row['pool'],
                  row['accepted'], row['role'], row.get('index')),
                 (MODES[0][2:], 0, 3, 7, 'ironwood', False, role, index), 'distinguishing local Action rejection')
        else:
            sapling.attempt(attempt, raw, height, before['generation'], 'local', schema=schema, session=session)
            action_rows(attempt, raw, spend)
            sapling.state_fields(current['observed'], raw, height, None if replace else before['observed'])
            if not replace:
                installed_actions(before['observed'], current['observed'], raw)
            if replace:
                selected.pop()
            selected.append(raw)
            monetary(current['observed'], current['monetary'], predecessor, selected)
            same([(e['generation'], e['attemptTickets']) for e in current['monetary']['modernEdges']],
                 [(e['generation'], e['tickets']) for e in reversed(current['assurance'])],
                 'same selected owners and conditional charges')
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
    skipped = controls['h603-skipped-legacy']
    step(skipped, 603)
    activation_spend(parent, skipped)
    loss = current['monetary']['modernSkippedOutputValue']
    need(loss > 0, 'skipped legacy occurrence not charged')
    step(raw, 603, replace=True)
    same(current['monetary']['modernSkippedOutputValue'], 0, 'displaced skip leaked into replacement')
    anchor = activation_spend(parent, raw)
    same((current['batch']['attempts'], current['batch']['individualCalls']), (4, 4), 'lifetime charges survived failures and policy changes')
    return {'tip': sapling.tip(raw), 'orchardAnchor': anchor, 'historicalCreator': CREATOR,
            'nullifier': SPENDER_NF, 'chargedAttempts': 4, 'skippedLegacyValue': loss}


class Selector:
    def __init__(self, exchange, height, check_attempt):
        self.exchange = exchange
        self.height = height
        self.check_attempt = check_attempt
        self.current = exchange()
        same((self.current['status'], self.current['height'], self.current['phase'], self.current['issued']),
             ('checked', height, 'historical', []), 'original common cut')
        self.session = self.current['owner'][0]
        self.common_work = int(self.current['work'])
        self.candidates = {}
        self.monetary = self.current['monetary']
        monetary(self.current['state'], self.monetary, self.current['state'], [])

    def send(self, op, status='checked', *, observe=False, **fields):
        before = self.current
        row = self.exchange(dict(op=op, owner=before['owner'], observe=observe, **fields))
        same((row['status'], row['owner'][0]), (status, self.session),
             (op, fields.get('rank'), [a.get('reason') for a in row['attempts'][-1:]]))
        committed = status == 'published' or (op == 'detach' and status == 'checked')
        if not committed:
            same([row[k] for k in ('tip', 'height', 'work', 'phase')],
                 [before[k] for k in ('tip', 'height', 'work', 'phase')], 'private selector changed installed cut')
        if committed:
            self.monetary = row['monetary']
        elif observe:
            same(row['monetary'], self.monetary, 'unpublished attempt changed monetary installation')
        self.current = row
        return row

    def check(self, tr, raw, height, clock, generation):
        same(tr['receivedAt'], clock, 'recheck used a different notice clock')
        self.check_attempt(tr, raw, height, generation, self.session, cause_schema(self.current, None))

    def admit(self, raw, height, parent, candidate):
        clock = candidate['receivedAt']
        notice = frame(raw) | {'receivedAt': clock}
        pending = self.send('receive', 'pending', parent=parent, notice=notice)
        rank = pending['rank']
        generation = pending['owner'][1]
        checked = self.send('check', rank=rank, block=candidate, budget=1)
        same(checked['rank'], rank, 'checked a different contender')
        tr, = checked['attempts']
        self.check(tr, raw, height, clock, generation)
        self.candidates[rank] = (raw, height, clock)
        return rank

    def publish(self, path, *, interrupt=False):
        ticket = self.send('plan')['ticket']
        same((ticket['rank'], ticket['cut'], ticket['length'], ticket['modern']),
             (path[-1], self.height, 0, True), 'greatest-work crossing ticket')
        generation = self.current['owner'][1]
        budget = len(path) - int(interrupt)
        row = self.send('publish', 'blocked' if interrupt else 'published', observe=True,
                        ticket=ticket['owner'], budget=budget)
        same((row['rank'], row['progress']), (path[-1], budget), 'selected rank and rebuild progress')
        for i, (tr, rank) in enumerate(zip(row['attempts'], path[:budget], strict=True)):
            self.check(tr, *self.candidates[rank], generation + i)
        if interrupt:
            return row, ticket
        same(row['issued'], [[rank, self.session, generation + i, self.candidates[rank][2]] for i, rank in enumerate(path)],
             'fresh retained publication of the exact chronological spine')
        same(int(row['work']), self.common_work + sum(sapling.work(self.candidates[r][0]) for r in path),
             'original accumulated work')
        sapling.state_fields(row['state'], *self.candidates[path[-1]][:2])
        observed = row['monetary']
        checked = next(t for t in row['checked'] if t['rank'] == path[-1])['monetary']
        same(checked['selected'], observed['selected'], 'checked tip and publication assets')
        activation = row['state']['nu8Activation']
        for tip in row['checked']:
            report = tip['monetary']
            if tip['height'] < activation:
                expected = report['selected'] if tip['height'] + 1 == activation else None
                same(report['activationPredecessor'], expected, 'historical candidate is not yet the activation boundary')
            else:
                before = report['activationPredecessor']
                same((before['height'], before['tip']), (activation - 1, report['historicalTip']),
                     'modern candidate must use its own activation predecessor')
        edges = observed['modernEdges']
        same([(e['generation'], e['receivedAt']) for e in edges],
             [(g, at) for _, _, g, at in row['issued'][-len(edges):]], 'fresh monetary replay owners')
        return row


def selected_attempt(tr, raw, height, generation, session, spend, *, schema, native_sapling=False):
    scope(tr, raw, height, generation, session, 'ok', schema=schema, native_sapling=native_sapling)
    action_rows(tr, raw, spend)
    sapling.attempt(tr, raw, height, generation, 'native' if native_sapling else 'local',
                    schema=schema, session=session)


def selection(root, exchange, invalid=None, native_comparison=False):
    winner = block(root, crossing.WINNER)
    base = fixtures.load(root / 'baseline-states.json')

    def check_attempt(tr, raw, height, generation, session, schema):
        if height < 600:
            same((tr['session'], tr['generation'], tr['height'], tr['parent'], tr['raw'], tr['status'],
                  tr.get('saplingProofMode'), tr['ironwoodProofMode']),
                 (session, generation, height, reverse(raw[4:36].hex()), sha(raw), 'ok',
                  None if native_comparison else 'local-sapling', MODES[0][2:]),
                 'historical replacement used a different source or mode')
        else:
            selected_attempt(tr, raw, height, generation, session, 'individual', schema=schema,
                             native_sapling=native_comparison)
            if invalid is not None:
                local_recovery(tr, raw, schema=schema)
            if raw == winner and not native_comparison:
                same([(s['transaction'], s['version'], s['spends'], s['outputs']) for s in tr['localSapling']],
                     [(1, 7, 1, 2), (2, 5, 0, 2), (3, 6, 0, 2)], 'mixed activation Sapling authorization')

    selector = Selector(exchange, 505, check_attempt)
    send = selector.send

    def branch(family, modern):
        path = [0]
        for height, row in enumerate(fixtures.lines(root / f'{family}.jsonl'), 506):
            candidate, = row['blocks']
            raw = bytes.fromhex(candidate['request']['sourceHex'])
            path.append(selector.admit(raw, height, path[-1], residual(candidate, native_comparison)))
        same(height, 599, 'original historic fork interval')
        at_boundary = send('inspect', rank=path[-1])
        predecessor = at_boundary['detail']
        history = [selector.candidates[r][0] for r in path[1:]]
        monetary(predecessor, at_boundary['detailMonetary'], predecessor, [], history)
        for height, raw in enumerate(modern, 600):
            if height == 602 and invalid is not None:
                bad = frame(invalid)
                pending = send('receive', 'pending', parent=path[-1], notice=bad)
                rejected = send('check', 'rejected', rank=pending['rank'], block=bad, budget=1, observe=True)
                failure, = rejected['attempts']
                schema = cause_schema(rejected, cause_schema(pending, None))
                if schema:
                    check_attempt_identity(failure, sha(invalid), pending['owner'][0])
                local_recovery(failure, invalid, schema=schema, invalid=True)
            path.append(selector.admit(raw, height, path[-1], frame(raw)))
            if family == 'light' and height == 601:
                created = send('inspect', rank=path[-1])['detail']
                same({c['payload']['kind'] for c in created['entries']}, {'legacy', 'pq'}, 'both physical asset kinds')
        return path[1:], (predecessor, modern, history)

    send('policy', limits=dict(anchor='research', retainedFrom=505, maxUndo=None))
    light, light_sources = branch('light', [block(root, f'live-h{h}') for h in range(600, 603)])
    first = selector.publish(light)
    monetary(first['state'], first['monetary'], *light_sources)
    same({c['payload']['kind'] for c in first['state']['entries']}, {'legacy'}, 'original PQ coin was consumed')
    settled = first['monetary']['selected']
    need(settled['storedReserve'] != balances(light_sources[0])['storedReserve'] and
         settled['deferred'] != settled['fdldf'] > 0, 'undistinguished reserve or lockbox values')
    same(first['state'], base[first['tip']], 'original funded light branch state')
    heavy, heavy_sources = branch('heavy', [winner, block(root, crossing.NEXT)])
    activated = send('inspect', rank=heavy[-2])
    h600 = activated['detail']
    monetary(h600, activated['detailMonetary'], heavy_sources[0], [winner], heavy_sources[2])
    candidate = send('inspect', rank=heavy[-1])
    h601 = candidate['detail']
    monetary(h601, candidate['detailMonetary'], *heavy_sources)
    stopped, stale = selector.publish(heavy, interrupt=True)
    same((stopped['state'], stopped['issued']), (first['state'], first['issued']), 'partial replacement installed consensus state')
    stale = send('publish', 'stale', observe=True, ticket=stale['owner'], budget=len(heavy))
    same((stale['attempts'], stale['progress'], stale['state'], stale['issued']), ([], 0, first['state'], first['issued']),
         'retired ticket reentered validation')
    installed = selector.publish(heavy)
    monetary(installed['state'], installed['monetary'], *heavy_sources)
    need(first['monetary']['selected']['typedCoinValue'] != installed['monetary']['selected']['typedCoinValue'],
         'competing installed asset inventories were not distinguished')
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


def selection_economics(root, exchange):
    """One activation, one wrong subsidy, a short replay and a fresh publication."""
    from collections import deque
    from nu8_suffix_negatives import mutate_map

    def checked(tr, raw, height, generation, session, schema):
        same(tr['scope']['session'], session, 'selected owner')
        sapling.attempt(tr, raw, height, generation, 'native', schema=schema, session=session)

    selector = Selector(exchange, 599, checked)
    before = selector.current['state']
    selector.send('policy', limits=dict(anchor='research', retainedFrom=599, maxUndo=None))
    raw = block(root, crossing.WINNER)
    cb, *payments = fixtures.transactions(raw)
    same([t['format'] for t in projection._parsed(raw)['occurrences']],
         ['v7', 'v7', 'v5', 'v6'], 'mixed activation')
    last, = deque(fixtures.lines(root / 'heavy.jsonl'), maxlen=1)
    tip, = last['blocks']
    parent = bytes.fromhex(tip['request']['sourceHex'])
    cut = lifecycle.cut(sha((root / 'profile.json').read_bytes()), parent, 600, 600)
    history = sapling.meta(before)['history']['root']
    same(fixtures.block_template(raw, [cb, *payments], history, cut), raw, 'original commitments')

    def raise_subsidy(body):
        n = int.from_bytes(body[4:12], 'little')
        return body[:4] + (n + 1).to_bytes(8, 'little') + body[12:]

    wrong = mutate_map(cb, 'effects', 1, raise_subsidy)
    # The policy checks original economic resolution before contextual PoW.
    bad = frame(fixtures.block_template(raw, [wrong, *payments], history, cut))
    pending = selector.send('receive', 'pending', parent=0, notice=bad)
    refused = selector.send('check', 'rejected', rank=pending['rank'], block=bad, budget=1, observe=True)
    failure, = refused['attempts']
    schema = cause_schema(refused, cause_schema(pending, None))
    same(failure['status'], 'rejected', 'subsidy attempt status')
    check_failure(failure, 'funding', 'subsidy', 'subsidy mismatch', schema=schema, tx=0)
    if schema:
        check_attempt_identity(failure, sha(bytes.fromhex(bad['sourceHex'])), pending['owner'][0])
    same(refused['state'], before, 'failed economic preparation changed installed state')
    rank = selector.admit(raw, 600, 0, frame(raw))
    expected = selector.send('inspect', rank=rank)['detail']
    stopped, ticket = selector.publish([rank], interrupt=True)
    same((stopped['state'], stopped['issued']), (before, []), 'blocked publication changed the incumbent')
    selector.send('publish', 'stale', observe=True, ticket=ticket['owner'], budget=1)
    published = selector.publish([rank])
    same(published['state'], expected, 'freshly published mixed activation')
    monetary(published['state'], published['monetary'], before, [raw])
    selected = published['monetary']['selected']
    need(selected['deferred'] != selected['fdldf'] > 0 and
         selected['storedReserve'] != balances(before)['storedReserve'], 'undistinguished pool coordinates')
    return dict(rejected='funding', parent=balances(before), selected=selected, issued=published['issued'])


def selection_sprout(original, exchange):
    """Retain and freshly publish H4; the proof is not a startup-only test."""
    def checked(tr, raw, height, generation, session, schema):
        same((tr['session'], tr['generation'], tr['height'], tr['raw'], tr['status']),
             (session, generation, height, sha(raw), 'ok'), 'historical source and issued owner')

    selector = Selector(exchange, 3, checked)
    before = selector.current['state']
    selector.send('policy', limits=dict(anchor='research', retainedFrom=3, maxUndo=None))
    raw = bytes.fromhex(original['request']['sourceHex'])
    rank = selector.admit(raw, 4, 0, residual(original))
    expected = selector.send('inspect', rank=rank)['detail']
    decision = selector.send('plan')
    same(decision['detail'], dict(required=1, capacity=1, withinCapacity=True), 'derived suffix capacity')
    ticket = decision['ticket']
    same((ticket['rank'], ticket['modern'], ticket['cut']), (rank, False, 3), 'selected historical edge')
    selector.send('capacity', edges=0)
    blocked = selector.send('publish', 'blocked', observe=True, ticket=ticket['owner'], budget=1)
    same((blocked['state'], blocked['attempts'], blocked['ticket'], blocked['detail']),
         (before, [], ticket, dict(required=1, capacity=0, withinCapacity=False)), 'operator shortage, not invalid')
    selector.send('capacity', edges=1)
    result = selector.send('publish', 'published', observe=True, ticket=ticket['owner'], budget=1)
    same((result['height'], result['state'], result['progress']), (4, expected, 1), 'fresh replay, same image')
    attempt, = result['attempts']
    selector.check(attempt, raw, 4, original['receivedAt'], blocked['owner'][1])
    same(result['monetary']['historicalSources'], [sha(raw)], 'original historical source on selected spine')
    refused = selector.send('detach', 'unknownParent', rank=rank + 1, observe=True)
    same(refused['state'], expected, 'refused detach changed the installed child')
    detached = selector.send('detach', rank=0, observe=True)
    same((detached['height'], detached['state'], detached['issued']),
         (3, before, []), 'checked detach installs the retained ancestor')
    observed = selector.send('observe', observe=True)
    same((observed['owner'], observed['state']), (detached['owner'], before),
         'same published ancestor on re-observation')
    return dict(height=4, tip=result['tip'], rank=rank, issued=result['issued'], detachedHeight=observed['height'])


def selection_action(legacy, exchange):
    # The genuine H603 Orchard withdrawal is bound to this predecessor and
    # this H599 ledger, not to the separate funded crossing fixture.
    names = (*lifecycle.BASELINE_CASES, lifecycle.HISTORICAL)
    blocks = [block(legacy, name) for name in names]
    for name, raw in zip(names, blocks, strict=True):
        same(sha(raw), LEGACY_PINS[f'{name}.raw'], f'original selected {name}')

    def spend(height):
        # H602 disables spending value, not authorization of physical
        # Ironwood Action sites. H603 Orchard is outside this batch policy.
        return 'conditional' if height in (601, 602) else 'individual'

    def check_attempt(tr, raw, height, generation, session, schema):
        selected_attempt(tr, raw, height, generation, session, spend(height), schema=schema)

    selector = Selector(exchange, 599, check_attempt)
    start = selector.current
    same(sapling.state_pin(start['state']), STATE_SEALS[('legacy', 'root')], 'original whole prefix state')
    lane = Lane('selection', 'legacy', 'conditional', 6)
    batch_report(start['batch'], lane, selector.session, lane.mode, [], [], 'initial owner')
    selector.send('policy', limits=dict(anchor='research', retainedFrom=599, maxUndo=None))
    path = [0]
    for height, raw in enumerate(blocks, 600):
        before = selector.current
        path.append(selector.admit(raw, height, path[-1], frame(raw)))
        admitted = selector.current
        attempt, = admitted['attempts']
        sapling.check_batch(admitted, before, attempt, (Group(),) if spend(height) == 'conditional' else (), lane.mode)
    admission_owner = selector.current['attempts'][0]['generation']
    path = path[1:]
    raw = blocks[-1]

    parent = selector.send('inspect', rank=path[-2])['detail']
    same(sapling.state_pin(parent), STATE_SEALS[('legacy', 'h602')], 'original H602 parent of selected spend')
    anchor = activation_spend(parent, raw)
    contender = selector.send('inspect', rank=path[-1])['detail']
    admitted = selector.current['batch']['rows']
    stopped, stale = selector.publish(path, interrupt=True)
    charged = [(tr['generation'], (Group(),)) for tr in stopped['attempts'] if spend(tr['height']) == lane.mode]
    paid = batch_report(stopped['batch'], lane, selector.session, lane.mode, admitted, charged, 'private suffix')
    same((stopped['height'], stopped['state'], stopped['issued'], stopped['monetary']),
         (599, start['state'], [], start['monetary']), 'charged private prefix cannot install')
    failed_tickets = [r['sequence'] for r in paid[len(admitted):]]
    same(failed_tickets, [2, 3], 'both failed-replay batches remain charged')
    before = selector.send('publish', 'stale', observe=True, ticket=stale['owner'], budget=len(path))
    same((before['attempts'], before['progress'], before['state'], before['batch']['rows']),
         ([], 0, start['state'], paid), 'stale ticket cannot refund or repeat the failed replay')
    installed = selector.publish(path)
    charged = [(tr['generation'], (Group(),)) for tr in installed['attempts'] if spend(tr['height']) == lane.mode]
    previous = before['batch']['rows']
    rows = batch_report(installed['batch'], lane, selector.session, lane.mode, previous, charged, 'publication')
    tickets = {row['generation']: [row['sequence']] for row in rows[len(previous):]}
    assurance = [
        dict(generation=edge[2], parent=reverse(original[4:36].hex()), mode=spend(height),
             tickets=tickets.get(edge[2], []))
        for height, edge, original in zip(range(600, 604), installed['issued'], blocks, strict=True)
    ]
    same(installed['assurance'], assurance[::-1], 'installed assurance belongs to the fresh edges and publication charge')
    issued = installed['issued'][-1]
    need(issued[2] > admission_owner, 'selected Orchard spend reused the contender owner')

    state = installed['state']
    monetary(state, installed['monetary'], start['state'], blocks)
    same([e['attemptTickets'] for e in installed['monetary']['modernEdges']], [a['tickets'] for a in assurance],
         'conditional publication charged the actual fresh inventory')
    same(state, contender, 'fresh Action publication differs from checked contender')
    sapling.state_fields(state, raw, 603, parent)
    installed_actions(parent, state, raw)
    expected = fixtures.load(legacy / 'expected.json')[lifecycle.HISTORICAL]
    after = sapling.meta(state)
    same(expected['sourceSha256'], sha(raw), 'H603 oracle belongs to a different source')
    same((projection._pool_trees(after)['sapling'], after['saplingValueBalance'], after['nsmValueBalance']),
         (expected['sapling'], expected['saplingBalance'], expected['reserve']), 'original H603 Sapling tree and balances')
    same(after['history'], {k: expected['mmr'][k] for k in after['history']}, 'original H603 history commitment')
    return {'tip': installed['tip'], 'orchardAnchor': anchor, 'historicalCreator': CREATOR, 'nullifier': SPENDER_NF,
            'issued': issued, 'failedTickets': failed_tickets,
            'conditionalTickets': [r['sequence'] for r in rows[len(previous):]]}


def guarded_launch(out, role, paths, native_comparison=False):
    executable = paths['native' if role == 'historical' else role]
    wrapper = out / ('relay-' + role)
    command = [sys.executable, '-I', '-S', '-B', str(ROOT / 'tools/nu8_local_sapling_provider.py'),
               role, str(executable), str(out / 'providers.jsonl'), '--refuse-action']
    if not native_comparison:
        command.extend(['--refuse', '--refuse-sprout'])
    wrapper.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n')
    wrapper.chmod(0o755)
    return wrapper


def provider_checks(out, deployment, covered, local_recovery=False, *, proofs=(), native_comparison=False):
    residual_calls = set()
    for row in fixtures.lines(out / 'providers.jsonl'):
        need(not row.get('blocked'), 'covered authorization reached guarded provider')
        if row['provider'] == 'historical':
            if row.get('command') == 'execute':
                need(not any(k in ACTION_AUTHORIZATION_KINDS for k in row['kinds']),
                     'native Action request in historical provider log')
                if not native_comparison:
                    need(5 not in row['kinds'], 'native Sprout proof request in historical provider log')
            residual_calls.add(row.get('mode'))
        else:
            same(row['exit'], 0, 'unrelated shielded provider failed')
            for q in row['request']:
                need(not covered_shielded(q, not native_comparison, True), 'native authorization left the local worker')
                residual_calls.add(q.get('recovery'))
    if covered:
        need({'--sapling-tree-lines', '--note-tree-lines'} <= residual_calls, 'independent tree providers were not exercised')
        same('ironwood-v3' in residual_calls, not local_recovery, 'wrong recovery provider selection')
    # Historical execution can consume a replay receipt rather than spawn a
    # primitive process. Verify the actual installed trace at covered sites too.
    expected = {wire(job) for job in covered}
    reached, checked = set(), []
    native_sites = set()
    for row in fixtures.lines(out / 'stderr.log'):
        if proofs and row.get('finished'):
            same(row['sproutGroth16Mode'], 'compare' if native_comparison else 'local',
                 'selected historical proof owner')
            checked.extend((row['height'], proof) for proof in row['sproutGroth16Proofs'])
            if native_comparison:
                same(row['joinSplitSignatureMode'], 'compare', 'selected historical signature owner')
                need('localSapling' not in row, 'native Sapling replaced by local proof')
                for kind, field, keys in ((2, 'joinSplitSignatures', ('txIndex',)),
                                          (5, 'sproutGroth16Proofs', ('txIndex', 'joinSplitIndex'))):
                    same([tuple(j[k] for k in keys) for j in row['receiptJobs'] if j['kind'] == kind],
                         [tuple(site[k] for k in keys) for site in row[field]], 'ordered comparison occurrence')
                native_sites.update(j['kind'] for j in row['receiptJobs'])
            else:
                need(not any(j['kind'] == 5 for j in row['receiptJobs']), 'Sprout proof leaked to residual jobs')
        if row.get('ironwoodProofMode') != MODES[0][2:]:
            continue
        same(row['finished'], True, 'historical local gate did not finish')
        for job in row['receiptJobs']:
            need(not covered_historical(job, not native_comparison, True, not native_comparison),
                 'historical authorization reappeared as a native verdict')
        for site in row['localAction']:
            job = site['job']
            height = job['height']
            if height < deployment['nu6_2']:
                expected_site = 'InsecurePreNu6_2', 9, 'excluded'
            elif height < deployment['nu6_3']:
                expected_site = 'FixedPostNu6_2', 9, 'requires-separate-premises'
            else:
                expected_site = 'PostNu6_3', 10, 'requires-separate-premises'
            same((site['revision'], site['instanceArity'], site['extractionPolicy'], site['signaturePolicy']),
                 (*expected_site, 'local-redpallas'), 'historical Action evidence was not full local for its era')
            reached.add(wire(job))
    if native_comparison:
        need({2, 5, 6} <= native_sites, 'missing original JoinSplit, Groth16 or Sapling receipt')
    same(reached, expected, 'startup/retained historical authorization evidence')
    same(checked, list(proofs), 'complete ordered startup and retained proof occurrences')


def authorization_options(role, worker, profile, log):
    """Distinguish selector refusal from missing providers or a bad argument count."""
    deploy = ['--deployment', str(profile), '600']
    conflict = 'conflicting or misplaced shielded authorization mode'
    cases = (
        ([MODES[0], '--local-redpallas'], conflict),
        ([MODES[0], MODES[0]], conflict),
        ([MODES[1], '--local-redjubjub'], conflict),
        ([MODES[2], '--compare-sprout-groth16'], conflict),
        ([MODES[2], MODES[2]], conflict),
        ([MODES[2], MODES[1]], conflict),
        ([*deploy, MODES[2]], conflict),
        (['--local-ironwood'], 'unsupported Action proof mode for NU8'),
        (['--compare-ironwood'], 'unsupported Action proof mode for NU8'),
        (['--local-groth16'], 'unsupported Sapling authorization mode'),
        (['--local-pedersen', MODES[1], *deploy], conflict),
        (['--local-pedersen', *deploy, MODES[1]], conflict),
        ([*deploy, MODES[0]], conflict),
    )
    with log.open('x') as out:
        for flags, diagnostic in cases:
            result = subprocess.run([worker, *flags], input='', text=True, capture_output=True, timeout=10)
            print(role, flags, result.returncode, result.stderr.strip(), file=out)
            need(result.returncode == 1 and not result.stdout and diagnostic in result.stderr,
                 f'{role}: expected early selector refusal for {flags}')
        if role == 'acceptance':
            flags = [*MODES, '--local-pedersen', *deploy]
            result = subprocess.run([worker, *flags], input='', text=True, capture_output=True, timeout=10, check=True)
            print(role, flags, result.returncode, result.stdout.strip(), file=out)
            # The legacy profile has no scheduled deployment. Only replay
            # with --legacy-h600 selects the fixture's activation.
            same(json.loads(result.stdout), dict(status='unsupported', reason='unscheduled', activation=None, stop=None),
                 'correct authorization slot must preserve the deployment decision')


def parallel_recovery(root, invalid, exchange):
    """Native authorization and local recovery on the same funded V6 failure as serial selection."""
    row = exchange()
    same((row['status'], row['height']), ('initialized', 599), 'funded replay cut')
    predecessor, sources = row['observed'], []
    for h, raw in [(600, block(root, 'live-h600')), (601, block(root, 'live-h601')),
                   (602, invalid), (602, block(root, 'live-h602'))]:
        before = row
        row = exchange(dict(op='switch', session=row['session'], generation=row['generation'], detach=[], blocks=[frame(raw)]))
        attempt, = row['attempts']
        need('parallel' in attempt, 'parallel recovery lane was not selected')
        failed = raw == invalid
        same((attempt['height'], row['status']), (h, 'rejected' if failed else 'ok'), 'parallel disposition')
        schema = cause_schema(row, cause_schema(before, None))
        if schema:
            check_attempt_identity(attempt, sha(raw), before['session'], block=None if failed else sapling.tip(raw))
            same(row['cause'], attempt.get('cause'), 'parallel recovery terminal cause')
        else:
            check_failure(row, 'invalid-note' if failed else '', None, 'parallel recovery', schema=schema)
        local_recovery(attempt, raw, schema=schema, invalid=failed)
        if failed:
            same((row['observed'], row['monetary'], row['issued']),
                 (before['observed'], before['monetary'], before['issued']), 'parallel refusal changed installation')
        else:
            sources.append(raw)
            monetary(row['observed'], row['monetary'], predecessor, sources)
    return {'tip': sapling.meta(row['observed'])['tip']}


def interrupted_detach(outcome, detached):
    """Stop at a real outcome frame, before its first snapshot fragment."""
    same((outcome['operation'], outcome['committed']), ('detach', detached), 'actual detach disposition')
    reader = ReportReader()
    reader.invocation = outcome['invocation']

    def stop():
        raise BrokenPipeError('observer stopped after the outcome')

    try:
        reader.take((outcome, len(wire(outcome))), stop)
    except IncompleteReport as incomplete:
        same((incomplete.owner, incomplete.committed), (tuple(outcome['owner']), detached),
             'incomplete observation preserves the actual detach boundary')
    else:
        raise ValueError('outcome without snapshot completion was accepted')


def session_growth(worker, exchange, installed):
    """Cross the old cumulative *logical* stdout cap on one accepted state, not by padding a frame."""
    owner = installed['owner']
    expected = None
    size = observations = peak = 0
    while size <= LEGACY_TOTAL_BYTES:
        observed = exchange(dict(op='observe', owner=owner, observe=True))
        report = worker.last_report
        same((observed['owner'], observed['status'], observed['tip'], report.outcome['committed']),
             (owner, 'checked', installed['tip'], False), 'read-only selected snapshot')
        digest = report.copy_logical()
        if expected is None:
            same((observed['state'], observed['monetary'], observed['batch']),
                 (installed['state'], installed['monetary'], installed['batch']), 'complete selected snapshot')
            expected = digest
        else:
            same(digest, expected, 'all state coordinates and charges remain observable')
        size += report.logical_bytes + 1
        observations += 1
        peak = max(peak, report.high_water['outputFrameBytes'])
    return dict(logicalBytes=size, observations=observations, frameBytes=peak, snapshotSha256=expected)


def run_worker(out, role, paths, fixture, tape, timeout, schedule, *, legacy_h600=False, height=505,
               conditional=False, local_recovery=False, native_auth=False, retained_proofs=(), growth=False,
               native_comparison=False):
    out.mkdir()
    accept = role == 'acceptance'
    if native_auth:
        with (out / 'prefix.jsonl').open('xb') as f:
            for source in ('replay.jsonl', tape or 'light.jsonl'):
                f.write((fixture / source).read_bytes())
        native, shielded = paths['native'], paths['shielded']
    else:
        deployment, covered, proofs = prefix(fixture, tape, out / 'prefix.jsonl', height, native_comparison)
        native = guarded_launch(out, 'historical', paths, native_comparison)
        shielded = guarded_launch(out, 'shielded', paths, native_comparison)
    options = (['--parallel', '2', '--spend-batch', 'audit', '4', '2', '2'] if accept else
               ['--spend-batch', 'conditional', '6', '2', '2'] if conditional else [])
    if native_auth:
        options = ['--parallel', '2']
    modes = (MODES[0], '--compare-sprout-groth16') if native_comparison else MODES
    argv = [str(paths[role]), *options, *(() if native_auth else modes), *(['--local-recovery'] if local_recovery else []),
            *(['--legacy-h600'] if legacy_h600 else []),
            str(fixture / 'profile.json'), str(fixture / 'initialize.jsonl'), str(out / 'prefix.jsonl'),
            str(paths['sha']), str(paths['blake']), str(native), str(paths['pq']), seal(paths['pq'])['sha256'],
            seal(ROOT / LOCK)['sha256'], str(shielded), *([] if accept else [str(height)])]
    if native_comparison:
        argv.extend(['--compare-joinsplit-signature', 'modern'])
    fixtures.save(out / 'launch.json', {'argv': argv})
    with (out / 'requests.jsonl').open('xb') as sent, Session(
            argv, cwd=ROOT, env=dict(os.environ, LEAN_NUM_THREADS='2'), timeout=None, step_timeout=timeout,
            stdout_path=out / 'replies.jsonl', stderr_path=out / 'stderr.log') as worker:
        def exchange(request=None):
            row = worker.receive() if request is None else worker.exchange_json(request, capture=sent)
            if request and request['op'] == 'detach':
                interrupted_detach(worker.outcome, row['status'] == 'checked')
            elif request and request['op'] == 'publish':
                same((worker.outcome['operation'], worker.outcome['committed']),
                     ('publish', row['status'] == 'published'), 'actual publication disposition')
            return row

        result = schedule(exchange)
        if growth:
            result['sessionGrowth'] = session_growth(worker, exchange, worker.last_report.body)
        worker.finish()
    if native_auth:
        return result
    # Funded fork receipts are replacement input, not its startup prefix.
    if not accept and not legacy_h600:
        covered.extend(entry['job'] for family in ('light', 'heavy')
                       for row in fixtures.lines(fixture / f'{family}.jsonl') for b in row['blocks']
                       for entry in b['finalize']['receipts'] if original_action(entry['job']))
    proofs.extend(retained_proofs)
    provider_checks(out, deployment, covered, local_recovery, proofs=proofs, native_comparison=native_comparison)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs', 'crossing', 'output', 'bins', *ACTOR_NAMES):
        parser.add_argument('--' + name, type=lambda s: Path(s).resolve(), required=name in ('inputs', 'output'))
    source = parser.add_mutually_exclusive_group()
    source.add_argument('--controls', type=lambda s: Path(s).resolve())
    source.add_argument('--miner', type=lambda s: Path(s).resolve(), help='existing nu8-suffix-miner executable')
    schedules = ('acceptance', 'selection', 'selection-action', 'selection-sprout')
    parser.add_argument('--role', choices=(*schedules, 'selection-economics'), help='run only the selected schedule')
    parser.add_argument('--native-comparison', action='store_true',
                        help='selection: retain native Sapling, verify Groth16 and modern JoinSplit signatures both ways')
    parser.add_argument('--session-growth', action='store_true',
                        help='observe the installed selection-action state beyond the legacy session limit')
    parser.add_argument('--recovery-negative', type=Path, help='funded live-h602-invalid-note.raw for both schedules')
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--timeout', type=float, default=1200)
    args = parser.parse_args()
    legacy = args.inputs / 'legacy'
    if args.native_comparison and (args.role != 'selection' or args.prepare_only or args.recovery_negative):
        parser.error('--native-comparison requires --role selection without recovery controls')
    if args.session_growth and (args.role != 'selection-action' or args.prepare_only):
        parser.error('--session-growth requires --role selection-action')
    if args.prepare_only:
        if args.miner is None:
            parser.error('--prepare-only needs --miner')
        prepare_controls(legacy, args.output, args.miner)
        result = {name: sha(raw) for name, raw in control_blocks(legacy, args.output).items()}
    else:
        if args.role:
            schedules = (args.role,)
        recovery_run = 'selection' in schedules and args.recovery_negative is not None
        roles = tuple(dict.fromkeys(name.partition('-')[0] for name in schedules))
        if recovery_run and 'acceptance' not in roles:
            roles += ('acceptance',)
        if any(s in schedules for s in ('selection', 'selection-economics')) and args.crossing is None:
            parser.error('selection requires --crossing')
        if 'acceptance' in schedules and args.controls is None and args.miner is None:
            parser.error('acceptance requires --controls or --miner')
        paths = {role: getattr(args, role) or (args.bins / exe if args.bins else None)
                 for role, exe in ACTOR_NAMES.items() if role in roles or role not in ('acceptance', 'selection')}
        for role, path in paths.items():
            if path is None or not path.is_file() or not os.access(path, os.X_OK):
                parser.error(f'provide executable --{role} or set --bins ({path})')
        args.output.mkdir()
        if args.role != 'selection-economics':
            for role in roles:
                authorization_options(role, paths[role], legacy / 'profile.json', args.output / f'{role}-options.log')
        result = {}
        if 'acceptance' in schedules:
            controls = args.controls
            if controls is None:
                controls = args.output / 'controls'
                prepare_controls(legacy, controls, args.miner)
            siblings = control_blocks(legacy, controls)
            result['acceptance'] = run_worker(args.output / 'acceptance', 'acceptance', paths, legacy, 'advance.jsonl',
                                              args.timeout, lambda exchange: acceptance(legacy, siblings, exchange),
                                              legacy_h600=True, height=599)
        if 'selection' in schedules:
            invalid = args.recovery_negative.read_bytes() if args.recovery_negative else None
            if invalid is not None:
                same(sha(invalid), recovery.FUNDED['live-h602-invalid-note'], 'original funded invalid note')
            result['selection'] = run_worker(args.output / 'selection', 'selection', paths, args.crossing, 'replay.jsonl',
                                             args.timeout, lambda exchange: selection(args.crossing, exchange, invalid, args.native_comparison),
                                             local_recovery=invalid is not None, native_comparison=args.native_comparison)
            if invalid is not None:
                result['parallel-recovery'] = run_worker(
                    args.output / 'parallel-recovery', 'acceptance', paths, args.crossing, None, args.timeout,
                    lambda exchange: parallel_recovery(args.crossing, invalid, exchange),
                    native_auth=True, local_recovery=True)
        if 'selection-action' in schedules:
            result['selection-action'] = run_worker(
                args.output / 'selection-action', 'selection', paths, legacy, 'advance.jsonl',
                args.timeout, lambda exchange: selection_action(legacy, exchange),
                legacy_h600=True, height=599, conditional=True, growth=args.session_growth)
        if 'selection-economics' in schedules:
            result['selection-economics'] = run_worker(
                args.output / 'selection-economics', 'selection', paths, args.crossing, 'heavy.jsonl',
                args.timeout, lambda exchange: selection_economics(args.crossing, exchange),
                native_auth=True, height=599)
        if 'selection-sprout' in schedules:
            early = args.output / 'early.jsonl'
            original = iter(fixtures.lines(legacy / 'advance.jsonl'))
            with early.open('xb') as tape:
                for _ in range(3):
                    tape.write(wire(next(original)))
            candidate, = next(original)['blocks']
            # One retained validation and one fresh callback during publication.
            proofs = list(sprout_inventory(candidate))
            same(len(proofs), 1, 'nonempty historical verification')
            result['selection-sprout'] = run_worker(
                args.output / 'selection-sprout', 'selection', paths, legacy, early, args.timeout,
                lambda exchange: selection_sprout(candidate, exchange), legacy_h600=True, height=3,
                retained_proofs=proofs * 2)
        fixtures.save(args.output / 'result.json', result)
    sys.stdout.buffer.write(wire(result))


if __name__ == '__main__':
    main()
