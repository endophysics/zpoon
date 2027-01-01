#!/usr/bin/env python3
"""Exercise the installed and retained V4 routes on existing original attempts.

--inputs is the local-action run's inputs directory. --advance is the
unfiltered legacy H599 advance tape from v7-local. No validator state import.
"""
import argparse
from itertools import zip_longest
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ironwood_authorization_controls as gate
from branch_sessions import HistoricalTranscript
from historical_reports import checked_attempts
from ironwood_local_controls import ATTEMPTS, equal, frame_with, load_prefix, records, require, rows, tip


LOCAL = '--local-sprout-groth16'
COMPARE = '--compare-sprout-groth16'
SIGNATURE = ('--local-joinsplit-signature', 'modern')


def _residual_job(job, compare):
    return not gate.removed(job) and job['kind'] != 2 and (compare or job['kind'] != 5)


def residual(original, *, compare=False):
    return frame_with(original, [r for r in rows(original) if _residual_job(r['job'], compare)])


def inventory(original):
    result = []
    for r in rows(original):
        if r['job']['kind'] == 5:
            site = {k: r['job'][k] for k in ('txIndex', 'joinSplitIndex')}
            statement = r['sproutProof'].copy()
            equal(statement.pop('source'), 'sprout-proof-v1', 'original positive statement')
            result.append(site | statement)
    return result


def completed(row, original, *, compare=False):
    expected = inventory(original)
    equal(row['sproutGroth16Proofs'], expected, 'ordered local proof/statement occurrences')
    equal(row['receiptJobs'], [r['job'] for r in rows(residual(original, compare=compare))],
          'actual residual inventory')
    if expected:
        require(len({p['proof'] for p in expected}) == len(expected), 'non-distinguishing proof fixture')


def _checked_proofs(reply, originals, *, compare=False, private=False):
    """Match mandatory checked occurrences, including private replay prefixes."""
    equal(reply['progress'], 0 if private else len(originals), 'checked Sprout progress')
    count = 0
    for attempt, original in zip_longest(checked_attempts(reply), originals):
        require(attempt is not None and original is not None, 'checked Sprout attempt count')
        expected = rows(original)
        header = expected[0]['job']
        label = f'H{header["height"]} checked Sprout'
        equal((attempt['height'], attempt['parent'], attempt['profileSha256'],
               attempt['sourceHex'], attempt['receivedAt'], attempt['mode']['sproutGroth16Mode']),
              (header['height'], header['parentHash'], header['profileSha256'],
               original['request']['sourceHex'], original['receivedAt'], 'compare' if compare else 'local'),
              label + ' occurrence')

        def ordered(receipts):
            for receipt in receipts:
                job = receipt['job']
                require(('sproutProof' in receipt) == (job['kind'] == 5), label + ' proof site')
                # Include Sprout proof jobs even when the external wire drops them.
                if _residual_job(job, True):
                    yield receipt

        proofs = set()
        for actual, source in zip_longest(ordered(attempt['normalized']), ordered(expected)):
            require(actual is not None and source is not None, label + ' receipt count')
            equal(actual['job'], source['job'], label + ' ordered receipt jobs')
            if source['job']['kind'] == 5:
                proof = source['sproutProof']
                equal(proof['source'], 'sprout-proof-v1', label + ' original proof source')
                equal((actual['ok'], actual['sproutProof']), (True, proof), label + ' proof statement')
                require(proof['proof'] not in proofs, 'non-distinguishing proof fixture')
                proofs.add(proof['proof'])
        count += len(proofs)
    return count


def foreign_proof(originals):
    # The correct job with the proof observation from a different genuine occurrence.
    foreign, = (r['sproutProof'] for r in rows(originals['h101']) if r['job']['kind'] == 5)
    frame = residual(originals['h4'], compare=True)
    return frame_with(frame, [r | {'sproutProof': foreign} if r['job']['kind'] == 5 else r for r in rows(frame)])


def installed(channel, originals, *, compare, last):
    first = channel.ask()
    equal(first['initialization']['outcome'], 'initialized', 'historical genesis')
    previous, issued = first['installed'], 0

    def send(frame, save):
        nonlocal issued
        issued += 1
        request = frame['request'] | {'job': issued}
        reply = channel.ask(frame | {'request': request}, retain=save)
        equal((reply['before'], reply['request']), (previous, request), 'original and parent binding')
        return reply

    for h in range(1, last + 1):
        original = originals[f'h{h}']
        selected = residual(original, compare=compare)
        if h == 4:
            supplied = foreign_proof(originals) if compare else residual(original, compare=True)
            bad = send(supplied, True)
            equal((bad['status'], bad['retained'], bad['installed']), ('refused', True, previous),
                  'foreign comparison / unsolicited standalone proof cannot install')
        reply = send(selected, h in (4, 101, 105, 106))
        equal((reply['status'], reply['installed']['tip']), ('ok', tip(original)), f'original installed H{h}')
        completed(reply, original, compare=compare)
        if inventory(original):
            equal([x['txIndex'] for x in reply['joinSplitSignatures']],
                  [r['job']['txIndex'] for r in rows(original) if r['job']['kind'] == 2], 'local signature sites')
            gate.state_outputs(original, reply)
        previous = reply['installed']
    return dict(height=h, tip=previous['tip'], mode='compare' if compare else 'local', issued=issued)


def publication(channel, init, originals, *, compare):
    """Check H4 and H5 privately, then interrupt the selected replay after H4."""
    state = channel.ask()
    equal((state['sproutGroth16Mode'], state['joinSplitSignatureMode']),
          ('compare' if compare else 'local', 'local'), 'selected owners')
    prefix = [originals[f'h{h}'] for h in range(1, 4)]
    proofs = 0
    for frame in prefix:
        state = channel.ask(dict(op='advance', blocks=[residual(frame, compare=compare)],
                                 generation=state['generation'], observe=False))
        equal((state['status'], state['tip']), ('ok', tip(frame)), 'original predecessor')
        proofs += _checked_proofs(state, [frame], compare=compare)
    state = state | {'revision': 0}

    def issue(op, status, *, checked_path=(), **fields):
        nonlocal state, proofs
        state = channel.ask(dict(op=op, generation=state['generation'], revision=state['revision'],
                                 observe=True, **fields))
        equal(state['status'], status, op + ' disposition')
        proofs += _checked_proofs(state, checked_path, compare=compare, private=op == 'workCheck')
        return state

    incumbent = issue('workOpen', 'checked', profile=init['profileId'], digest=init['profileSha256'],
                      genesis=init['block']['hash'], policy=dict(anchor='research', retainedFrom=3, maxUndo=None))
    path = [originals['h4'], originals['h5']]
    require(inventory(path[0]) and not inventory(path[1]), 'distinguishing original Sprout edge')
    rank = 0
    for frame in path:
        rank = issue('workReceive', 'pending', parent=rank, sourceHex=frame['request']['sourceHex'],
                     receivedAt=frame['receivedAt'])['rank']
        if compare and frame is path[0]:
            # A foreign observation is malformed evidence, not a negative
            # verdict. Keep the actual job and use the native terminal shape.
            reached = []
            for row in rows(residual(frame, compare=True)):
                if row['job']['kind'] == 5:
                    refusal = row | dict(ok=False, code='sprout_groth16')
                    del refusal['sproutProof']
                    reached.append(refusal)
                    break
                reached.append(row)
            blocked = issue('workCheck', 'blocked', rank=rank, block=frame_with(frame, reached), budget=1)
            site, = inventory(frame)
            detail = {k: site[k] for k in ('txIndex', 'joinSplitIndex')}
            equal(blocked['failure'], dict(stage='provider', reason='sprout-groth16-disagreement', detail=detail),
                  'indexed workCheck provider failure')
            equal(blocked['state'], incumbent['state'], 'comparison disagreement cannot install')
        checked = issue('workCheck', 'checked', rank=rank, block=residual(frame, compare=compare),
                        budget=1, checked_path=[frame])
        equal(checked['state'], incumbent['state'], 'checking cannot publish')

    def publish(budget, status):
        selected = issue('workPlan', 'checked')
        best = next(t for t in selected['checked'] if t['rank'] == selected['rank'])
        equal((best['rank'], best['cut'], best['tip']), (rank, 3, tip(path[-1])), 'selected original suffix')
        key = [selected['generation'], selected['revision']]
        result = issue('workPublish', status, owner=key, budget=budget, checked_path=path[:budget])
        equal((result['progress'], result['rank']), (budget, rank), 'fresh replay reached the requested edge')
        return key, result, best

    old, stopped, _ = publish(1, 'blocked')
    equal(stopped['state'], incumbent['state'], 'private H4 discarded after late refusal')
    stale = issue('workPublish', 'stale', owner=old, budget=2)
    equal((stale['progress'], stale['state']), (0, incumbent['state']), 'retired ticket cannot install')
    fresh, installed, winner = publish(2, 'published')
    require(fresh != old, 'same replay owner reused')
    equal((installed['height'], installed['work'], installed['tip']),
          (5, winner['work'], winner['tip']), 'worker publication returned the checked winner')
    meta = installed['state']['snapshot'][0]['state']
    maps = installed['state']['maps']
    append, = (r for r in rows(path[-1]) if r['job']['kind'] == 4)
    equal((meta['sproutRoot'], meta['sproutFrontier']), (append['sproutRoot'], append['sproutFrontier']),
          'selected local tree equals the original tip projection')
    # hSig message = randomSeed || nf0 || nf1 || joinSplitPubKey, all in wire order.
    proof, = inventory(path[0])
    message = bytes.fromhex(proof['hSigMessage'])
    nullifiers = [message[i:i + 32][::-1].hex() for i in (32, 64)]
    equal(sorted(maps['sproutNullifiers']), sorted([n, n] for n in nullifiers), 'both original old slots')
    require(meta['sproutRoot'] in {key for key, _ in maps['sproutAnchors']}, 'selected anchor installed')
    equal([entry['blockHash'] for _, entry in maps['prefix'][1:]], [tip(f) for f in prefix + path],
          'original ordered published path')
    return dict(height=5, tip=installed['tip'], rank=rank, refusedProgress=stopped['progress'], proofs=proofs)


def selected_suffix(channel, init, current, proofs, incumbent, alternative, continuation):
    """Use the retained selector for the actual NU6.3 V4 fork, without supplying any path or score."""
    equal(init['consensus']['activations']['nu6_3'], 420, 'original NU6.3 deployment')
    cut = current
    current = current | {'revision': 0}
    checked = {}

    def issue(op, status, *, observe=False, checked_path=(), **fields):
        nonlocal current, proofs
        current = channel.ask(dict(op=op, revision=current['revision'], generation=current['generation'],
                                   observe=observe, **fields))
        equal(current['status'], status, op + ' result')
        proofs += _checked_proofs(current, checked_path, private=op == 'workCheck')
        return current

    issue('workOpen', 'checked', profile=init['profileId'], digest=init['profileSha256'],
          genesis=init['block']['hash'], policy=dict(anchor='research', retainedFrom=428, maxUndo=None))

    def check(parent, frame):
        rank = issue('workReceive', 'pending', parent=parent, receivedAt=frame['receivedAt'],
                     sourceHex=frame['request']['sourceHex'])['rank']
        supplied = residual(frame)
        out = issue('workCheck', 'checked', rank=rank, block=supplied, budget=1, checked_path=[frame])
        attempt, = checked_attempts(out)
        equal([r['job'] for r in attempt['supplied']], [r['job'] for r in rows(supplied)],
              'wrong selected residual')
        checked[tip(frame)] = attempt['normalized']
        return rank

    def publish(rank, path, budget, common):
        picked = issue('workPlan', 'checked', observe=True)
        contender, = (t for t in picked['checked'] if t['rank'] == rank)
        equal((picked['rank'], contender['cut'], contender['tip']), (rank, common, tip(path[-1])),
              'eligible suffix selected from the checked book')
        equal(int(contender['work']), max(int(t['work']) for t in picked['checked'] if t['status'] == 'checked'),
              'greatest retained work')
        owner = [picked['generation'], picked['revision']]
        success = budget == len(path)
        out = issue('workPublish', 'published' if success else 'blocked', owner=owner, budget=budget,
                    observe=True, checked_path=path[:budget])
        equal((out['rank'], out['progress']), (rank, budget), 'actual fresh recheck length')
        if success:
            equal((out['tip'], out['work']), (tip(path[-1]), contender['work']), 'winner installed')
        else:
            equal(out['state'], picked['state'], 'entire incumbent preserved after late refusal')
            stale = issue('workPublish', 'stale', owner=owner, budget=len(path), observe=True)
            equal((stale['progress'], stale['state']), (0, picked['state']), 'no stale ticket reuse')
        return out

    def balance(observation):
        return observation['state']['snapshot'][0]['state']['sproutValueBalance']

    cut_balance = balance(cut)
    old = publish(check(0, incumbent), [incumbent], 1, 428)
    parent = 0
    for frame in alternative:
        parent = check(parent, frame)
    stopped = publish(parent, alternative, 2, 428)
    equal(stopped['state'], old['state'], 'competing H429 stayed selected')
    installed = publish(parent, alternative, 3, 428)
    child = publish(check(parent, continuation), [continuation], 1, 431)
    # The last two little-endian words of the original 272-byte primary
    # input are vpub_old and vpub_new. Start at the common cut, not the
    # subsequently discarded sibling. Check the actual returned replay rows.
    delta = 0
    accepted = [row for row in installed['attempts'] if row['kind'] == 'attempt']
    equal([row['sourceHex'] for row in accepted], [f['request']['sourceHex'] for f in alternative],
          'winning replacement evidence has different original bytes')
    for row, original in zip(accepted, alternative, strict=True):
        equal(row['status'], 'checked', 'incomplete replay')
        # Selection replays the edge's internal receipts, not the earlier wire subset.
        internal = checked[tip(original)]
        equal(row['supplied'], internal, 'replay changed the retained edge receipts')
        equal(row['normalized'], internal, 'fresh authorization changed the retained inventory')
        for proof in inventory(original):
            primary = bytes.fromhex(proof['publicBytes'])
            equal(len(primary), 272, 'JoinSplit primary input')
            delta += int.from_bytes(primary[-16:-8], 'little') - int.from_bytes(primary[-8:], 'little')
    equal(balance(installed), cut_balance + delta, 'freshly published Sprout balance')
    equal(balance(child), balance(installed), 'continuation reopened the Sprout balance')
    for field in ('sproutNullifiers', 'sproutAnchors'):
        require(installed['state']['maps'][field] != old['state']['maps'][field], 'replacement ' + field)
        equal(child['state']['maps'][field], installed['state']['maps'][field], 'continued ' + field)
    equal(len(installed['state']['maps']['sproutNullifiers']) - len(old['state']['maps']['sproutNullifiers']),
          6, 'all six serialized nullifiers were inserted')
    return dict(active=installed['tip'], tip=child['tip'], height=child['height'],
                refusedProgress=stopped['progress'], sproutBalance=balance(child), sproutDelta=delta, proofs=proofs)


def anchor_summary(anchor):
    equal([x['joinSplitIndex'] for x in anchor], [0, 1, 2], 'three original JoinSplits')
    selections = [(row['joinSplitIndex'], earlier['joinSplitIndex'])
                  for i, row in enumerate(anchor) for earlier in anchor[:i]
                  if (row['inputRoot'], row['inputFrontier']) ==
                     (earlier['outputRoot'], earlier['outputFrontier'])]
    equal(selections, [(2, 0)], 'same-transaction interstitial anchor selection')
    return dict(joinSplitSites=len(anchor), interstitialAnchors=len(selections))


def retained(channel, originals, attempts, advance, selected_init=None):
    current = channel.ask()
    equal((current['status'], current['sproutGroth16Mode'], current['joinSplitSignatureMode']),
          ('initialized', 'local', 'local'), 'selected retained session')
    proofs = 0

    def step(op, blocks, *, observe=False, checked_path=(), **fields):
        nonlocal current, proofs
        current = channel.ask(dict(op=op, blocks=blocks, generation=current['generation'],
                                   observe=observe, **fields))
        proofs += _checked_proofs(current, checked_path)
        return current

    def resume(owner, frame, *, checked_path=()):
        return step('resume', [], completion=dict(owner=owner, response=frame), checked_path=checked_path)

    for h in range(1, 429):
        original = originals[f'h{h}']
        frame = residual(original)
        if h == 106 and selected_init is None:
            def prepare():
                plan = step('prepare', [frame_with(original, [])])
                equal((plan['status'], plan['pending'], plan['jobs']),
                      ('ok', plan['generation'], [r['job'] for r in rows(frame)]), 'pending owner and residuals')
                return plan['pending']

            stale = prepare()
            failed = resume(stale, residual(original, compare=True))
            equal((failed['code'], failed['pending'], failed['height'], failed['generation']),
                  ('receipt', None, h - 1, stale + 1), 'surplus native proof retires pending owner')
            equal(resume(stale, frame)['code'], 'stale', 'no completion after retirement')
            resume(prepare(), frame, checked_path=[original])
        else:
            step('advance', [frame], observe=h == 428, checked_path=[original])
        equal((current['status'], current['height'], current['tip']), ('ok', h, tip(original)), f'prefix H{h}')

    chosen = [f for f in records(attempts) if f['request']['id'] in ('h431', 'h432')]
    triple, continuation = chosen
    alternative = [originals['h429'], originals['h430'], triple]
    counts = anchor_summary(next(r['anchorTrace'] for r in rows(triple) if r['job']['kind'] == 8))
    canonical = [frame['blocks'][0] for frame in records(advance)
                 if 428 <= frame['generation'] <= 480]
    equal(len(canonical), 53, 'original NU7 crossing suffix')
    require(tip(canonical[0]) != tip(alternative[0]), 'missing competing sibling')
    if selected_init is not None:
        return selected_suffix(channel, selected_init, current, proofs, canonical[0], alternative, continuation) | counts
    old = step('advance', [residual(canonical[0])], observe=True, checked_path=canonical[:1])
    equal((old['status'], old['tip']), ('ok', tip(canonical[0])), 'incumbent')
    undo = [old['head']]
    attempted = [residual(b) for b in alternative]
    bad = step('switch', [*attempted[:2], residual(triple, compare=True)], undo=undo, observe=True,
               checked_path=alternative[:2])
    equal((bad['status'], bad['progress'], bad['tip'], bad['state'], bad['head']),
          ('refused', 2, old['tip'], old['state'], old['head']), 'failed private suffix discarded')
    active = step('switch', attempted, undo=undo, observe=True, checked_path=alternative)
    equal((active['status'], active['progress'], active['tip']), ('ok', 3, tip(triple)), 'active V4 replacement')
    for k in ('sproutNullifiers', 'sproutAnchors'):
        require(active['state']['maps'][k] != old['state']['maps'][k], 'missing installed change: ' + k)
    child = step('advance', [residual(continuation)], observe=True, checked_path=[continuation])
    equal((child['status'], child['tip']), ('ok', tip(continuation)), 'continued from replacement')
    # Rewind the four newly issued edges, not the failed or displaced ones.
    rewind = list(range(child['head'], child['head'] - 4, -1))
    frozen = step('switch', [residual(f) for f in canonical[:-1]], undo=rewind, observe=True,
                  checked_path=canonical[:-1])
    equal((frozen['status'], frozen['height'], frozen['tip']), ('ok', 480, tip(canonical[-2])), 'NU7 freeze')
    following = step('advance', [residual(canonical[-1])], observe=True, checked_path=canonical[-1:])
    equal((following['status'], following['tip']), ('ok', tip(canonical[-1])), 'post-freeze continuation')
    for k in ('sproutNullifiers', 'sproutAnchors'):
        equal(frozen['state']['maps'][k], old['state']['maps'][k], 'removed sibling inventory: ' + k)
        equal(following['state']['maps'][k], frozen['state']['maps'][k], 'frozen projection: ' + k)
    return dict(active=active['tip'], height=following['height'], tip=following['tip'],
                lateRefusal=bad['code'], proofs=proofs, **counts)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs', 'bins', 'actors', 'output', 'advance'):
        p.add_argument('--' + name, type=lambda s: Path(s).resolve(), required=name != 'advance')
    p.add_argument('--lane', choices=('installed', 'redpallas', 'redpallas-compare', 'compare',
                                      'retained', 'selected-retained', 'publication', 'publication-compare'), required=True)
    p.add_argument('--timeout', type=int, default=900)
    p.add_argument('--close-stderr', action='store_true', help='close the branch actor diagnostic descriptor')
    a = p.parse_args()
    fork = a.lane in ('retained', 'selected-retained')
    short = a.lane.startswith('publication')
    branch = fork or short
    if fork and a.advance is None:
        p.error('retained controls require --advance')
    if a.close_stderr and not branch:
        p.error('--close-stderr requires a branch lane')
    init, original = load_prefix(a.inputs, 430 if fork else 5 if short else 106)
    equal(init['consensus']['activations']['nu7'], 480, 'original freeze deployment')
    a.output.mkdir()
    relay = a.output / 'residual-native'
    relay.write_text(gate.GATE)
    relay.chmod(0o755)
    env = dict(os.environ, ZPOON_ACTION_NATIVE=str(a.bins / 'historical-canopy-reference'),
               ZPOON_ACTION_GATE_LOG=str(a.output / 'native-operations.txt'), LEAN_NUM_THREADS='2')
    args = [a.bins / 'sha256-batch', a.bins / 'blake2b256-batch']
    initial = a.inputs / gate.FIXTURES / 'initialize.jsonl'
    compare = a.lane.endswith('compare')
    mode = COMPARE if compare else LOCAL
    if branch:
        cmd = [a.actors / 'pedersen_branch', *args, relay, initial, 'local', *gate.LOCAL_FLAGS, mode, *SIGNATURE]
    else:
        flags = ['--redpallas-history' if a.lane.startswith('redpallas') and flag == gate.FULL_FLAG else flag
                 for flag in gate.LOCAL_FLAGS]
        cmd = [a.actors / 'redjubjub_history', *args, *flags, mode, *gate.FLAGS, initial, '--note-tree', relay, *SIGNATURE]
    path = a.output / 'worker'
    if a.lane == 'compare':
        invalid = [str(x) for x in cmd]
        invalid.insert(invalid.index(COMPARE), LOCAL)
        r = subprocess.run(invalid, input=b'', capture_output=True, timeout=10, env=env)
        equal((r.returncode, len(r.stdout)), (2, 0), 'conflicting proof owner')
    if a.close_stderr:
        cmd = ['/bin/sh', '-c', 'exec "$@" 2>&-', 'close-stderr', *cmd]
    transport = HistoricalTranscript if branch else gate.Wire
    with transport(path, list(map(str, cmd)), env=env, timeout=a.timeout).open() as channel:
        if short:
            summary = publication(channel, init, original, compare=compare)
        elif fork:
            summary = retained(channel, original, a.inputs / ATTEMPTS, a.advance,
                               init if a.lane == 'selected-retained' else None)
        else:
            summary = installed(channel, original, compare=compare, last=106 if a.lane == 'installed' else 4)
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
