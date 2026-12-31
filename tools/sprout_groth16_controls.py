#!/usr/bin/env python3
"""Exercise the installed and retained V4 routes on existing original attempts.

--inputs is the local-action run's inputs directory. --advance is the
unfiltered legacy H599 advance tape from v7-local. No validator state import.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ironwood_authorization_controls as gate
from ironwood_local_controls import ATTEMPTS, equal, frame_with, load_prefix, records, require, rows, tip


LOCAL = '--local-sprout-groth16'
COMPARE = '--compare-sprout-groth16'
SIGNATURE = ('--local-joinsplit-signature', 'modern')


def residual(original, *, compare=False):
    return frame_with(original, [r for r in rows(original) if not gate.removed(r['job']) and
                                 r['job']['kind'] != 2 and (compare or r['job']['kind'] != 5)])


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


def installed(channel, originals, *, compare):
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

    for h in range(1, 5 if compare else 107):
        original = originals[f'h{h}']
        selected = residual(original, compare=compare)
        if h == 4:
            supplied = residual(original, compare=True)
            if compare:
                # Keep the correct job but substitute a genuine different proof observation.
                foreign = next(r['sproutProof'] for r in rows(originals['h101']) if r['job']['kind'] == 5)
                supplied = frame_with(original, [r | {'sproutProof': foreign} if r['job']['kind'] == 5 else r
                                                 for r in rows(supplied)])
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


def retained(channel, originals, attempts, advance):
    current = channel.ask()
    equal((current['status'], current['sproutGroth16Mode'], current['joinSplitSignatureMode']),
          ('initialized', 'local', 'local'), 'selected retained session')
    expected = []

    def step(op, blocks, *, observe=False, **fields):
        nonlocal current
        current = channel.ask(dict(op=op, blocks=blocks, generation=current['generation'],
                                   observe=observe, **fields), retain=observe or op != 'advance')
        return current

    def resume(owner, frame):
        return step('resume', [], completion=dict(owner=owner, response=frame))

    for h in range(1, 429):
        original = originals[f'h{h}']
        frame = residual(original)
        if h == 106:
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
            resume(prepare(), frame)
        else:
            step('advance', [frame], observe=h == 428)
        equal((current['status'], current['height'], current['tip']), ('ok', h, tip(original)), f'prefix H{h}')
        if inventory(original):
            expected.append((current['generation'], original))

    chosen = [f for f in records(attempts) if f['request']['id'] in ('h431', 'h432')]
    triple, continuation = chosen
    alternative = [originals['h429'], originals['h430'], triple]
    anchor = next(r['anchorTrace'] for r in rows(triple) if r['job']['kind'] == 8)
    equal([x['joinSplitIndex'] for x in anchor], [0, 1, 2], 'three original JoinSplits')
    equal((anchor[2]['inputRoot'], anchor[2]['inputFrontier']),
          (anchor[0]['outputRoot'], anchor[0]['outputFrontier']), 'same-transaction interstitial consumption')
    require(anchor[1]['outputRoot'] != anchor[2]['inputRoot'], 'interstitial fixture must distinguish origins')
    canonical = [frame['blocks'][0] for frame in records(advance)
                 if 428 <= frame['generation'] <= 480]
    equal(len(canonical), 53, 'original NU7 crossing suffix')
    require(tip(canonical[0]) != tip(alternative[0]), 'missing competing sibling')
    old = step('advance', [residual(canonical[0])], observe=True)
    equal((old['status'], old['tip']), ('ok', tip(canonical[0])), 'incumbent')
    undo = [old['head']]
    attempted = [residual(b) for b in alternative]
    bad = step('switch', [*attempted[:2], residual(triple, compare=True)], undo=undo, observe=True)
    equal((bad['status'], bad['progress'], bad['tip'], bad['state'], bad['head']),
          ('refused', 2, old['tip'], old['state'], old['head']), 'failed private suffix discarded')
    active = step('switch', attempted, undo=undo, observe=True)
    equal((active['status'], active['progress'], active['tip']), ('ok', 3, tip(triple)), 'active V4 replacement')
    expected.append((active['generation'], triple))
    for k in ('sproutNullifiers', 'sproutAnchors'):
        require(active['state']['maps'][k] != old['state']['maps'][k], 'missing installed change: ' + k)
    child = step('advance', [residual(continuation)], observe=True)
    equal((child['status'], child['tip']), ('ok', tip(continuation)), 'continued from replacement')
    # Rewind the four newly issued edges, not the failed or displaced ones.
    rewind = list(range(child['head'], child['head'] - 4, -1))
    frozen = step('switch', [residual(f) for f in canonical[:-1]], undo=rewind, observe=True)
    equal((frozen['status'], frozen['height'], frozen['tip']), ('ok', 480, tip(canonical[-2])), 'NU7 freeze')
    following = step('advance', [residual(canonical[-1])], observe=True)
    equal((following['status'], following['tip']), ('ok', tip(canonical[-1])), 'post-freeze continuation')
    for k in ('sproutNullifiers', 'sproutAnchors'):
        equal(frozen['state']['maps'][k], old['state']['maps'][k], 'removed sibling inventory: ' + k)
        equal(following['state']['maps'][k], frozen['state']['maps'][k], 'frozen projection: ' + k)
    return expected, dict(active=active['tip'], height=following['height'], tip=following['tip'],
                          lateRefusal=bad['code'], interstitial=len(anchor))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs', 'bins', 'actors', 'output', 'advance'):
        p.add_argument('--' + name, type=lambda s: Path(s).resolve(), required=name != 'advance')
    p.add_argument('--lane', choices=('installed', 'compare', 'retained'), required=True)
    p.add_argument('--timeout', type=int, default=900)
    a = p.parse_args()
    if a.lane == 'retained' and a.advance is None:
        p.error('retained requires --advance')
    init, original = load_prefix(a.inputs, 430 if a.lane == 'retained' else 106)
    equal(init['consensus']['activations']['nu7'], 480, 'original freeze deployment')
    a.output.mkdir()
    relay = a.output / 'residual-native'
    relay.write_text(gate.GATE)
    relay.chmod(0o755)
    env = dict(os.environ, ZPOON_ACTION_NATIVE=str(a.bins / 'historical-canopy-reference'),
               ZPOON_ACTION_GATE_LOG=str(a.output / 'native-operations.txt'), LEAN_NUM_THREADS='2')
    args = [a.bins / 'sha256-batch', a.bins / 'blake2b256-batch']
    initial = a.inputs / gate.FIXTURES / 'initialize.jsonl'
    if a.lane == 'retained':
        cmd = [a.actors / 'pedersen_branch', *args, relay, initial, 'local', *gate.LOCAL_FLAGS, LOCAL, *SIGNATURE]
    else:
        cmd = [a.actors / 'redjubjub_history', *args, *gate.LOCAL_FLAGS, COMPARE if a.lane == 'compare' else LOCAL,
               *gate.FLAGS, initial, '--note-tree', relay, *SIGNATURE]
    path = a.output / 'worker'
    if a.lane == 'compare':
        invalid = [str(x) for x in cmd]
        invalid.insert(invalid.index(COMPARE), LOCAL)
        r = subprocess.run(invalid, input=b'', capture_output=True, timeout=10, env=env)
        equal((r.returncode, len(r.stdout)), (2, 0), 'conflicting proof owner')
    with gate.Wire(path, list(map(str, cmd)), env=env, timeout=a.timeout).open() as channel:
        if a.lane == 'retained':
            expected, summary = retained(channel, original, a.inputs / ATTEMPTS, a.advance)
        else:
            summary = installed(channel, original, compare=a.lane == 'compare')
    if a.lane == 'retained':
        trace = [r for r in records(path / 'stderr') if r.get('sproutGroth16Proofs')]
        equal([r['issued'] for r in trace], [g for g, _ in expected], 'issued and finished proof sites')
        for r, (_, frame) in zip(trace, expected, strict=True):
            completed(r, frame)
        summary['proofs'] = sum(len(r['sproutGroth16Proofs']) for r in trace)
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
