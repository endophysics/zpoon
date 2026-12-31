#!/usr/bin/env python3
"""Focused compiled NU8 report and command controls (not an actor campaign)."""
import argparse
import json
from pathlib import Path
import struct

from bonsai_programs import LOCK, PROFILE, ROOT
from bonsai_session import MAX_FRAME, READ_BYTES, Session
from nu8_acceptance_exact import exact
import nu8_acceptance_projection as projection
from nu8_reports import FRAME_BYTES, PAYLOAD_BYTES, report_file, require
from nu8_selection_scenarios import header_hash, wire
from observations import sha256


def recorded(session):
    require(session.outcome is not None, 'expected a compiled report-v1 producer')
    return {'outcome': session.outcome, 'highWater': session.high_water}


def source(path):
    raw = path.read_bytes()
    return raw, dict(sourceHex=raw.hex(), receivedAt=struct.unpack_from('<I', raw, 100)[0])


def owner(reply):
    return {k: reply[k] for k in ('session', 'generation')}


def growth(args):
    prefix = args.inputs / 'Prefix-complete'
    raw, candidate = source(args.block)
    predecessors = [source(args.inputs / 'MixedFixtures' / f'h{height}.raw')[1] for height in range(600, 603)]
    frame_limit = len(candidate['sourceHex']) + 192
    command = [args.worker, '--frame-bytes', str(frame_limit), '--legacy-h600',
               ROOT / PROFILE, prefix / 'initialize.jsonl', prefix / 'advance.jsonl',
               args.sha, args.blake, args.native, args.pq, sha256(args.pq), sha256(LOCK), args.shielded]
    path = args.output / 'responses.jsonl'
    observations = []
    with Session(command, stdout_path=path, stderr_path=args.output / 'diagnostics.log',
                 stdin_path=args.output / 'requests.jsonl') as worker:
        start = worker.receive()
        require(start['status'] == 'initialized' and start['height'] == 599, 'checked H599 startup')
        observations.append(recorded(worker))
        # The same valid candidates cannot fit one old aggregate input frame.
        # This is an explicit caller transport refusal, not consensus invalidity.
        aggregate = wire(dict(owner(start), op='switch', detach=[], blocks=[*predecessors, candidate]))
        require(len(aggregate) > frame_limit, 'fixture does not cross the chosen aggregate frame bound')
        worker.send_bytes(aggregate)
        del aggregate
        refused = worker.receive()
        require(refused['status'] == 'operational' and not worker.outcome['committed']
                and refused['progress'] == 0 and not refused['attempts'], 'aggregate frame refused before validation')
        exact(refused['observed'], start['observed'], 'physical input refusal preserves every state coordinate')
        observations.append(recorded(worker))

        prev = worker.exchange_json(dict(owner(refused), op='switch', detach=[], blocks=predecessors))
        require(prev['status'] == 'ok' and prev['height'] == 602 and prev['progress'] == 3
                and worker.outcome['committed'], 'checked H600–H602 ancestry')
        observations.append(recorded(worker))

        scope = owner(prev)
        block = wire(dict(scope, op='switchBlock', block=candidate))
        # Split within the hex leaf, not at a JSON or line boundary.
        midpoint = block.index(b'"sourceHex":"') + len(b'"sourceHex":"') + 731
        require(raw[4:36][::-1].hex() == prev['observed']['historical']['snapshot'][0]['state']['tip'],
                'growth candidate builds on the checked H602')
        worker.send(wire(dict(scope, op='switchBegin')))
        worker.send_bytes(block[:midpoint])
        worker.send_bytes(memoryview(block)[midpoint:])
        del block
        cancelled = worker.exchange(wire(dict(scope, op='switchCancel')))
        require(cancelled['status'] == 'cancelled' and not worker.outcome['committed']
                and cancelled['progress'] == 0 and cancelled['height'] == 602,
                'staged cancellation never publishes')
        cancel_observation = worker.exchange_json(dict(owner(cancelled), op='observe'))
        exact(cancel_observation['observed'], prev['observed'], 'all coordinates after cancelled staging')
        observations.append(recorded(worker))

        next_row = worker.exchange_json(dict(owner(cancel_observation), op='switch', detach=[], blocks=[candidate]))
        require(next_row['status'] == 'ok' and next_row['height'] == 603 and next_row['progress'] == 1
                and worker.outcome['committed'], 'large original H603 sibling committed after cancellation')
        require(worker.high_water['inputFrameBytes'] == len(wire(dict(owner(cancel_observation),
                op='switchBlock', block=candidate))), 'actual largest staged physical command')
        observations.append(recorded(worker))
        check = worker.exchange_json(dict(owner(next_row), op='observe'))
        require(not worker.outcome['committed'], 'observation does not republish')
        exact(check['observed'], next_row['observed'], 'independent invocation repeats the complete installed state')
        observations.append(recorded(worker))
        worker.finish()
        stats = worker.observation

    state = next_row['observed']
    historical = state['historical']
    tip = header_hash(raw)
    exact(historical['maps']['prefix'][-1], [603, {'height': 603, 'blockHash': tip, 'rawSha256': sha256(args.block)}],
          'original-dependent installed prefix')
    parent = prev['observed']
    installed, transactions, _, _ = projection._project_transactions(
        parent['entries'], projection._parsed(raw), 603, projection._anchor_sets(parent['historical']))
    large = max((o for o in transactions[0][2] if o['kind'] == 'legacy'), key=lambda o: len(o['script']))
    script = large['script']
    require(len(script) >= 2 * 1_900_000 and not projection.coins._eligible(large),
            'not a large skipped-output case')
    skipped = sum(int(o['value']) for row in transactions for o in row[2] if not projection.coins._eligible(o))
    require(skipped >= int(large['value']) > 0, 'large output contributes to original skipped value')

    expected = projection._table(installed)
    for coin in state['entries']:
        require(coin['payload'].get('scriptPubKey') != script, 'large output became a typed UTXO')
        exact(coin, expected.pop((coin['hash'], coin['index']), None), 'independently projected typed UTXO')
    exact(expected, {}, 'omitted typed UTXOs')
    expected = {tuple(key): value for key, value in projection._legacy_map(installed)}
    for key, coin in historical['maps']['utxos']:
        require(coin['scriptPubKey'] != script, 'large output became a historical UTXO')
        exact(coin, expected.pop(tuple(key), None), 'independently projected historical UTXO')
    exact(expected, {}, 'omitted historical UTXOs')

    money = next_row['monetary']
    edge = money['modernEdges'][-1]
    exact([edge['height'], edge['block'], edge['fingerprint'], edge['skippedOutputValue'],
           money['modernSkippedOutputValue'] - prev['monetary']['modernSkippedOutputValue']],
          [603, tip, sha256(args.block), skipped, skipped], 'source-bound skipped-output accounting')
    exact(check['monetary'], money, 'observation repeats full installed monetary report')
    selected = money['selected']
    meta = historical['snapshot'][0]['state']
    previous = parent['historical']['snapshot'][0]['state']
    expected_transparent = previous['transparentValueBalance'] + sum(
        sum(int(o['value']) for o in row[2]) - sum(int(i['value']) for i in row[1]) for row in transactions)
    exact(selected, {'height': 603, 'tip': tip, 'profile': meta['profileSha256'],
         'typedCoinValue': sum(c['payload']['value'] for c in installed), 'transparent': expected_transparent,
         'frozenSprout': meta['sproutValueBalance'], 'sapling': meta['saplingValueBalance'],
         'orchard': meta['orchardValueBalance'], 'ironwood': meta['ironwoodValueBalance'],
         'deferred': meta['deferredValueBalance'], 'fdldf': state['fdldf'], 'storedReserve': meta['nsmValueBalance']},
          'installed public ledger and independently projected typed inventory')
    return {'scope': 'accepted original replay and large skipped-output H603 sibling', 'block': sha256(args.block),
            'height': 603, 'scriptBytes': len(script) // 2, 'skippedOutputValue': skipped,
            'fragmentBoundaryBytes': midpoint, 'physicalCommandLimit': frame_limit,
            'observations': observations, 'supervisor': stats}


def supplied(args):
    # The supplied-state producer is a Lean fixture, not an accepted history.
    command = args.producer
    if command and command[0] == '--':
        command = command[1:]
    require(bool(command), 'missing compiled supplied-state producer')
    raw = args.output / 'responses.jsonl'
    with Session(command, stdout_path=raw, stderr_path=args.output / 'diagnostics.log') as worker:
        body = worker.receive()
        live = recorded(worker)
        worker.finish()
        metrics = worker.observation
        require(worker.last_report.logical_bytes > MAX_FRAME, 'must cross the former logical frame cap')
    offline, = report_file(raw)
    exact(offline.body, body, 'every supplied state coordinate survives both live and offline decoding')
    state = body['observed']
    old = state['historical']
    exact([body['basis'], body['height'], body['issued'], body['attempts'], state['fdldf']],
          ['supplied-state', 81, [], [], 0], 'supplied historical observation, not an accepted history')
    entries = state['entries']
    script = 'a6' * (1024 * 1024)
    require(len(entries) == len(old['maps']['utxos']) == 12, 'supplied typed/historical inventory size')
    for index, (typed, (key, coin)) in enumerate(zip(entries, old['maps']['utxos'], strict=True), 1):
        exact([typed['index'], typed['payload'], coin['index'], coin['scriptPubKey'], key],
              [index, {'kind': 'legacy', 'value': 13 - index, 'scriptPubKey': script},
               index, script, ['00' * 32, index]], 'full independently specified supplied outpoint and script')
    balances = body['monetary']['selected']
    exact([balances[k] for k in ('typedCoinValue', 'transparent', 'frozenSprout', 'sapling',
                                   'orchard', 'ironwood', 'deferred', 'fdldf', 'storedReserve')],
          [78, 78, 19, 6, 7, 0, 8, 0, 100], 'all supplied public monetary coordinates')
    require(live['highWater']['outputPayloadBytes'] <= PAYLOAD_BYTES
            and metrics['stdoutBufferBytes'] <= READ_BYTES + FRAME_BYTES, 'bounded streamed buffer occupancy')
    return {'scope': 'compiled supplied state only; not accepted history', 'logicalBytes': offline.logical_bytes,
            'typedEntries': len(entries), **live, 'supervisor': metrics}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest='operation', required=True)
    g = commands.add_parser('growth')
    for flag in ('inputs', 'output', 'worker', 'sha', 'blake', 'native', 'pq', 'shielded', 'block'):
        g.add_argument('--' + flag, type=Path, required=True)
    s = commands.add_parser('supplied')
    s.add_argument('--output', type=Path, required=True)
    s.add_argument('producer', nargs=argparse.REMAINDER)
    args = p.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    result = (growth if args.operation == 'growth' else supplied)(args)
    text = json.dumps(result, indent=2) + '\n'
    (args.output / 'summary.json').write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
