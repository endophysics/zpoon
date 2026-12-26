"""Qualification-only relay of the original pinned native process.

A mode changes one already produced response; it never calculates native
truth. Capture precedes delivery. Non-shielded exchanges pass through intact.
"""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

from nu8_route_compare import digest, require, wire


def info(data):
    return {'sha256': sha256(data).hexdigest(), 'bytes': len(data)}


def write(path, value):
    temporary = path.with_suffix('.tmp')
    temporary.write_bytes(wire(value))
    temporary.rename(path)


def packets(folder):
    return [json.loads(p.read_bytes()) for p in sorted(folder.glob('packet-*.json'))]


def previous(folder, pool, transaction):
    matches = [p for p in packets(folder) if p['request']['pool'] == pool and
               int(p['request']['scope']['ordinal']) == transaction]
    require(len(matches) == 1, 'no unique original replay packet')
    return matches[0]['original']


def intervene(config, q, reply):
    fault = config.get('fault')
    if fault is None or int(q['scope']['ordinal']) != config['transaction']:
        return None, reply
    pool = 'ironwood' if fault in ('replay-labels', 'later-mismatch') else 'orchard'
    if q['pool'] != pool:
        return None, reply
    out = deepcopy(reply)
    if fault == 'stale-reply':
        return fault, previous(Path(config['previous']), 'orchard', config['transaction'])
    if fault == 'missing-binding':
        require(out['calls'].pop()['role'] == 'binding', 'binding fault target')
        return fault, out
    if fault == 'surplus-call':
        require(out['calls'][-1]['role'] == 'binding', 'surplus call target')
        out['calls'].append(out['calls'][-1])
        return fault, out
    index = config['index'] if fault == 'false-to-true' else 0
    rows = [c for c in out['calls'] if c['role'] == 'actionSignature' and c['index'] == index]
    require(len(rows) == 1, 'individual Action fault target')
    call = rows[0]
    if fault == 'replay-labels':
        donor = previous(Path(config['previous']), 'orchard', config['transaction'])
        call['args'] = next(c['args'] for c in donor['calls'] if c['role'] == 'actionSignature' and c['index'] == 0)
    else:
        require(fault in ('false-to-true', 'true-to-false', 'later-mismatch'), 'unknown decision intervention')
        require(call['accepted'] is (fault != 'false-to-true'), 'actual native decision before intervention')
        call['accepted'] = not call['accepted']
    return fault, out


def relay(executable, config_path):
    config = json.loads(config_path.read_bytes())
    folder = Path(config['folder'])
    input_data = sys.stdin.buffer.read()
    started = time.monotonic_ns()
    process = subprocess.run([executable], input=input_data, capture_output=True)
    completed = time.monotonic_ns()
    from_wire = process.stdout
    to_wire = from_wire
    if not process.returncode:
        queries, replies = input_data.splitlines(), from_wire.splitlines(keepends=True)
        require(len(queries) == len(replies), 'unexpected pinned native cardinality')
        out = []
        for query, answer in zip(queries, replies, strict=True):
            q = json.loads(query)
            if not ('bundle' in q and 'scope' in q):
                out.append(answer)
                continue
            reply = json.loads(answer)
            require(reply['request'] == q, 'unexpected pinned native echo')
            fault, delivered = intervene(config, q, reply)
            if config.get('rendezvous') and int(q['scope']['ordinal']) == config['transaction'] and q['pool'] == 'orchard':
                deadline = time.monotonic() + 10
                while not (folder / 'later-ready').exists():
                    if time.monotonic() >= deadline:
                        raise TimeoutError('later speculative native receipt did not complete')
                    time.sleep(0.005)
                # The actual isolated scheduler must also report the later
                # job finishing first, not just this relay's release order.
                time.sleep(0.25)
            released = time.monotonic_ns()
            write(folder / ('packet-' + digest(q) + '.json'),
                  dict(request=q, original=reply, delivered=delivered, fault=fault,
                       startedNs=started, nativeCompletedNs=completed, releaseNs=released))
            if fault == 'later-mismatch' and config.get('rendezvous'):
                (folder / 'later-ready').touch(exist_ok=False)
            out.append(wire(delivered) if fault is not None else answer)
        to_wire = b''.join(out)
    call = sha256(input_data).hexdigest()
    write(folder / ('process-' + call + '.json'),
          {'input': info(input_data), 'stdout': info(from_wire), 'delivered': info(to_wire),
           'stderr': info(process.stderr), 'exit': process.returncode,
           'startedNs': started, 'nativeCompletedNs': completed})
    if process.stderr:
        (folder / ('stderr-' + call)).write_bytes(process.stderr)
        sys.stderr.buffer.write(process.stderr)
    sys.stdout.buffer.write(to_wire)
    return process.returncode


if __name__ == '__main__':
    sys.exit(relay(sys.argv[1], Path(sys.argv[2])))
