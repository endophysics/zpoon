"""Disposable providers for the compiled NU8 precedence regression."""
import copy
import json
import os
from pathlib import Path
import sys
import time

POOLS = ('sapling', 'orchard')
FOREIGN_JOB = 999999
EXIT = 7


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()


def reissue(template, job):
    result = copy.deepcopy(template)
    result['request']['scope']['job'] = job
    result['response']['request']['scope']['job'] = job
    return result


def reply(action, row):
    if action == 'process':
        return b'', EXIT
    if action == 'malformed':
        return b'not-json\n', 0
    response = copy.deepcopy(row['response'])
    if action == 'foreign':
        response['request']['scope']['job'] = FOREIGN_JOB
    elif action != 'received':
        raise ValueError('unknown fault action')
    return wire(response), 0


def wait_for(paths, deadline):
    while not all(path.is_file() for path in paths):
        if time.monotonic() >= deadline:
            raise TimeoutError('shielded worker rendezvous')
        time.sleep(0.005)


def shielded(native, mode, templates):
    config = json.loads(mode.read_bytes())
    if config is None:
        os.execv(native, [native])
    actions, first = config['actions'], config['first']
    ledger = Path(config['ledger'])
    templates = json.loads(templates.read_bytes())
    for line in sys.stdin.buffer:
        q = json.loads(line)
        slot = POOLS.index(q['pool'])
        row = reissue(templates[slot], q['scope']['job'])
        if q != row['request'] or line != wire(q) or q['scope']['job'] != config['generation']:
            raise ValueError('not the original H603 primitive request')
        started = time.monotonic_ns()
        (ledger / f'{slot}.ready').touch(exist_ok=False)
        if first is not None:
            deadline = time.monotonic() + 5
            wait_for((ledger / '0.ready', ledger / '1.ready'), deadline)
            if slot != first:
                wait_for((ledger / f'{first}.done',), deadline)
                # Separate completed Lean futures, not just Python releases.
                time.sleep(0.35)
        data, code = reply(actions[slot], row)
        with (ledger / f'{slot}.json').open('xb') as f:
            f.write(wire(dict(request=q, stdout=data.decode(), exit=code, startedNs=started,
                              finishedNs=time.monotonic_ns())))
        sys.stdout.buffer.write(data)
        sys.stdout.buffer.flush()
        (ledger / f'{slot}.done').touch(exist_ok=False)
        if code:
            return code
    return 0


def legacy_fault(log):
    if sys.argv[3:] != ['--script-primitive-lines']:
        raise ValueError('unexpected legacy invocation')
    request = json.loads(sys.stdin.buffer.readline())
    with log.open('xb') as f:
        f.write(wire(dict(request=request, exit=EXIT)))
    return EXIT


if __name__ == '__main__':
    if sys.argv[1] == 'legacy-fault':
        sys.exit(legacy_fault(Path(sys.argv[2])))
    if sys.argv[1] != 'shielded' or len(sys.argv) != 5:
        sys.exit('expected shielded native mode templates or legacy-fault log')
    sys.exit(shielded(sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4])))