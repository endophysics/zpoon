"""One bounded original-byte actor process per history; retain exact requests and replies."""
import json
import os
from pathlib import Path
import subprocess
import time

from review_transport import load, unique

TARGET = 'historical_branch_probe'


def executables(root):
    def release(package):
        return Path(os.environ.get('CARGO_TARGET_DIR', package / 'target')).resolve() / 'release'
    return (root / 'lean/.lake/build/bin' / TARGET, release(root) / 'sha256-batch',
            release(root) / 'blake2b256-batch', release(root / 'crates/offline-native') / 'historical-canopy-reference')


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def read_rows(path):
    with path.open('rb') as stream:
        return [json.loads(line, object_pairs_hook=unique) for line in stream]


def run(root, command, output, mode, initialize, commands, env=None, *, unavailable_sha=False):
    output.mkdir(parents=True, exist_ok=False)
    init, requests, replies = (output / name for name in ('initialize.jsonl', 'input.jsonl', 'output.jsonl'))
    init.write_bytes(encode(initialize))
    with requests.open('xb') as stream:
        for request in commands:
            stream.write(encode(request))
    sha, blake, native = executables(root)[1:]
    if unavailable_sha:
        # A regular executable cannot also be a directory. Exercise actual
        # transport failure without replacing or disturbing a live provider.
        sha = sha / 'unavailable'
    argv = [*map(str, command), str(sha), str(blake), str(native), str(init), mode]
    started = time.monotonic_ns()
    with requests.open('rb') as source, replies.open('xb') as sink, (output / 'stderr.log').open('xb') as log:
        process = subprocess.run(argv, cwd=root / 'lean', stdin=source, stdout=sink, stderr=log,
                                 env=env, timeout=600, check=False)
    (output / 'launch.json').write_bytes(encode({'argv': argv, 'status': process.returncode,
                                                 'elapsedNs': time.monotonic_ns() - started}))
    if process.returncode:
        raise ValueError(f'{output.name}: branch actor exited {process.returncode}; see {log.name}')
    return consume(output, mode, initialize, commands)


def consume(output, mode, initialize, commands):
    if (output / 'initialize.jsonl').read_bytes() != encode(initialize):
        raise ValueError('branch genesis changed')
    with (output / 'input.jsonl').open('rb') as stream:
        for i, request in enumerate(commands):
            if stream.readline() != encode(request):
                raise ValueError(f'{output.name} request {i} differs')
        if stream.read(1):
            raise ValueError('surplus branch commands')
    launch = load(output / 'launch.json')
    if (type(launch['status']) is not int or launch['status'] != 0 or
            type(launch['elapsedNs']) is not int or launch['elapsedNs'] <= 0 or launch['argv'][-1] != mode):
        raise ValueError(f'{output.name}: missing successful launch')
    rows = read_rows(output / 'output.jsonl')
    if len(rows) != len(commands) + 1 or rows[0]['status'] != 'initialized':
        raise ValueError(f'{output.name}: incomplete actor response')
    return rows


def live(op, generation, owner, response):
    """The owner is part of the completion, not the command's CAS."""
    return dict(op=op, generation=generation, observe=True, blocks=[],
                completion=dict(owner=owner, response=response))
