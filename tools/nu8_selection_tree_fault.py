#!/usr/bin/env python3
"""One reached Sapling exchange in the selector control executable only."""
import json
import os
import signal
import subprocess
import sys
import time


def idle(native, marker, mode):
    """The native checker owns stdin and stdout directly, with no reply proxy."""
    if mode != '--sapling-tree-lines':
        raise ValueError('unexpected idle channel')
    with subprocess.Popen([native, mode]) as child:
        deadline = time.monotonic() + 60
        while not os.path.exists(marker):
            if child.poll() is not None or time.monotonic() >= deadline:
                raise RuntimeError('missing healthy job or retirement trigger')
            time.sleep(0.005)
        child.terminate()
        status = child.wait(timeout=2)
        if status != -signal.SIGTERM:
            raise RuntimeError('unexpected provider exit')
        print(json.dumps({'idleExit': mode, 'nativeStatus': status, 'peerExit': 0}), file=sys.stderr, flush=True)
    return 0


def main(kind, mode):
    if mode != '--sapling-tree-lines' or kind not in ('timeout', 'association', 'refusal'):
        raise ValueError('unexpected fault command')
    line = sys.stdin.buffer.readline(16384)
    if not line.endswith(b'\n'):
        raise ValueError('incomplete operation')
    request, = json.loads(line)
    print(json.dumps({'treeFault': kind, 'pid': os.getpid(), 'input': line.decode()}),
          file=sys.stderr, flush=True)
    if kind == 'refusal':
        return 2
    if kind == 'timeout':
        sys.stdout.write('[')
        sys.stdout.flush()
    else:
        # Valid response shape, wrong owner. The association check must fire
        # before this dummy node can ever be used as a compression answer.
        previous = dict(request, job=request['job'] - 1)
        print(json.dumps([{'request': previous, 'result': '00' * 32}], separators=(',', ':'), sort_keys=True),
              flush=True)
    signal.pause()  # only supervisor retirement can release the child


if __name__ == '__main__':
    if sys.argv[1] == 'idle':
        sys.exit(idle(*sys.argv[2:]))
    sys.exit(main(*sys.argv[1:]))
