#!/usr/bin/env python3
"""Bounded, single-owner transport for a persistent native tree provider.

The native process owns a fresh process group. Only the supervisor's four
reserved non-JSON lines are control messages; JSON interpretation and request
association remain the consumer's responsibility.
"""

import os
import selectors
import signal
import subprocess
import sys
import time

MAX_FRAME = 16 * 1024
CLEANUP_SECONDS = 2.0
MAGIC = {b'!timeout\n', b'!refusal\n', b'!limit\n', b'!transport\n'}


class Failure(Exception):
    def __init__(self, kind):
        self.kind = kind


class Interrupted(Exception):
    pass


def interrupt(_signum, _frame):
    raise Interrupted()


def write_all(fd, data):
    view = memoryview(data)
    while view:
        count = os.write(fd, view)
        if count <= 0:
            raise OSError('short write')
        view = view[count:]


def cleanup(child):
    """Kill the entire original group and reap its leader, or fail closed."""
    ok = True
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    except OSError:
        ok = False
    try:
        child.wait(timeout=CLEANUP_SECONDS)
    except (OSError, subprocess.TimeoutExpired):
        ok = False
    for stream in (child.stdin, child.stdout):
        try:
            stream.close()
        except OSError:
            ok = False
    return ok


def exited_failure(child, deadline):
    # EOF and EPIPE may precede the parent's observation of exit(2).
    remaining = max(0.0, deadline - time.monotonic())
    try:
        status = child.wait(timeout=remaining)
    except subprocess.TimeoutExpired:
        return 'transport'
    return 'refusal' if status == 2 else 'transport'


def exchange(child, request, seconds):
    deadline = time.monotonic() + seconds
    sent = 0
    reply = bytearray()
    with selectors.DefaultSelector() as selector:
        selector.register(child.stdout, selectors.EVENT_READ, 'read')
        selector.register(child.stdin, selectors.EVENT_WRITE, 'write')
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise Failure('timeout')
            events = selector.select(remaining)
            if not events:
                raise Failure('timeout')
            # Read first: an unsolicited response before dispatch is not a reply.
            for key, _ in sorted(events, key=lambda event: event[0].data != 'read'):
                if key.data == 'write':
                    try:
                        sent += os.write(child.stdin.fileno(), memoryview(request)[sent:])
                    except BlockingIOError:
                        continue
                    except (BrokenPipeError, OSError):
                        raise Failure(exited_failure(child, deadline))
                    if sent == len(request):
                        selector.unregister(child.stdin)
                else:
                    try:
                        chunk = os.read(child.stdout.fileno(), MAX_FRAME + 1)
                    except BlockingIOError:
                        continue
                    except OSError:
                        raise Failure('transport')
                    if not chunk:
                        raise Failure(exited_failure(child, deadline))
                    if sent != len(request):
                        raise Failure('transport')
                    reply.extend(chunk)
                    end = reply.find(b'\n')
                    if end >= 0:
                        if end + 1 > MAX_FRAME:
                            raise Failure('limit')
                        if end + 1 != len(reply):
                            raise Failure('transport')
                        # Drain bytes already available, including a second frame.
                        try:
                            extra = os.read(child.stdout.fileno(), 1)
                        except BlockingIOError:
                            extra = None
                        if extra:
                            raise Failure('transport')
                        try:
                            reply.decode('utf-8', 'strict')
                        except UnicodeDecodeError:
                            raise Failure('transport')
                        if bytes(reply) in MAGIC:
                            raise Failure('transport')
                        return bytes(reply)
                    if len(reply) >= MAX_FRAME:
                        raise Failure('limit')


def serve(child, seconds):
    pending = bytearray()
    with selectors.DefaultSelector() as selector:
        selector.register(0, selectors.EVENT_READ, 'input')
        selector.register(child.stdout, selectors.EVENT_READ, 'provider')
        while True:
            end = pending.find(b'\n')
            if end >= 0:
                request = bytes(pending[:end + 1])
                del pending[:end + 1]
                if len(request) > MAX_FRAME:
                    raise Failure('limit')
                if request == b'\n':
                    return True
                # A provider may not speak while there is no outstanding request.
                try:
                    unexpected = os.read(child.stdout.fileno(), 1)
                except BlockingIOError:
                    unexpected = None
                if unexpected is not None:
                    raise Failure('transport' if unexpected else
                                  exited_failure(child, time.monotonic() + seconds))
                write_all(1, exchange(child, request, seconds))
                continue
            if len(pending) >= MAX_FRAME:
                raise Failure('limit')
            events = selector.select()
            # Check the provider before accepting a new request.
            for key, _ in sorted(events, key=lambda event: event[0].data != 'provider'):
                if key.data == 'provider':
                    try:
                        chunk = os.read(child.stdout.fileno(), 1)
                    except BlockingIOError:
                        continue
                    raise Failure('transport' if chunk else
                                  exited_failure(child, time.monotonic() + seconds))
                chunk = os.read(0, MAX_FRAME + 1 - len(pending))
                if not chunk:
                    return False
                pending.extend(chunk)


def main(argv):
    if len(argv) < 4 or argv[-1] not in ('--note-tree-lines', '--sapling-tree-lines'):
        return 1
    try:
        milliseconds = int(argv[1])
        if milliseconds <= 0:
            return 1
        seconds = milliseconds / 1000
        if not 0 < seconds < float('inf'):
            return 1
    except (ValueError, OverflowError):
        return 1
    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(sig, interrupt)
    child = None
    outcome = None
    try:
        child = subprocess.Popen(argv[2:], stdin=subprocess.PIPE,
                                 stdout=subprocess.PIPE,
                                 start_new_session=True, bufsize=0)
        os.set_blocking(child.stdin.fileno(), False)
        os.set_blocking(child.stdout.fileno(), False)
        outcome = 'shutdown' if serve(child, seconds) else None
    except Failure as error:
        outcome = error.kind
    except (OSError, ValueError, Interrupted):
        # A failed launch is also an operational transport failure.
        outcome = 'transport' if child is None else None
    finally:
        # Further termination signals cannot interrupt strict retirement.
        for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            signal.signal(sig, signal.SIG_IGN)
        if child is not None and not cleanup(child):
            outcome = None
    if outcome == 'shutdown':
        return 0
    if outcome is not None:
        try:
            write_all(1, ('!' + outcome + '\n').encode('ascii'))
        except OSError:
            return 1
        return 0
    return 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
