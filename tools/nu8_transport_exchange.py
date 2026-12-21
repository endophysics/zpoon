"""Bounded one-shot byte transport; exit codes match the recovery exchange.

The caller owns protocol decoding and request/response association.  This
supervisor never interprets a native negative as a transport failure.
"""
import os
import selectors
import signal
import subprocess
import sys
import time


def exchange(command, data, timeout=60, stdout_limit=64 * 1024 * 1024,
             stderr_limit=1024 * 1024):
    try:
        child = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, start_new_session=True)
    except OSError:
        return 11, b''
    sel = selectors.DefaultSelector()
    out = bytearray()
    err = 0
    pos = 0
    code = 13
    deadline = time.monotonic() + timeout
    try:
        for pipe in (child.stdin, child.stdout, child.stderr):
            os.set_blocking(pipe.fileno(), False)
        if data:
            sel.register(child.stdin, selectors.EVENT_WRITE)
        else:
            child.stdin.close()
        sel.register(child.stdout, selectors.EVENT_READ)
        sel.register(child.stderr, selectors.EVENT_READ)
        while sel.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                code = 12
                break
            for key, _ in sel.select(remaining):
                pipe = key.fileobj
                if pipe is child.stdin:
                    pos += os.write(pipe.fileno(), memoryview(data)[pos:pos + 65536])
                    if pos == len(data):
                        sel.unregister(pipe)
                        pipe.close()
                else:
                    chunk = os.read(pipe.fileno(), 65536)
                    if not chunk:
                        sel.unregister(pipe)
                        pipe.close()
                    elif pipe is child.stdout:
                        if len(out) + len(chunk) > stdout_limit:
                            code = 14
                            break
                        out.extend(chunk)
                    else:
                        err += len(chunk)
                        if err > stderr_limit:
                            code = 14
                            break
            else:
                continue
            break
        else:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                code = 12
            else:
                try:
                    status = child.wait(timeout=remaining)
                    code = 0 if status == 0 and not err else 13
                except subprocess.TimeoutExpired:
                    code = 12
    except OSError:
        code = 13
    finally:
        sel.close()
        if code:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        child.wait()
        for pipe in (child.stdin, child.stdout, child.stderr):
            if not pipe.closed:
                pipe.close()
    return code, bytes(out) if code == 0 else b''


if __name__ == '__main__':
    args = sys.argv[1:]
    options = {}
    if args and args[0] == '--limits':
        if len(args) < 5:
            sys.exit(11)
        try:
            options = {'timeout': int(args[1]) / 1000, 'stdout_limit': int(args[2]),
                       'stderr_limit': int(args[3])}
        except ValueError:
            sys.exit(11)
        args = args[4:]
    if not args:
        sys.exit(11)
    result, output = exchange(args, sys.stdin.buffer.read(), **options)
    if result == 0:
        sys.stdout.buffer.write(output)
    sys.exit(result)
