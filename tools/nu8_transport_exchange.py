"""Bounded one-shot byte transport; exit codes match the recovery exchange.

The caller owns protocol decoding and request/response association.  This
supervisor never interprets a native negative as a transport failure.
"""
import os
import select
import selectors
import signal
import stat
import subprocess
import sys
import time


CHUNK = 65536
CHECK = 0.05
RETIRE_SECONDS = 1
CANCELLED = 15
RETIREMENT_FAILED = 17


class Cancelled(Exception):
    pass


def spawn(command, **streams):
    if not (sys.platform == 'darwin' or
            (sys.platform == 'linux' and os.path.exists('/proc/self/stat'))):
        raise OSError('process group retirement unavailable')
    return subprocess.Popen(command, start_new_session=True, **streams)


def remaining(deadline, cancelled):
    if cancelled is not None and cancelled():
        raise Cancelled
    delay = deadline - time.monotonic()
    if delay <= 0:
        raise TimeoutError
    return delay if cancelled is None else min(delay, CHECK)


def wait_exited(child, deadline, cancelled):
    """Observe exit without reaping: the leader reserves the group ID."""
    if sys.platform == 'darwin':
        # NOTE_EXIT also works on older Darwin Pythons without os.waitid.
        listener = select.kqueue()
        event = select.kevent(child.pid, filter=select.KQ_FILTER_PROC,
                              flags=select.KQ_EV_ADD | select.KQ_EV_ONESHOT,
                              fflags=select.KQ_NOTE_EXIT)
        try:
            while not listener.control([event] if event is not None else None, 1,
                                       remaining(deadline, cancelled)):
                event = None
        except ProcessLookupError:
            # The direct child is already a zombie, not a recycled PID.
            pass
        finally:
            listener.close()
    else:
        pause = 0.001
        while True:
            delay = remaining(deadline, cancelled)
            if os.waitid(os.P_PID, child.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT):
                break
            time.sleep(min(pause, delay))
            pause = min(pause * 2, 0.01)


def linux_group_live(pgid):
    # Linux killpg counts zombies as success. Inspect only process state and
    # group membership; arbitrary process names are neither matched nor signaled.
    with os.scandir('/proc') as entries:
        for entry in entries:
            if not entry.name.isdecimal():
                continue
            try:
                with open(entry.path + '/stat', 'rb') as f:
                    fields = f.read().rsplit(b')', 1)[1].split(None, 3)
            except (FileNotFoundError, ProcessLookupError, PermissionError):
                continue
            if int(fields[2]) == pgid and fields[0] not in (b'Z', b'X'):
                return True
    return False


def retire(child):
    """Kill a private same-credential group before releasing its leader PID.

    Repeated group kills cover descendants forked during a signal pass. Exited
    descendants are reaped by the OS adopter; only our direct child is ours to
    wait on. An unretirable group is a transport failure, never a successful
    response. No signals are sent to the numeric group ID after wait().
    """
    deadline = time.monotonic() + RETIRE_SECONDS
    drained = False
    try:
        while True:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                drained = True
                break
            except PermissionError:
                if sys.platform != 'darwin':
                    break
                # Darwin exempts dead processes in killpg. With our private
                # same-credential group, EPERM means no signalable member.
                drained = True
                break
            if sys.platform == 'linux' and not linux_group_live(child.pid):
                drained = True
                break
            delay = deadline - time.monotonic()
            if delay <= 0:
                break
            time.sleep(min(0.002, delay))
    except OSError:
        pass
    finally:
        try:
            child.wait(timeout=max(0, deadline - time.monotonic()))
        except subprocess.TimeoutExpired:
            drained = False
        finally:
            for pipe in (child.stdin, child.stdout, child.stderr):
                if pipe is not None:
                    pipe.close()
    return drained


class Peer:
    """Defer signals so spawning the provider cannot race unwinding."""
    def __init__(self):
        self.parent = os.getppid()
        self.stopped = False
        self.pipe = None
        if stat.S_ISFIFO(os.fstat(1).st_mode):
            if sys.platform == 'darwin':
                self.pipe = select.kqueue()
                self.pipe.control([select.kevent(1, filter=select.KQ_FILTER_WRITE,
                                  flags=select.KQ_EV_ADD | select.KQ_EV_CLEAR)], 0, 0)
            else:
                self.pipe = select.poll()
                self.pipe.register(1, 0)
        for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            signal.signal(sig, self.stop)

    def stop(self, *_):
        self.stopped = True

    def cancelled(self):
        if self.stopped or os.getppid() != self.parent:
            return True
        if self.pipe is None:
            return False
        if sys.platform == 'darwin':
            return any(e.flags & select.KQ_EV_EOF for e in self.pipe.control(None, 1, 0))
        return bool(self.pipe.poll(0))


def exchange(command, data, timeout=60, stdout_limit=64 * 1024 * 1024,
             stderr_limit=1024 * 1024, *, cancelled=None, pq=False):
    try:
        child = spawn(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                      stderr=subprocess.PIPE)
    except OSError:
        return 11, b''
    data = memoryview(data)
    out = bytearray()
    err = 0
    pos = 0
    code = 13
    deadline = time.monotonic() + timeout
    try:
        with selectors.DefaultSelector() as sel:
            for pipe in (child.stdin, child.stdout, child.stderr):
                os.set_blocking(pipe.fileno(), False)
            if data:
                sel.register(child.stdin, selectors.EVENT_WRITE)
            else:
                child.stdin.close()
            sel.register(child.stdout, selectors.EVENT_READ)
            sel.register(child.stderr, selectors.EVENT_READ)
            while sel.get_map():
                for key, _ in sel.select(remaining(deadline, cancelled)):
                    pipe = key.fileobj
                    if pipe is child.stdin:
                        pos += os.write(pipe.fileno(), data[pos:pos + CHUNK])
                        if pos < len(data):
                            continue
                    else:
                        chunk = os.read(pipe.fileno(), CHUNK)
                        if chunk:
                            if pipe is child.stdout:
                                if len(out) + len(chunk) > stdout_limit:
                                    raise OverflowError
                                out.extend(chunk)
                            else:
                                if pq:
                                    raise OSError('PQ worker wrote stderr')
                                err += len(chunk)
                                if err > stderr_limit:
                                    raise OverflowError
                            continue
                    sel.unregister(pipe)
                    pipe.close()
        wait_exited(child, deadline, cancelled)
        code = 0 if not err else 13
    except TimeoutError:
        code = 12
    except OverflowError:
        code = 14
    except Cancelled:
        code = CANCELLED
    except OSError:
        code = 13
    finally:
        if not retire(child):
            code = RETIREMENT_FAILED
    if code == 0:
        status = child.returncode
        if pq and status in (-signal.SIGINT, -signal.SIGTERM, -signal.SIGKILL):
            code = CANCELLED
        elif status != 0:
            code = 13
    return code, bytes(out) if code == 0 else b''


def unique(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError('duplicate provider field')
    return result


def json_line(output):
    import json
    if not output.endswith(b'\n') or output.count(b'\n') != 1:
        return False
    try:
        json.loads(output.decode('utf-8'), object_pairs_hook=unique)
    except (ValueError, RecursionError):
        return False
    return True


def pq_exchange(args, cancelled):
    import hashlib
    path, binary, lock, lockfile = args
    try:
        with open(path, 'rb') as exe, open(lockfile, 'rb') as dependencies:
            if (hashlib.file_digest(exe, 'sha256').hexdigest() != binary or
                    hashlib.file_digest(dependencies, 'sha256').hexdigest() != lock):
                return 10, b''
    except OSError:
        return 11, b''
    code, output = exchange([path], sys.stdin.buffer.read(), timeout=5,
                            stdout_limit=33554432, cancelled=cancelled, pq=True)
    return (16, b'') if code == 0 and not json_line(output) else (code, output)


def legacy_exchange(command, timeout, limit, cancelled):
    """Keep the historical sequential LF protocol, with one owned group."""
    try:
        child = spawn(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    except OSError:
        return 11

    def wait_ready(fd, write, deadline, watching_client=False):
        while True:
            reads = ([0] if watching_client else []) + ([] if write else [fd])
            ready, writable, _ = select.select(reads, [fd] if write else [], [],
                                               remaining(deadline, cancelled))
            if watching_client and 0 in ready:
                # The Lean client cannot send another request before the
                # current reply. EOF is abandonment, not native failure.
                if not os.read(0, 1):
                    raise Cancelled
                raise ValueError('pipelined legacy requests')
            if fd in ready or fd in writable:
                return

    def write_all(fd, data, deadline, watching_client=False):
        data = memoryview(data)
        while data:
            wait_ready(fd, True, deadline, watching_client)
            data = data[os.write(fd, data[:CHUNK]):]

    def read_frame(fd, pending, deadline, watching_client=False):
        offset = 0
        while True:
            lf = pending.find(b'\n', offset)
            if lf >= 0:
                if lf >= limit:
                    raise OverflowError
                return lf + 1
            if len(pending) >= limit:
                raise OverflowError
            offset = len(pending)
            wait_ready(fd, False, deadline, watching_client)
            chunk = os.read(fd, CHUNK)
            if not chunk:
                if pending:
                    raise ValueError('truncated legacy frame')
                return 0
            pending.extend(chunk)

    code = 13
    eof = False
    try:
        for fd in (0, 1, child.stdin.fileno(), child.stdout.fileno()):
            os.set_blocking(fd, False)
        write_all(1, b'READY\n', time.monotonic() + timeout)
        requests = bytearray()
        replies = bytearray()
        while True:
            wait_ready(0, False, float('inf'))
            deadline = time.monotonic() + timeout
            size = read_frame(0, requests, deadline)
            if not size:
                code = 0
                break
            write_all(child.stdin.fileno(), memoryview(requests)[:size], deadline, True)
            del requests[:size]
            size = read_frame(child.stdout.fileno(), replies, deadline, True)
            if not size:
                # Keep the older distinction for a provider's explicit exit 2.
                # A worker may close stdout without exiting; don't wait forever.
                try:
                    wait_exited(child, min(deadline, time.monotonic() + CHECK), cancelled)
                    eof = True
                except TimeoutError:
                    pass
                break
            write_all(1, memoryview(replies)[:size], deadline)
            del replies[:size]
    except Cancelled:
        code = CANCELLED
    except TimeoutError:
        code = 12
    except OverflowError:
        code = 14
    except ValueError:
        code = 16
    except OSError:
        code = 13
    finally:
        if not retire(child):
            code = RETIREMENT_FAILED
    return 2 if eof and child.returncode == 2 and code == 13 else code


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
    peer = Peer()
    if args[0] == '--legacy':
        sys.exit(legacy_exchange(args[3:], int(args[1]) / 1000, int(args[2]), peer.cancelled))
    if args[0] == '--pq':
        result, output = pq_exchange(args[1:], peer.cancelled)
    else:
        result, output = exchange(args, sys.stdin.buffer.read(), cancelled=peer.cancelled, **options)
    if result == 0:
        try:
            sys.stdout.buffer.write(output)
            sys.stdout.buffer.flush()
        except BrokenPipeError:
            # The group was already retired when the peer abandoned delivery.
            os._exit(CANCELLED)
    sys.exit(result)
