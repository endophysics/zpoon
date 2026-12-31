"""Bounded one-shot byte transport; exit codes match the recovery exchange.

The caller owns protocol decoding and request/response association.  This
supervisor never interprets a native negative as a transport failure.
"""
import io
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


def copy_exchange(command, chunks, output, timeout=60, stdout_limit=64 * 1024 * 1024,
                  stderr_limit=1024 * 1024, *, cancelled=None, pq=False):
    """Feed from and drain to caller-owned storage, one transport buffer per pipe."""
    try:
        child = spawn(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                      stderr=subprocess.PIPE)
    except OSError:
        return 11
    out = err = 0
    code = 13
    deadline = time.monotonic() + timeout
    try:
        with selectors.DefaultSelector() as sel:
            for pipe in (child.stdin, child.stdout, child.stderr):
                os.set_blocking(pipe.fileno(), False)
            pending = memoryview(next(chunks, b''))
            if pending:
                sel.register(child.stdin, selectors.EVENT_WRITE)
            else:
                child.stdin.close()
            sel.register(child.stdout, selectors.EVENT_READ)
            sel.register(child.stderr, selectors.EVENT_READ)
            while sel.get_map():
                for key, _ in sel.select(remaining(deadline, cancelled)):
                    pipe = key.fileobj
                    if pipe is child.stdin:
                        try:
                            pending = pending[os.write(pipe.fileno(), pending):]
                        except BlockingIOError:
                            continue
                        if not pending:
                            pending = memoryview(next(chunks, b''))
                        if pending:
                            continue
                    else:
                        try:
                            chunk = os.read(pipe.fileno(), CHUNK)
                        except BlockingIOError:
                            continue
                        if chunk:
                            if pipe is child.stdout:
                                out += len(chunk)
                                if out > stdout_limit:
                                    raise OverflowError
                                output.write(chunk)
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
    return code


def exchange(command, data, timeout=60, stdout_limit=64 * 1024 * 1024,
             stderr_limit=1024 * 1024, *, cancelled=None, pq=False):
    view = memoryview(data)
    chunks = (view[pos:pos + CHUNK] for pos in range(0, len(view), CHUNK))
    out = io.BytesIO()
    code = copy_exchange(command, chunks, out, timeout, stdout_limit, stderr_limit,
                         cancelled=cancelled, pq=pq)
    return code, out.getvalue() if code == 0 else b''


def spool_exchange(command, input_path, output_path, *, pq=False, single_json=False, **options):
    """Input and output are distinct caller-owned files. Only exit 0 publishes output."""
    try:
        with open(input_path, 'rb') as source, open(output_path, 'w+b') as target:
            chunks = iter(lambda: source.read(CHUNK), b'')
            code = copy_exchange(command, chunks, target, pq=pq, **options)
            if code == 0 and (pq or single_json):
                # The independently sized PQ/recovery record has a derived reply
                # bound; this is not a bound for a session or batch.
                target.seek(0)
                if not json_line(target.read()):
                    code = 16
            if code:
                target.seek(0)
                target.truncate()
            return code
    except OSError:
        return 13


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


def pq_identity(path, binary, lock, lockfile):
    import hashlib
    try:
        with open(path, 'rb') as exe, open(lockfile, 'rb') as dependencies:
            if (hashlib.file_digest(exe, 'sha256').hexdigest() != binary or
                    hashlib.file_digest(dependencies, 'sha256').hexdigest() != lock):
                return 10
    except OSError:
        return 11
    return 0


def pq_exchange(args, cancelled):
    code = pq_identity(*args)
    if code:
        return code, b''
    path = args[0]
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


def main(args):
    if args and args[0] in ('--spool', '--json-spool'):
        if len(args) < 7:
            return 11
        try:
            timeout_ms, stdout, stderr = map(int, args[1:4])
        except ValueError:
            return 11
        if timeout_ms <= 0 or stdout < 0 or stderr < 0:
            return 11
        return spool_exchange(args[6:], *args[4:6], timeout=timeout_ms / 1000,
                              stdout_limit=stdout, stderr_limit=stderr, cancelled=Peer().cancelled,
                              single_json=args[0] == '--json-spool')
    if args and args[0] == '--pq-spool':
        if len(args) != 8:
            return 11
        try:
            stdout = int(args[1])
        except ValueError:
            return 11
        if stdout < 0:
            return 11
        code = pq_identity(*args[4:])
        if code:
            return code
        return spool_exchange(args[4:5], *args[2:4], timeout=5, stdout_limit=stdout,
                              cancelled=Peer().cancelled, pq=True)

    options = {}
    if args and args[0] == '--limits':
        if len(args) < 5:
            return 11
        try:
            options = {'timeout': int(args[1]) / 1000, 'stdout_limit': int(args[2]),
                       'stderr_limit': int(args[3])}
        except ValueError:
            return 11
        args = args[4:]
    if not args:
        return 11
    peer = Peer()
    if args[0] == '--legacy':
        return legacy_exchange(args[3:], int(args[1]) / 1000, int(args[2]), peer.cancelled)
    if args[0] == '--pq':
        if len(args) != 5:
            return 11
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
    return result


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
