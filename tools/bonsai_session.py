"""Bounded JSON-line sessions with exact byte captures and process-group cleanup."""
import math
import os
from pathlib import Path
import selectors
import signal
import subprocess
import threading
import time

from v7_digest_json import loads

ROOT = Path(__file__).resolve().parents[1]
# Retained runs are around 14 MiB; individual state replies can be several MiB.
MAX_FRAME = 64 * 1024 * 1024
MAX_STDOUT = 256 * 1024 * 1024
MAX_STDERR = 16 * 1024 * 1024


class ProtocolError(ValueError):
    """Operational failure, never a worker's semantic rejection."""


def _cancel(signum, frame):
    # Raise through the context manager: the worker is in a separate session.
    raise ProtocolError('worker session cancelled')


class Session:
    def __init__(self, argv, *, cwd=ROOT, timeout=1800, step_timeout=300,
                 stdout_path=None, stderr_path=None):
        if not all(math.isfinite(t) and t > 0 for t in (timeout, step_timeout)):
            raise ValueError('timeouts must be finite and positive')
        self.argv, self.cwd = argv, cwd
        self.timeout, self.step_timeout = timeout, step_timeout
        self.paths = (stdout_path, stderr_path)
        self.proc = None
        self.selector = None
        self.files = []
        self.buffer = bytearray()
        self.stderr = bytearray()
        self.stdout_size = 0
        self.eof = set()
        self.handles_term = False

    def __enter__(self):
        try:
            for path in self.paths:
                self.files.append(open(path, 'wb') if path is not None else None)
            self.proc = subprocess.Popen([str(x) for x in self.argv], cwd=self.cwd,
                                         stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, start_new_session=True,
                                         bufsize=0)
            if (threading.current_thread() is threading.main_thread()
                    and signal.getsignal(signal.SIGTERM) == signal.SIG_DFL):
                signal.signal(signal.SIGTERM, _cancel)
                self.handles_term = True
            self.deadline = time.monotonic() + self.timeout
            self.selector = selectors.DefaultSelector()
            for name in ('stdout', 'stderr'):
                pipe = getattr(self.proc, name)
                os.set_blocking(pipe.fileno(), False)
                self.selector.register(pipe, selectors.EVENT_READ, name)
            os.set_blocking(self.proc.stdin.fileno(), False)
            return self
        except BaseException:
            self._cleanup()
            raise

    def _limit(self):
        return min(self.deadline, time.monotonic() + self.step_timeout)

    def _read(self, key, *, enforce=True):
        name = key.data
        try:
            data = os.read(key.fd, 65536)
        except BlockingIOError:
            return
        if not data:
            self.selector.unregister(key.fileobj)
            self.eof.add(name)
            return
        if name == 'stdout':
            self.stdout_size += len(data)
            if self.files[0]:
                self.files[0].write(data)
            self.buffer.extend(data)
            if enforce and self.stdout_size > MAX_STDOUT:
                raise ProtocolError('stdout output limit exceeded')
        else:
            if self.files[1]:
                self.files[1].write(data)
            self.stderr.extend(data)
            if enforce and len(self.stderr) > MAX_STDERR:
                raise ProtocolError('stderr output limit exceeded')

    def _poll(self, deadline, write=None):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise ProtocolError('worker timeout')
        if write is not None:
            self.selector.register(self.proc.stdin, selectors.EVENT_WRITE, 'stdin')
        try:
            events = self.selector.select(remaining)
            if not events:
                raise ProtocolError('worker timeout')
            writable = False
            for key, _ in events:
                if key.data == 'stdin':
                    writable = True
                else:
                    self._read(key)
            return writable
        finally:
            if write is not None:
                self.selector.unregister(self.proc.stdin)

    def _send(self, wire, deadline):
        if not isinstance(wire, bytes) or not wire.endswith(b'\n') or wire.count(b'\n') != 1:
            raise ValueError('request must be one LF-terminated byte frame')
        if self.proc.stdin.closed:
            raise ProtocolError('worker stdin closed')
        view = memoryview(wire)
        while view:
            if self._poll(deadline, write=True):
                try:
                    n = os.write(self.proc.stdin.fileno(), view)
                except BrokenPipeError as exc:
                    raise ProtocolError('worker stdin broken pipe') from exc
                view = view[n:]

    def send(self, wire):
        self._send(wire, self._limit())

    def _receive(self, deadline):
        offset = 0
        while True:
            if time.monotonic() >= deadline:
                raise ProtocolError('worker timeout')
            end = self.buffer.find(b'\n', offset)
            if end >= 0:
                if end + 1 > MAX_FRAME:
                    raise ProtocolError('stdout frame limit exceeded')
                frame = self.buffer[:end]
                del self.buffer[:end + 1]
                try:
                    if b'\r' in frame:
                        raise ValueError('expected LF framing')
                    return loads(frame.decode('utf-8'))
                except (ValueError, RecursionError) as exc:
                    raise ProtocolError('malformed JSON frame') from exc
            offset = len(self.buffer)
            if offset > MAX_FRAME:
                raise ProtocolError('stdout frame limit exceeded')
            if 'stdout' in self.eof:
                if self.buffer:
                    raise ProtocolError('unterminated stdout frame')
                raise ProtocolError('early stdout EOF')
            self._poll(deadline)

    def receive(self):
        return self._receive(self._limit())

    def exchange(self, wire):
        deadline = self._limit()
        self._send(wire, deadline)
        return self._receive(deadline)

    def close_input(self):
        if not self.proc.stdin.closed:
            self.proc.stdin.close()

    def finish(self):
        self.close_input()
        deadline = self._limit()
        while not self.buffer and len(self.eof) != 2:
            self._poll(deadline)
        if self.buffer:
            raise ProtocolError('surplus stdout after final frame')
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise ProtocolError('worker timeout waiting for exit')
        try:
            code = self.proc.wait(timeout=remaining)
        except subprocess.TimeoutExpired as exc:
            raise ProtocolError('worker timeout waiting for exit') from exc
        if code:
            raise ProtocolError(f'worker nonzero exit: {code}')
        try:
            return self.stderr.decode('utf-8')
        except UnicodeDecodeError as exc:
            raise ProtocolError('non-UTF-8 diagnostics') from exc

    def _cleanup(self):
        try:
            self._stop()
        finally:
            if self.handles_term:
                signal.signal(signal.SIGTERM, signal.SIG_DFL)
            if self.selector is not None:
                self.selector.close()
            if self.proc is not None:
                self.close_input()
                self.proc.stdout.close()
                self.proc.stderr.close()
                self.proc.wait(timeout=5)
            for f in self.files:
                if f:
                    f.close()

    def _stop(self):
        if self.proc is not None:
            # The process group can survive its leader; never condition this on poll().
            try:
                os.killpg(self.proc.pid, signal.SIGKILL)
            except PermissionError:
                # macOS can report EPERM for a group containing an unreaped
                # zombie leader. Reap it, then still target any descendants.
                if self.proc.poll() is None:
                    raise
                try:
                    os.killpg(self.proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            except ProcessLookupError:
                pass
            if self.proc.stdin and not self.proc.stdin.closed:
                self.proc.stdin.close()
            if self.selector is not None:
                # Preserve bytes already in the pipes, but bound cleanup and memory.
                until = time.monotonic() + 0.5
                while self.selector.get_map() and time.monotonic() < until:
                    events = self.selector.select(max(0, until - time.monotonic()))
                    if not events:
                        break
                    for key, _ in events:
                        self._read(key, enforce=False)
                    if self.stdout_size > MAX_STDOUT + 65536 or len(self.stderr) > MAX_STDERR + 65536:
                        break

    def __exit__(self, exc_type, exc, tb):
        self._cleanup()
        return False
