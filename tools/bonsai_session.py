"""Bounded JSON-line sessions with exact byte captures and process-group cleanup."""
import math
import os
from pathlib import Path
import re
import selectors
import signal
import subprocess
import tempfile
import threading
import time

from nu8_reports import (FRAME_BYTES, LEGACY_FRAME_BYTES, LEGACY_TOTAL_BYTES, UNBOUND_REQUEST,
                         IncompleteReport, ProtocolError, ReportReader, WorkerExit, decode_frame, iter_wire)
from v7_digest_json import encoded, loads

ROOT = Path(__file__).resolve().parents[1]
# Retained runs are around 14 MiB; individual state replies can be several MiB.
MAX_FRAME = LEGACY_FRAME_BYTES
MAX_STDOUT = LEGACY_TOTAL_BYTES
MAX_STDERR = 16 * 1024 * 1024
READ_BYTES = 65536
DEFAULT_INPUT_FRAME_BYTES = 32 * 1024 * 1024
HEX = re.compile(r'[0-9a-f]*')


def _worker_frame_bytes(argv, configured):
    # --frame-bytes counts the complete physical record, including LF.
    # A launcher may supply the effective quota if it hides the worker's argv.
    option = next((str(argv[i + 1]) for i in range(len(argv) - 1) if str(argv[i]) == '--frame-bytes'), '')
    reported = int(option) if option.isascii() and option.isdecimal() else None
    if configured is not None:
        if type(configured) is not int or configured <= 0:
            raise ValueError('input frame byte quota must be a positive integer')
        if reported is not None and configured != reported:
            raise ValueError('input frame byte quota disagrees with --frame-bytes')
        return configured
    return reported if reported is not None else DEFAULT_INPUT_FRAME_BYTES


def _nat(value):
    return type(value) is int and value >= 0


def _stageable_switch(request):
    # Never turn a malformed legacy command into a different staged command
    # (iterating a dict/string is not decoding a JSON array). In particular a
    # malformed request from a stale owner must still fail parsing first.
    if (set(request) != {'session', 'generation', 'op', 'detach', 'blocks'}
            or request['op'] != 'switch' or not _nat(request['session']) or not _nat(request['generation'])
            or not isinstance(request['detach'], (list, tuple)) or not isinstance(request['blocks'], (list, tuple))
            or not all(map(_nat, request['detach']))):
        return False
    for block in request['blocks']:
        if not isinstance(block, dict) or set(block) != {'sourceHex', 'receivedAt'}:
            return False
        source, received = block['sourceHex'], block['receivedAt']
        if (not _nat(received) or received >= 2**64 or not isinstance(source, str)
                or len(source) % 2 or HEX.fullmatch(source) is None):
            return False
    return True


def _cancel(signum, frame):
    # Raise through the context manager: the worker is in a separate session.
    raise ProtocolError('worker session cancelled')


class Session:
    def __init__(self, argv, *, cwd=ROOT, timeout=1800, step_timeout=300, env=None,
                 stdout_path=None, stderr_path=None, stdin_path=None, report_frame_bytes=FRAME_BYTES,
                 streaming_start=None, input_frame_bytes=None):
        for t in (step_timeout,) if timeout is None else (timeout, step_timeout):
            if not math.isfinite(t) or t <= 0:
                raise ValueError('timeouts must be finite and positive')
        self.argv, self.cwd, self.env = argv, cwd, env
        name = Path(argv[0]).name
        self.streaming_start = (any(prefix in name for prefix in ('nu8_acceptance', 'nu8_selection', 'nu8_report_worker'))
                                if streaming_start is None else streaming_start)
        self.timeout, self.step_timeout = timeout, step_timeout
        self.input_frame_bytes = _worker_frame_bytes(argv, input_frame_bytes)
        self.paths = (stdout_path, stderr_path, stdin_path)
        self.proc = None
        self.selector = None
        self.files = []
        self.buffer = bytearray()
        self.stderr = bytearray()
        self.stdout_size = self.stderr_size = 0
        self.stdout_peak = self.spool_peak = 0
        self.spool = None
        self.spool_read = self.spool_written = 0
        self.reports = ReportReader(frame_bytes=report_frame_bytes)
        self.outcome = self.high_water = None
        self.last_wire_bytes = 0
        self.last_report = None
        self.eof = set()
        self.handles_term = False

    def __enter__(self):
        try:
            for path in self.paths:
                self.files.append(open(path, 'wb') if path is not None else None)
            self.proc = subprocess.Popen([str(x) for x in self.argv], cwd=self.cwd, env=self.env,
                                         stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, start_new_session=True,
                                         bufsize=0)
            if (threading.current_thread() is threading.main_thread()
                    and signal.getsignal(signal.SIGTERM) == signal.SIG_DFL):
                signal.signal(signal.SIGTERM, _cancel)
                self.handles_term = True
            self.deadline = None if self.timeout is None else time.monotonic() + self.timeout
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
        step = time.monotonic() + self.step_timeout
        return step if self.deadline is None else min(self.deadline, step)

    @property
    def observation(self):
        return {'stdoutBytes': self.stdout_size, 'stdoutBufferBytes': self.stdout_peak,
                'stdoutPendingSpoolBytes': self.spool_peak,
                'stderrBytes': self.stderr_size, 'stderrRetainedBytes': len(self.stderr),
                'stderrDroppedBytes': self.stderr_size - len(self.stderr)}

    def _streaming(self):
        return self.streaming_start if self.reports.streamed is None else self.reports.streamed

    def _read(self, key, *, enforce=True):
        name = key.data
        try:
            data = os.read(key.fd, READ_BYTES)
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
            if enforce:
                # A worker may emit a refusal before reading the rest of the
                # input command. Drain both pipes without queuing that entire
                # report in RAM while the caller is still writing.
                if self.spool or (self._streaming() and len(self.buffer) > self.reports.frame_bytes):
                    if self.spool is None:
                        self.spool = tempfile.TemporaryFile(buffering=0)
                    if self.spool.write(data) != len(data):
                        raise ProtocolError('short write to pending stdout spool')
                    self.spool_written += len(data)
                    self.spool_peak = max(self.spool_peak, self.spool_written)
                else:
                    self._buffer(data)
                if not self._streaming() and self.stdout_size > MAX_STDOUT:
                    raise ProtocolError('legacy stdout output limit exceeded')
        else:
            self.stderr_size += len(data)
            kept = (data if enforce and not self._streaming()
                    else data[:max(0, MAX_STDERR - len(self.stderr))])
            if self.files[1]:
                self.files[1].write(kept)
            self.stderr.extend(kept)
            if enforce and not self._streaming() and self.stderr_size > MAX_STDERR:
                raise ProtocolError('legacy stderr output limit exceeded')

    def _buffer(self, data):
        self.buffer.extend(data)
        self.stdout_peak = max(self.stdout_peak, len(self.buffer))

    def _replay_stdout(self):
        if self.spool is None:
            return False
        data = os.pread(self.spool.fileno(), READ_BYTES, self.spool_read)
        if not data:
            raise ProtocolError('short read from pending stdout spool')
        self._buffer(data)
        self.spool_read += len(data)
        if self.spool_read == self.spool_written:
            self.spool.close()
            self.spool = None
            self.spool_read = self.spool_written = 0
        return True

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

    def _write(self, wire, deadline):
        if self.proc.stdin.closed:
            raise ProtocolError('worker stdin closed')
        view = memoryview(wire)
        while view:
            if self._poll(deadline, write=True):
                try:
                    n = os.write(self.proc.stdin.fileno(), view)
                except BlockingIOError:
                    continue
                except BrokenPipeError as exc:
                    raise ProtocolError('worker stdin broken pipe') from exc
                if self.files[2]:
                    self.files[2].write(view[:n])
                view = view[n:]

    def send_bytes(self, piece):
        """Write a fragment verbatim; used by deliberate input-framing controls."""
        self._write(piece, self._limit())

    def _send(self, wire, deadline):
        if not isinstance(wire, bytes) or not wire.endswith(b'\n') or wire.count(b'\n') != 1:
            raise ValueError('request must be one LF-terminated byte frame')
        if self.reports.streamed and b'"op":"switch"' in wire:
            # Preserve deliberately malformed/noncanonical wire controls. Only
            # a recognized canonical legacy command can be staged losslessly.
            try:
                request = loads(wire)
            except (ValueError, RecursionError):
                request = None
            if isinstance(request, dict) and request.get('op') == 'switch' and encoded(request) == wire:
                return self._send_json(request, deadline, original=wire)
        self._write(wire, deadline)

    def send(self, wire):
        self._send(wire, self._limit())

    def _send_json(self, request, deadline, *, original=None):
        if (self.reports.streamed and self.reports.session[1] == 2 and isinstance(request, dict)
                and _stageable_switch(request)):
            owner = {'session': request['session'], 'generation': request['generation']}
            begin = encoded(dict(owner, op='switchBegin'))
            end = encoded(dict(owner, op='switchEnd'))
            # Only a recognized begin/end can enclose a single invocation.
            # Oversized data frames inside it are drained by the worker as
            # one staged refusal. Otherwise send exactly one legacy record,
            # which is either accepted or refused once under the same quota.
            if max(len(begin), len(end)) <= self.input_frame_bytes:
                self._write(begin, deadline)
                for handle in request['detach']:
                    self._write(encoded(dict(owner, op='switchDetach', handle=handle)), deadline)
                for block in request['blocks']:
                    self._write(encoded(dict(owner, op='switchBlock', block=block)), deadline)
                self._write(end, deadline)
                return
        self._write(encoded(request) if original is None else original, deadline)

    def exchange_json(self, request, *, capture=None, bind_acceptance=False):
        """Submit one logical command; bind selected-worker attempts to it."""
        deadline = self._limit()
        if capture is not None:
            for data in iter_wire(request):
                capture.write(data)
            capture.flush()
        try:
            self._send_json(request, deadline)
        except (OSError, ProtocolError) as exc:
            if self.reports.streamed:
                raise IncompleteReport(self.reports.invocation, None, exc) from exc
            raise
        selector = self.reports.session is not None and self.reports.session[1] == 3
        acceptance = bind_acceptance or (not selector and self.reports.deployment is not None)
        return self._receive(deadline, acceptance_request=request if acceptance else UNBOUND_REQUEST,
                             selector_request=request if selector else UNBOUND_REQUEST)

    def _frame(self, deadline, limit):
        offset = 0
        while True:
            if time.monotonic() >= deadline:
                raise ProtocolError('worker timeout')
            end = self.buffer.find(b'\n', offset)
            if end >= 0:
                if end + 1 > limit:
                    raise ProtocolError('stdout frame limit exceeded')
                frame = bytes(memoryview(self.buffer)[:end + 1])
                del self.buffer[:end + 1]
                return decode_frame(frame), frame
            offset = len(self.buffer)
            if offset >= limit:
                raise ProtocolError('stdout frame limit exceeded')
            if self._replay_stdout():
                continue
            if 'stdout' in self.eof:
                if self.buffer:
                    raise ProtocolError('unterminated stdout frame')
                raise ProtocolError('early stdout EOF')
            self._poll(deadline)

    def _receive(self, deadline, *, acceptance_request=UNBOUND_REQUEST, selector_request=UNBOUND_REQUEST):
        try:
            bound = self.reports.frame_bytes
            first_limit = (max(bound, MAX_FRAME) if self.reports.streamed is None and self.streaming_start
                           else bound if self.reports.streamed else MAX_FRAME)
            first, raw = self._frame(deadline, first_limit)
            report = self.reports.take(first, lambda: self._frame(deadline, bound)[0], raw=raw,
                                       acceptance_request=acceptance_request, selector_request=selector_request)
        except IncompleteReport:
            raise
        except (OSError, ProtocolError) as exc:
            if self._streaming():
                raise IncompleteReport(self.reports.invocation, None, exc) from exc
            raise
        self.outcome, self.high_water = report.outcome, report.high_water
        self.last_wire_bytes = report.wire_bytes
        self.last_report = report
        if not self.reports.streamed:
            if report.wire_bytes > MAX_FRAME:
                raise ProtocolError('legacy stdout frame limit exceeded')
            if self.stdout_size > MAX_STDOUT:
                raise ProtocolError('legacy stdout output limit exceeded')
            if self.stderr_size > MAX_STDERR:
                raise ProtocolError('legacy stderr output limit exceeded')
        return report.body

    def copy_logical(self, output=None):
        report = self.last_report
        try:
            digest = report.copy_logical(output)
            if output is not None:
                output.flush()
            return digest
        except OSError as exc:
            if report.outcome is not None:
                raise IncompleteReport(report.outcome['invocation'], report.outcome, exc,
                                       commitment=report.commitment) from exc
            raise

    def save_logical(self, path):
        with open(path, 'xb') as output:
            return self.copy_logical(output)

    def receive(self, *, timeout=None):
        deadline = self._limit()
        if timeout is not None:
            deadline = min(deadline, time.monotonic() + timeout)
        return self._receive(deadline)

    def exchange(self, wire):
        deadline = self._limit()
        try:
            self._send(wire, deadline)
        except (OSError, ProtocolError) as exc:
            if self.reports.streamed:
                raise IncompleteReport(self.reports.invocation, None, exc) from exc
            raise
        return self._receive(deadline)

    def close_input(self):
        if not self.proc.stdin.closed:
            self.proc.stdin.close()

    def finish(self):
        try:
            return self._finish()
        except (OSError, ProtocolError) as exc:
            if self.outcome is not None:
                raise WorkerExit(self.outcome, exc, commitment=self.last_report.commitment) from exc
            raise

    def _finish(self):
        self.close_input()
        deadline = self._limit()
        while not self.buffer and self.spool is None and len(self.eof) != 2:
            self._poll(deadline)
        if self.buffer or self.spool is not None:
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
        if self.reports.streamed:
            return self.stderr.decode('utf-8', errors='replace')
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
            if self.spool is not None:
                self.spool.close()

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
                        try:
                            self._read(key, enforce=False)
                        except OSError:
                            # Cleanup cannot replace an observation/spool failure.
                            pass

    def __exit__(self, exc_type, exc, tb):
        self._cleanup()
        return False
