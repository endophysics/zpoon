"""Live and retained transports for the same Script qualification schedule."""
from collections import Counter
from contextlib import contextmanager
import json
from pathlib import Path
import subprocess

from historical_capture import records, require
from branch_sessions import BranchRows
from historical_v5_bytes import _strict_equal
from observations import identity
from orchard_action_context import _session

SCHEMA = {'schemaVersion': 2}


def wire(value):
    return (json.dumps(value, separators=(',', ':'), allow_nan=False) + '\n').encode()


class RecordedSession:
    """Consume exactly the next request and response, never search stdout."""

    def __init__(self, label, requests, responses):
        self.label = label
        self.requests = requests
        self.responses = responses
        self.calls = Counter()
        self.replies = Counter()
        self.jobs_submitted = self.receipts_observed = 0

    def _read(self):
        line = self.responses.readline(64 * 1024**2 + 1)
        require(line and len(line) <= 64 * 1024**2, f'{self.label}: missing or oversized response')
        frame, = records(line)
        _strict_equal(frame.get('schemaVersion'), 2, self.label + ' schema')
        return frame

    def call(self, request):
        command = request['command']
        expected = wire(request)
        require(self.requests.readline(len(expected) + 1) == expected,
                f'{self.label}: missing or different {command} request')
        self.calls[command] += 1
        frame = self._read()
        if command == 'snapshot':
            require(frame.get('outcome') == 'snapshot_begin', 'missing snapshot start')
            frames = [frame]
            while True:
                frame = self._read()
                frames.append(frame)
                if frame.get('outcome') != 'snapshot_page':
                    break
            require(frame['outcome'] == 'snapshot_end', 'incomplete snapshot')
            frame = frames
        self.replies[command] += 1
        return frame, None


class Exchanges:
    """Only capture starts processes. Replay re-derives every input and counter."""

    def __init__(self, root: Path, out: Path, saved=None, *, probe_timeout=120):
        self.root, self.out, self.saved = root, out, saved
        self.probe_timeout = probe_timeout
        self.sessions, self.probes = [], []

    @contextmanager
    def session(self, label, argv, *, env=None):
        if self.saved is None:
            with _session(self.root, self.out, label, argv, self.sessions, env=env) as live:
                yield live
            self.sessions[-1]['exitCode'] = live.process.returncode
            return
        # Sessions finish in reverse nesting order. Keep the saved launch PID,
        # but never derive the schedule or number of frames from its metadata.
        saved = next(s for s in self.saved['sessions'] if s['label'] == label)
        require(type(saved['pid']) is int and saved['pid'] > 0, f'{label}: missing launch identity')
        paths = {s: self.out / f'{label}.{s}.raw' for s in ('stdin', 'stdout', 'stderr')}
        with paths['stdin'].open('rb') as requests, paths['stdout'].open('rb') as responses:
            session = RecordedSession(label, requests, responses)
            yield session
            closed, _ = session.call({**SCHEMA, 'command': 'close'})
            _strict_equal(closed, {**SCHEMA, 'outcome': 'closed'}, label + ' close')
            require(not requests.read(1) and not responses.read(1), f'{label}: trailing session data')
        actual = dict(label=label, command=argv, pid=saved['pid'], exitCode=0, calls=dict(session.calls),
                      replies=dict(session.replies), jobsSubmitted=session.jobs_submitted,
                      receiptsObserved=session.receipts_observed,
                      **{k: identity(p) for k, p in paths.items()})
        _strict_equal(saved, actual, label + ' session')
        self.sessions.append(actual)

    def artifact(self, name, data):
        path = self.out / name
        if self.saved is None:
            with path.open('xb') as stream:
                stream.write(data)
        else:
            require(path.read_bytes() == data, f'{name}: different scheduled input')
        return path

    def probe(self, label, command, frames, inputs, *, historical=False):
        if historical:
            stdin = self.out / f'{label}.input.jsonl'
            with stdin.open('xb' if self.saved is None else 'rb') as stream:
                for frame in frames:
                    if self.saved is None:
                        stream.write(wire(frame))
                    else:
                        require(stream.readline() == wire(frame), f'{label}: different scheduled input')
                if self.saved is not None:
                    require(not stream.read(1), f'{label}: surplus commands')
        else:
            stdin = self.artifact(f'{label}.input.jsonl', b''.join(map(wire, frames)))
        stdout = self.out / f'{label}.stdout.jsonl'
        stderr = self.out / f'{label}.stderr.log'
        status = 0
        if self.saved is None:
            with stdin.open('rb') as request, stdout.open('xb') as response, stderr.open('xb') as error:
                result = subprocess.run(command, cwd=self.root, stdin=request, stdout=response, stderr=error,
                                        timeout=self.probe_timeout)
            status = result.returncode
        if historical:
            rows = BranchRows(stdout, frames, status=status)
        else:
            require(status == 0, f'{label}: probe exited {status}')
            rows = records(stdout.read_bytes())
        self.probes.append(dict(label=label, command=command, exitCode=0, inputs=[identity(p) for p in inputs],
                                stdin=identity(stdin), stdout=identity(stdout), stderr=identity(stderr)))
        return rows
