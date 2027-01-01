"""One original-byte actor process per history; retain exact requests and replies."""
from array import array
from collections.abc import Sequence
from contextlib import contextmanager, suppress
from itertools import chain
import json
import os
from pathlib import Path
import subprocess
from threading import Timer
import time

from historical_reports import CaptureFailure, HistoricalReader
from report_transport import UNBOUND_REQUEST, IncompleteReport, decode_frame, identical, iter_wire, require
from review_transport import load, unique

TARGET = 'historical_branch_probe'


def executables(root):
    def release(package):
        return Path(os.environ.get('CARGO_TARGET_DIR', package / 'target')).resolve() / 'release'
    return (root / 'lean/.lake/build/bin' / TARGET, release(root) / 'sha256-batch',
            release(root) / 'blake2b256-batch', release(root / 'crates/offline-native') / 'historical-canopy-reference')


def encode(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def local_validator_init(initialize):
    """Project a legacy fixture to consensus configuration only; genesis is a separate original."""
    return {name: initialize[name] for name in
            ('schemaVersion', 'command', 'profileId', 'profileSha256', 'consensus', 'zebraCompatible')}


def local_validator_candidate(candidate, *, standalone_signatures=False, standalone_phgr=False):
    """Project an original candidate, retaining only the ordered native residual.

    This is for fresh submissions. A retained replay passes its installed
    inventory to the actor, which drops all locally owned rows internally.
    """
    finalize = candidate['finalize']
    residual = (() if standalone_signatures else (2,)) + (() if standalone_phgr else (3,))
    rows = [r for r in finalize['receipts'] if r['job']['kind'] in residual] if residual else []
    return candidate | {'finalize': finalize | {'receipts': rows}}


def iter_rows(path):
    """Ordinary JSONL inputs and projected evidence, never actor envelopes."""
    with path.open('rb') as stream:
        for line in stream:
            yield json.loads(line, object_pairs_hook=unique)


def read_rows(path):
    return list(iter_rows(path))


def legacy_fixture_rows(path, *, rows, frame_bytes, total_bytes):
    """Explicit, finite readback of a selected old, single-frame fixture."""
    out = []
    remaining = total_bytes
    with path.open('rb') as stream:
        while raw := stream.readline(min(remaining, frame_bytes) + 1):
            require(len(out) < rows and len(raw) <= frame_bytes and len(raw) <= remaining,
                    'legacy historical fixture exceeds its declared extent')
            body, size = decode_frame(raw)
            require(isinstance(body, dict) and 'protocol' not in body, 'not a legacy fixture response')
            out.append(body)
            remaining -= size
    return out


def iter_reports(path, requests, *, status=0):
    """One startup and one reply per sent command; retain no logical history."""
    reader = HistoricalReader()
    with path.open('rb') as stream:
        for request in chain((None,), requests):
            yield reader.read(stream, request)
        reader.finish(stream)
    reader.exited(status)


class BranchRows(Sequence):
    """Validated capture, indexed by physical offsets, not decoded replies.

    Revisit one invocation without holding a descriptor or logical report for
    every invocation. Slices also keep only the index; decoded arrays own their
    report spool until the last consumer drops them.
    """
    def __init__(self, path, requests, *, status=0):
        self.path = path
        self.offsets, self.generations = array('Q'), []
        reader = HistoricalReader()
        with path.open('rb') as stream:
            for request in chain((None,), requests):
                self.generations.append(reader.generation)
                wire_bytes = reader.read(stream, request).wire_bytes
                self.offsets.append(stream.tell() - wire_bytes)
            reader.finish(stream)
        reader.exited(status)
        self.deployment = reader.deployment
        self.indices = range(len(self.offsets))

    def __len__(self):
        return len(self.indices)

    def _report(self, stream, i):
        stream.seek(self.offsets[i])
        reader = HistoricalReader()
        reader.invocation, reader.generation = i, self.generations[i]
        reader.deployment = self.deployment
        return reader.read(stream, None if i == 0 else UNBOUND_REQUEST)

    def report(self, index):
        with self.path.open('rb') as stream:
            return self._report(stream, self.indices[index])

    def __iter__(self):
        with self.path.open('rb') as stream:
            for i in self.indices:
                yield self._report(stream, i).body

    def __getitem__(self, key):
        if isinstance(key, slice):
            view = object.__new__(type(self))
            view.path, view.offsets, view.generations = self.path, self.offsets, self.generations
            view.deployment = self.deployment
            view.indices = self.indices[key]
            return view
        return self.report(key).body


def same_rows(left, right):
    """Compare exact-length row views without collecting decoded reports."""
    return len(left) == len(right) and all(identical(a, b) for a, b in zip(left, right))


class RowOverlay(Sequence):
    """Replace one decoded row while leaving the underlying capture untouched."""
    def __init__(self, rows, index, replacement):
        self.rows, self.index, self.replacement = rows, range(len(rows))[index], replacement

    def __len__(self):
        return len(self.rows)

    def __iter__(self):
        for i, row in enumerate(self.rows):
            yield self.replacement if i == self.index else row

    def __getitem__(self, key):
        indices = range(len(self))
        if isinstance(key, slice):
            view = self.rows[key]
            selected = indices[key]
            return RowOverlay(view, selected.index(self.index), self.replacement) if self.index in selected else view
        i = indices[key]
        return self.replacement if i == self.index else self.rows[i]


def empty_report_evidence():
    return dict(publication=None, attempts=[],
                diagnostics=dict(retained=0, dropped=0, retainedBytes=0, spoolBytes=0))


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
    return _consume(output, mode, initialize, iter_rows(requests))


def _consume(output, mode, initialize, requests):
    if (output / 'initialize.jsonl').read_bytes() != encode(initialize):
        raise ValueError('branch genesis changed')
    launch = load(output / 'launch.json')
    if (type(launch['status']) is not int or type(launch['elapsedNs']) is not int
            or launch['elapsedNs'] <= 0 or launch['argv'][-1] != mode):
        raise ValueError(f'{output.name}: invalid branch launch')
    return BranchRows(output / 'output.jsonl', requests, status=launch['status'])


def consume(output, mode, initialize, commands):
    def requests():
        with (output / 'input.jsonl').open('rb') as stream:
            for i, request in enumerate(commands):
                if stream.readline() != encode(request):
                    raise ValueError(f'{output.name} request {i} differs')
                yield request
            require(not stream.read(1), 'surplus branch commands')
    return _consume(output, mode, initialize, requests())


class HistoricalTranscript:
    """Same exact physical capture for a live or retained duplex branch actor."""
    def __init__(self, path, command=None, *, env=None, timeout=None, cwd=None):
        self.path, self.command, self.env = path, command, env
        self.timeout, self.cwd = timeout, cwd

    @contextmanager
    def open(self):
        requests, replies = (self.path / f'{label}.jsonl' for label in ('stdin', 'stdout'))
        self.reader = HistoricalReader()
        if self.command is None:
            with requests.open('rb') as self.sent, replies.open('rb') as self.replies:
                self.child = self.capture = None
                yield self
                require(not self.sent.read(1), 'surplus historical transcript requests')
                self.reader.finish(self.replies)
            return
        self.path.mkdir()
        (self.path / 'argv.json').write_bytes(encode([str(p) for p in self.command]))
        with requests.open('xb') as self.sent, replies.open('xb') as self.capture, \
                (self.path / 'stderr').open('xb') as errors, subprocess.Popen(
                    self.command, cwd=self.cwd, env=self.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                    stderr=errors) as self.child:
            self.replies = self.child.stdout
            timer = None if self.timeout is None else Timer(self.timeout, self.child.kill)
            if timer is not None:
                timer.start()
            try:
                yield self
                self.child.stdin.close()
                self.reader.finish(self.replies, capture=self.capture)
                self.reader.exited(self.child.wait())
            except IncompleteReport:
                # A buffered close must not mask a classified delivery/capture failure.
                self._stop_capture()
                raise
            finally:
                if timer is not None:
                    timer.cancel()
                if self.child.poll() is None:
                    self.child.kill()

    def _stop_capture(self):
        capture, self.capture = self.capture, None
        if capture is not None:
            with suppress(OSError):
                capture.close()

    def ask(self, row=None):
        return self.report(row).body

    def report(self, row=None):
        if row is not None:
            if self.child is None:
                require(identical(json.loads(self.sent.readline(), object_pairs_hook=unique), row),
                        'different transmitted historical request')
            else:
                try:
                    for piece in iter_wire(row):
                        self.sent.write(piece)
                        self.child.stdin.write(piece)
                    self.sent.flush()
                    self.child.stdin.flush()
                except BrokenPipeError as error:
                    raise IncompleteReport(self.reader.invocation, None, error) from error
        try:
            return self.reader.read(self.replies, row, capture=self.capture)
        except CaptureFailure:
            # The validated report is in the exception and the reader has
            # already advanced. A torn local tape must not capture later replies.
            self._stop_capture()
            raise


def live(op, generation, owner, response):
    """The owner is part of the completion, not the command's CAS."""
    return dict(op=op, generation=generation, observe=True, blocks=[],
                completion=dict(owner=owner, response=response))
