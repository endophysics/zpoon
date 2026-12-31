"""NU8 report-v1 reader and disk-backed logical reports.

Each live report owns a temporary file of its exact logical byte extent. Large
arrays are views into that file; traversals hold one row at a time (plus the
largest individual JSON scalar and bounded read buffers). Keeping multiple
snapshots requires their combined logical byte extent on the spool filesystem.
Retaining the original physical capture is independent storage and preserves
invocation, publication and transport evidence. Duplex supervisors may also
need one pending physical report while finishing a partially written request.
"""
from dataclasses import dataclass
from hashlib import sha256
from itertools import islice
import json
import os
import re
import tempfile
from weakref import finalize

from v7_digest_json import loads

PROTOCOL = 'nu8-report-v1'
PAYLOAD_BYTES = 4096
FRAME_BYTES = 16384
LEGACY_FRAME_BYTES = 64 * 1024 * 1024
LEGACY_TOTAL_BYTES = 256 * 1024 * 1024
READ_BYTES = 65536
INLINE_ROWS = 32
INLINE_BYTES = 65536
WHITESPACE = b' \t\r\n'
SPECIAL = re.compile(rb'["\\\x00-\x1f]')
DELIMITER = re.compile(rb'[ \t\r\n,\]}]')
HEX = re.compile(r'[0-9a-f]+')
UNBOUND_REQUEST = object()


class ProtocolError(ValueError):
    """Operational failure, never a worker's semantic rejection."""


def _commitment(outcome):
    if outcome is None:
        return None
    # Old selector `checked` frames could be successful detachments whose
    # producer reported false. Without the operation, don't infer rollback.
    if len(outcome['owner']) == 3:
        if outcome['status'] == 'checked' and 'operation' not in outcome:
            return None
    elif outcome['status'] == 'ok' and outcome['progress'] == 0:
        # A successful detach-only switch and an observation both have zero
        # progress. The command, not the chunk stream, distinguishes them.
        return None
    return outcome['committed']


def _disposition(committed):
    return {True: 'publication committed; do not resubmit',
            False: 'no publication committed',
            None: 'publication unknown; do not blindly resubmit'}[committed]


class IncompleteReport(ProtocolError):
    def __init__(self, invocation, outcome, error, *, commitment=UNBOUND_REQUEST):
        self.invocation = invocation
        self.owner = tuple(outcome['owner']) if outcome else None
        self.committed = _commitment(outcome) if commitment is UNBOUND_REQUEST else commitment
        super().__init__(f'incomplete NU8 report {invocation}, owner={self.owner}: '
                         f'{_disposition(self.committed)}: {error}')


class WorkerExit(ProtocolError):
    def __init__(self, outcome, error, *, commitment=UNBOUND_REQUEST):
        self.invocation, self.owner = outcome['invocation'], tuple(outcome['owner'])
        self.committed = _commitment(outcome) if commitment is UNBOUND_REQUEST else commitment
        super().__init__(f'worker shut down after complete NU8 report {self.invocation}, '
                         f'owner={self.owner}: {_disposition(self.committed)}: {error}')


def require(condition, message):
    if not condition:
        raise ProtocolError(message)


def nat(value):
    return type(value) is int and value >= 0


def check_acceptance_outcome(outcome, request=UNBOUND_REQUEST):
    """Check a framed acceptance acknowledgement against its logical command.

    Omit `request` to check facts available from the frame alone. Pass `None`
    for startup, or pass the submitted logical command (not its staging parts).
    The return value is the publication advice supported by that evidence.
    """
    require(outcome is not None and len(outcome['owner']) == 2, 'expected a framed acceptance outcome')
    status, progress, committed = (outcome[k] for k in ('status', 'progress', 'committed'))
    if status != 'ok':
        require(not committed, 'contradictory acceptance publication outcome')
        if status in ('initialized', 'cancelled'):
            require(progress == 0, 'unexpected progress without an acceptance attempt')
    elif progress:
        require(committed, 'contradictory acceptance publication outcome')

    if request is UNBOUND_REQUEST:
        return _commitment(outcome)
    session, generation = outcome['owner']
    if request is None:
        require(status == 'initialized' and generation == 0, 'invalid acceptance startup outcome')
        return False
    require(status != 'initialized', 'initialization does not answer an acceptance command')
    if status != 'ok':
        # Failed or stale work can retain a charged progress prefix or keep the
        # server's owner instead of the foreign owner supplied by the request.
        return False

    require(isinstance(request, dict), 'invalid successful acceptance command')
    op, issued = request.get('op'), request.get('generation')
    require(identical(request.get('session'), session) and nat(issued), 'acceptance command owner mismatch')
    if op == 'switch':
        blocks, detach = request.get('blocks'), request.get('detach')
        require(array(blocks) and array(detach), 'invalid successful acceptance switch request')
        reached, advance, installs = len(blocks), max(1, len(blocks)), bool(blocks or detach)
    elif op == 'resume':
        reached, advance, installs = 1, 1, True
    else:
        require(op in ('prepare', 'observe', 'batchMode'), 'unknown successful acceptance command')
        reached, advance, installs = 0, int(op == 'batchMode'), False
    require(progress == reached and generation == issued + advance, 'acceptance command progress or owner mismatch')
    require(committed == installs, 'contradictory acceptance publication for ' + op)
    return committed


class ReportFile:
    """Let the last report/array view retire its shared file."""
    def __init__(self, stream):
        self.stream = stream
        self.close = finalize(self, stream.close)

    def fileno(self):
        return self.stream.fileno()


class Cursor:
    def __init__(self, file, offset=0):
        self.fd = file.fileno()
        self.file = file
        self.base = offset
        self.data = b''
        self.i = 0

    @property
    def offset(self):
        return self.base + self.i

    def peek(self):
        if self.i == len(self.data):
            self.base += self.i
            self.i = 0
            self.data = os.pread(self.fd, READ_BYTES, self.base)
        return self.data[self.i:self.i+1]

    def token(self):
        while (tag := self.peek()) and tag in WHITESPACE:
            self.i += 1
        return tag

    def expect(self, char):
        require(self.token() == char, f'expected {char!r} in logical report')
        self.i += 1

    def scalar(self, string):
        start = self.offset
        if string:
            self.i += 1
            while self.peek():
                special = SPECIAL.search(self.data, self.i)
                if special is None:
                    self.i = len(self.data)
                    continue
                self.i = special.end()
                if special[0] == b'"':
                    break
                require(special[0] == b'\\' and self.peek(), 'invalid JSON string in logical report')
                self.i += 1
            else:
                raise ProtocolError('unterminated JSON string in logical report')
        else:
            while self.peek():
                stop = DELIMITER.search(self.data, self.i)
                if stop:
                    self.i = stop.start()
                    break
                self.i = len(self.data)
        length = self.offset - start
        require(length > 0, 'missing logical report JSON value')
        index = start - self.base
        data = (self.data[index:self.i] if index >= 0 else os.pread(self.fd, length, start))
        value = loads(data.decode('utf-8'))
        require(not isinstance(value, (list, dict)), 'invalid JSON scalar in logical report')
        return value

    def value(self, *, keep=True):
        tag = self.token()
        if tag == b'{':
            self.i += 1
            result = {}
            if self.token() != b'}':
                while True:
                    require(self.token() == b'"', 'non-string logical report field')
                    key = self.scalar(True)
                    require(key not in result, 'duplicate logical report field')
                    self.expect(b':')
                    result[key] = self.value(keep=keep)
                    if self.token() != b',':
                        break
                    self.i += 1
            self.expect(b'}')
            return result if keep else None
        if tag == b'[':
            self.i += 1
            first = last = self.offset
            inline = [] if keep else None
            count = 0
            if self.token() != b']':
                while True:
                    last = self.offset
                    item = self.value(keep=inline is not None)
                    count += 1
                    if inline is not None:
                        if count > INLINE_ROWS or self.offset - first > INLINE_BYTES:
                            inline = None
                        else:
                            inline.append(item)
                    if self.token() != b',':
                        break
                    self.i += 1
            self.expect(b']')
            if keep:
                return inline if inline is not None else SpoolArray(self.file, first, last, count)
            return None
        value = self.scalar(tag == b'"')
        return value if keep else None


class SpoolArray:
    """An immutable JSON array. Iteration is sequential; arbitrary indexing scans."""
    def __init__(self, file, start, last, count):
        self.file, self.start, self.last, self.count = file, start, last, count

    def __len__(self):
        return self.count

    def __iter__(self):
        cursor = Cursor(self.file, self.start)
        for i in range(self.count):
            if i:
                cursor.expect(b',')
            yield cursor.value()

    def __getitem__(self, key):
        if isinstance(key, slice):
            start, stop, step = key.indices(self.count)
            if step == 1:
                return list(islice(self, start, stop))
            return [self[i] for i in range(start, stop, step)]
        key = key + self.count if key < 0 else key
        if not 0 <= key < self.count:
            raise IndexError('logical report array index out of range')
        if key == self.count - 1:
            return Cursor(self.file, self.last).value()
        return next(islice(self, key, key + 1))

    def __eq__(self, other):
        return identical(self, other)

    def __deepcopy__(self, memo):
        return self


def array(value):
    return isinstance(value, (list, SpoolArray))


def identical(actual, expected):
    """Deep JSON equality without collapsing bool/int or collecting any spooled array."""
    if array(actual) or array(expected):
        return (array(actual) and array(expected) and len(actual) == len(expected)
                and all(identical(a, b) for a, b in zip(actual, expected)))
    if type(actual) is not type(expected):
        return False
    if isinstance(actual, dict):
        return actual.keys() == expected.keys() and all(identical(actual[k], expected[k]) for k in actual)
    if isinstance(actual, tuple):
        return len(actual) == len(expected) and all(identical(a, b) for a, b in zip(actual, expected))
    if type(actual) is float:
        return repr(actual) == repr(expected)
    return actual == expected


def iter_wire(value, *, transform=None, lf=True):
    """Emit sorted, compact, ASCII JSON with LF as used by Python evidence.

    A transform may rewrite scalar observations by occurrence without mutating
    the source report or collecting its arrays.
    """
    def visit(node, path):
        if isinstance(node, dict):
            yield b'{'
            for i, key in enumerate(sorted(node)):
                if i:
                    yield b','
                yield dump(key)
                yield b':'
                yield from visit(node[key], (*path, key))
            yield b'}'
        elif array(node) or isinstance(node, tuple):
            yield b'['
            for i, child in enumerate(node):
                if i:
                    yield b','
                yield from visit(child, (*path, i))
            yield b']'
        else:
            yield dump(node if transform is None else transform(path, node))

    def dump(node):
        return json.dumps(node, separators=(',', ':'), allow_nan=False).encode('ascii')

    yield from visit(value, ())
    if lf:
        yield b'\n'


def canonical_sha(value, *, transform=None, lf=True):
    digest = sha256()
    for data in iter_wire(value, transform=transform, lf=lf):
        digest.update(data)
    return digest.hexdigest()


def decode_frame(raw):
    require(raw.endswith(b'\n'), 'unterminated worker frame')
    require(b'\r' not in raw, 'malformed JSON frame: expected LF framing')
    try:
        return loads(raw.decode('utf-8')), len(raw)
    except (ValueError, RecursionError) as exc:
        raise ProtocolError('malformed JSON frame') from exc


@dataclass(frozen=True)
class Report:
    body: dict
    wire_bytes: int
    outcome: dict | None = None
    high_water: dict | None = None
    logical: bytes | ReportFile | None = None
    commitment: bool | None = None

    @property
    def logical_bytes(self):
        return len(self.logical) - 1 if isinstance(self.logical, bytes) else os.fstat(self.logical.fileno()).st_size

    def copy_logical(self, output=None):
        """Copy/hash the exact logical JSON plus LF, without loading it as a string."""
        h = sha256()
        if isinstance(self.logical, bytes):
            pieces = (self.logical,)
        else:
            pieces = (os.pread(self.logical.fileno(), READ_BYTES, pos)
                      for pos in range(0, self.logical_bytes, READ_BYTES))
        for data in pieces:
            if output is not None:
                output.write(data)
            h.update(data)
        if not isinstance(self.logical, bytes):
            if output is not None:
                output.write(b'\n')
            h.update(b'\n')
        return h.hexdigest()


class ReportReader:
    def __init__(self, *, frame_bytes=FRAME_BYTES):
        require(nat(frame_bytes) and frame_bytes > 0, 'report frame resource must be positive')
        self.frame_bytes = frame_bytes
        self.invocation = 0
        self.session = None
        self.streamed = None

    def take(self, first, read_frame, *, raw=None, acceptance_request=UNBOUND_REQUEST):
        row, volume = first
        version = row.get('protocol') if isinstance(row, dict) else None
        if isinstance(version, str) and version.startswith('nu8-report-'):
            require(version == PROTOCOL, 'unsupported NU8 report protocol')
        streamed = version == PROTOCOL
        require(self.streamed is None or streamed == self.streamed, 'changed NU8 report protocol mid-session')
        self.streamed = streamed
        if not streamed:
            require(acceptance_request is UNBOUND_REQUEST, 'acceptance command requires framed output')
            return Report(row, volume, logical=raw)
        outcome = None
        commitment = None
        try:
            def check(value, size, event, fields):
                require(isinstance(value, dict) and set(value) == {'protocol', 'event', 'invocation', *fields}
                        and value['protocol'] == PROTOCOL and value['event'] == event
                        and nat(value['invocation']) and value['invocation'] == self.invocation
                        and size <= self.frame_bytes, f'invalid NU8 {event} frame or invocation')

            operation_fields = ('operation',) if 'operation' in row else ()
            check(row, volume, 'outcome', ('owner', 'status', 'progress', 'committed', *operation_fields))
            require(type(row['owner']) is list and len(row['owner']) in (2, 3) and all(map(nat, row['owner']))
                    and type(row['status']) is str and nat(row['progress']) and type(row['committed']) is bool,
                    'invalid NU8 outcome')
            owner = row['owner']
            require(self.session is None or self.session == (owner[0], len(owner)), 'changed NU8 session owner')
            # Retain the checked owner even if the outcome contradicts itself,
            # but withhold publication advice until the outcome is consistent.
            outcome = dict(row, committed=None)
            operation = row.get('operation')
            status = row['status']
            if operation_fields:
                require(len(owner) == 3 and operation in ('detach', 'publish'),
                        'unknown selector publication operation')
            if len(owner) == 3:
                published = status == 'published'
                if operation == 'detach':
                    require(not published and row['progress'] == 0, 'invalid selector detach outcome')
                elif operation == 'publish':
                    require(status != 'checked', 'invalid selector publish outcome')
                require(row['committed'] == (published or (operation == 'detach' and status == 'checked')),
                        'contradictory selector publication outcome')
                require(acceptance_request is UNBOUND_REQUEST, 'acceptance command received a selector outcome')
                commitment = _commitment(row)
            else:
                commitment = check_acceptance_outcome(row, acceptance_request)
            outcome = row
            offset = payload_peak = 0
            frame_peak = volume
            logical = tempfile.TemporaryFile()
            try:
                while True:
                    row, size = read_frame()
                    volume += size
                    if isinstance(row, dict) and row.get('event') == 'complete':
                        check(row, size, 'complete', ('bytes', 'highWater'))
                        require(nat(row['bytes']) and row['bytes'] == offset, 'wrong NU8 completion extent')
                        high = row['highWater']
                        require(isinstance(high, dict) and all(map(nat, high.values()))
                                and nat(high.get('inputFrameBytes'))
                                and high.get('outputPayloadBytes') == payload_peak
                                and high.get('outputFrameBytes') == frame_peak, 'invalid NU8 transport high-water marks')
                        break
                    check(row, size, 'chunk', ('offset', 'hex'))
                    require(nat(row['offset']) and row['offset'] == offset, 'out-of-order NU8 chunk offset')
                    text = row['hex']
                    require(type(text) is str and 0 < len(text) <= 2 * PAYLOAD_BYTES and len(text) % 2 == 0
                            and HEX.fullmatch(text) is not None, 'invalid NU8 hex chunk')
                    data = bytes.fromhex(text)
                    logical.write(data)
                    offset += len(data)
                    payload_peak = max(payload_peak, len(data))
                    frame_peak = max(frame_peak, size)
                logical.flush()
                owned = ReportFile(logical)
                cursor = Cursor(owned)
                body = cursor.value()
                require(isinstance(body, dict) and not cursor.token(), 'expected one complete NU8 report object')
                logical_owner = body.get('owner') if len(owner) == 3 else [body.get('session'), body.get('generation')]
                if not (identical(logical_owner, owner) and body.get('status') == outcome['status']
                        and identical(body.get('progress'), outcome['progress'])
                        and ('operation' in body) == bool(operation_fields) and body.get('operation') == operation):
                    commitment = None
                    raise ProtocolError('NU8 report outcome/body mismatch')
                if 'diagnostics' in body:
                    diag = body['diagnostics']
                    require(isinstance(diag, dict) and set(diag) == {'retained', 'dropped', 'retainedBytes', 'spoolBytes'}
                            and all(map(nat, diag.values())) and array(body.get('attempts'))
                            and len(body['attempts']) == diag['retained'] + diag['dropped']
                            and diag['retainedBytes'] <= diag['spoolBytes'], 'inconsistent attempt diagnostics')
            except BaseException:
                logical.close()
                raise
        except (OSError, ValueError, RecursionError) as exc:
            raise IncompleteReport(self.invocation, outcome, exc, commitment=commitment) from exc
        self.session = owner[0], len(owner)
        self.invocation += 1
        return Report(body, volume, outcome, high, owned, commitment)


def captured(stream, *, frame_bytes=FRAME_BYTES, legacy_limit=LEGACY_TOTAL_BYTES, allow_legacy=True):
    """Read exact physical report evidence, or its explicitly bounded legacy form."""
    reader = ReportReader(frame_bytes=frame_bytes)
    legacy_bytes = 0

    def frame():
        raw = stream.readline(frame_bytes + 1)
        require(len(raw) <= frame_bytes, 'NU8 physical frame too large')
        return decode_frame(raw)

    while True:
        bound = (frame_bytes if reader.streamed or not allow_legacy else LEGACY_FRAME_BYTES if reader.streamed is False
                 else max(frame_bytes, LEGACY_FRAME_BYTES))
        raw = stream.readline(bound + 1)
        if not raw:
            return
        require(len(raw) <= bound, 'worker frame too large')
        report = reader.take(decode_frame(raw), frame, raw=raw)
        if report.outcome is None:
            require(allow_legacy, 'expected framed NU8 report, not a legacy logical line')
            require(report.wire_bytes <= LEGACY_FRAME_BYTES, 'legacy output frame too large')
            legacy_bytes += report.wire_bytes
            require(legacy_limit is None or legacy_bytes <= legacy_limit, 'legacy output limit exceeded')
        yield report


def report_file(path, *, frame_bytes=FRAME_BYTES):
    with path.open('rb') as stream:
        yield from captured(stream, frame_bytes=frame_bytes)


def logical_file(path):
    """Read an intentionally projected single logical object, not protocol evidence."""
    stream = ReportFile(path.open('rb'))
    try:
        cursor = Cursor(stream)
        value = cursor.value()
        require(isinstance(value, dict) and not cursor.token(), 'expected one logical report')
        # Array views, if any, retain the file independently of this function.
        return value
    except BaseException:
        stream.close()
        raise
