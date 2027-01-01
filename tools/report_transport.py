"""Bounded report transport and disk-backed logical reports.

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
from itertools import islice, zip_longest
import json
import math
import os
import re
import tempfile
from weakref import finalize

from review_transport import unique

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


def _disposition(committed):
    return {True: 'publication committed; do not resubmit',
            False: 'no publication committed',
            None: 'publication unknown; do not blindly resubmit'}[committed]


class IncompleteReport(ProtocolError):
    label = 'historical'

    def __init__(self, invocation, outcome, error, *, commitment=None):
        self.invocation = invocation
        self.owner = tuple(outcome['owner']) if outcome else None
        self.committed = commitment
        super().__init__(f'incomplete {self.label} report {invocation}, owner={self.owner}: '
                         f'{_disposition(self.committed)}: {error}')


class WorkerExit(ProtocolError):
    label = 'historical'

    def __init__(self, outcome, error, *, commitment=None):
        self.invocation, self.owner = outcome['invocation'], tuple(outcome['owner'])
        self.committed = commitment
        super().__init__(f'worker shut down after complete {self.label} report {self.invocation}, '
                         f'owner={self.owner}: {_disposition(self.committed)}: {error}')


def require(condition, message):
    if not condition:
        raise ProtocolError(message)


def nat(value):
    return type(value) is int and value >= 0


# Logical schema 1 rides on the unchanged v1 frame and commit acknowledgement.
# Old captures have no marker. A live connection cannot switch vocabularies.
_CAUSES = {
    'malformed': {'wire', 'transport', 'caller'},
    'deferred': {'time', 'readiness'},
    'unsupported': {'era', 'transaction-version', 'mode', 'deployment'},
    'quota': {'wire-count', 'checker-budget', 'replacement-budget', 'attempt-budget',
              'spend-auth-lifetime', 'spend-auth-fallback', 'spend-auth-strict-audit'},
    'operational': {'provider', 'io', 'storage', 'cancelled', 'incomplete', 'association', 'spool'},
    'context': {'unknown-parent', 'wrong-context', 'pending', 'missing-anchor', 'outside-anchor',
                'pruned', 'horizon', 'no-winner', 'active-excluded', 'duplicate', 'mismatch'},
    'ownership': {'stale', 'closed'},
}
HISTORICAL_RULES = {
    'equihash', 'proof-of-work', 'merkle', 'mutated-merkle', 'transaction-root', 'header-commitment',
    'header-time', 'difficulty', 'script', 'joinsplit-signature', 'sprout-groth16', 'sprout-phgr',
    'sprout-anchor', 'sapling-point', 'action-field', 'sapling-signature', 'sapling-proof', 'action-proof', 'action-signature',
    'coinbase-recovery', 'historical-prepare', 'historical-finalize',
}
_CAUSE_FIELDS = {'category', 'code', 'txIndex', 'itemIndex', 'pool', 'revision', 'requested', 'available', 'reached'}


def cause_schema(body, previous):
    schema = body.get('causeSchema')
    require('causeSchema' not in body or (nat(schema) and schema == 1), 'unknown cause schema')
    version = schema or 0
    require(previous is None or version == previous, 'changed cause schema')
    return version


def check_cause(row, required, rules=HISTORICAL_RULES):
    cause = row.get('cause')
    if not required:
        require(cause is None, 'unexpected failure cause')
        return None
    require(isinstance(cause, dict) and cause.keys() <= _CAUSE_FIELDS, 'missing or malformed failure cause')
    category, code = cause.get('category'), cause.get('code')
    require(type(category) is str and type(code) is str
            and code in (rules if category == 'rejected' else _CAUSES.get(category, ())), 'unknown cause code')
    for key in ('txIndex', 'itemIndex', 'requested', 'available', 'reached'):
        if key in cause:
            require(nat(cause[key]) and (category == 'quota' or key in ('txIndex', 'itemIndex')),
                    'invalid cause occurrence or quota')
    require('itemIndex' not in cause or 'txIndex' in cause, 'cause item without transaction')
    if code in ('shielded anchor', 'duplicate nullifier'):
        require(cause.get('pool') in ('sapling', 'orchard', 'ironwood') and 'revision' not in cause,
                'invalid inventory cause pool or revision')
    elif 'pool' in cause or 'revision' in cause:
        require(category == 'rejected' and code.startswith('local-action-')
                and cause.get('pool') in ('orchard', 'ironwood') and cause.get('revision') == 'postNu63',
                'invalid cause pool or revision')
    return cause


# BranchProbe.code is a machine label, distinct from prose diagnostics. Some
# old labels cover several rules; accept only the causes that can produce them.
_HISTORICAL_CODES = {
    'stale': {'stale'}, 'record': {'association'}, 'unavailable': {'pruned'},
    'provider': {'provider'}, 'report': {'spool'}, 'resource': {'attempt-budget', 'checker-budget'},
    'wire': {'wire', 'wire-count', 'transaction-version'}, 'capability': {'era'},
    'local-future': {'time'}, 'header-time': {'header-time'},
    'prepare': {'historical-prepare', 'transaction-root', 'header-commitment', 'difficulty',
                'wire', 'wire-count', 'transaction-version', 'mode', 'era', 'deployment',
                'checker-budget', 'wrong-context', 'incomplete'},
    'receipt': {'association'}, 'script': {'script'}, 'script-association': {'association'},
    'sapling-recovery-provider': {'incomplete'}, 'ironwood-recovery-provider': {'incomplete'},
    'sprout-anchor': {'sprout-anchor'}, 'sprout-anchor-capacity': {'checker-budget'},
    'sprout-capacity': {'checker-budget'}, 'sprout-source': {'incomplete'},
    'sprout-cache-provider': {'incomplete'}, 'sprout-native-refusal': {'provider'},
    'sprout-current-comparison': {'incomplete'}, 'sprout-trace-comparison': {'incomplete'},
    'sapling-v4-inputs': {'incomplete'}, 'joinsplit-signature-unsupported': {'deployment'},
    'joinsplit-signature': {'joinsplit-signature'}, 'joinsplit-signature-disagreement': {'provider'},
    'sprout-groth16': {'sprout-groth16', 'provider'}, 'sprout-phgr': {'sprout-phgr', 'provider'},
    'sprout-groth16-disagreement': {'provider'}, 'sprout-phgr-disagreement': {'provider'},
    'joinsplit-inputs': {'incomplete'},
    'finish': {'historical-finalize', 'action-signature', 'equihash', 'proof-of-work',
               'merkle', 'mutated-merkle', 'provider', 'incomplete', 'wrong-context', 'deployment', 'association'},
    'local-sapling-association': {'association'}, 'local-sapling-source': {'association'},
    'local-sapling-binding': {'sapling-signature'}, 'local-sapling-spend': {'sapling-signature'},
    'local-sapling-inventory': {'association'}, 'local-sapling-point': {'sapling-point'},
    'local-sapling-proof': {'sapling-proof'}, 'local-sapling-key': {'provider'},
    'local-ironwood-source': {'association', 'provider'}, 'local-ironwood-unsupported': {'mode'},
    'local-ironwood-invalid': {'action-proof'}, 'local-action-field-invalid': {'action-field'},
    'local-action-signature-invalid': {'action-signature'}, 'compare-ironwood-disagreement': {'provider'},
    'local-coinbase-recovery': {'coinbase-recovery', 'incomplete'},
}


def check_historical_cause(row, required, reason):
    cause = check_cause(row, required)
    if cause is not None:
        require(type(reason) is str and cause['code'] in _HISTORICAL_CODES.get(reason, ()),
                'historical cause conflicts with attempt code')
        if cause['code'] in ('script', 'sapling-point', 'sapling-proof', 'sprout-anchor', 'sprout-phgr',
                             'sprout-groth16', 'coinbase-recovery') or reason == 'local-sapling-spend':
            require('itemIndex' in cause, 'missing historical cause occurrence')
        if cause['code'] in ('sapling-signature', 'action-proof', 'action-field', 'action-signature',
                             'joinsplit-signature'):
            require('txIndex' in cause, 'missing historical cause transaction')
        if reason == 'local-sapling-binding':
            require('itemIndex' not in cause, 'unexpected Binding cause item')
    return cause


def loads(data):
    def number(value):
        result = float(value)
        if not math.isfinite(result):
            raise ValueError('non-finite JSON number: ' + value)
        return result
    return json.loads(data, object_pairs_hook=unique, parse_float=number, parse_constant=number)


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


def fixture_copy(value, *, limit=4 * 1024 * 1024):
    """Materialize one deliberately bounded qualification mutation fixture."""
    raw = bytearray()
    for piece in iter_wire(value, lf=False):
        require(len(raw) + len(piece) <= limit, 'mutable JSON fixture exceeds byte limit')
        raw.extend(piece)
    return loads(raw)


def wire_equal(actual, expected):
    return all(a == b for a, b in zip_longest(iter_wire(actual, lf=False), iter_wire(expected, lf=False)))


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


def read_report(read_frame, check, volume, *, terminal=None):
    """Consume bounded physical frames, validating JSON from an exact logical spool."""
    offset = payload_peak = 0
    frame_peak = volume
    logical = tempfile.TemporaryFile()
    try:
        while True:
            row, size = read_frame()
            if terminal is not None:
                terminal(row, size)
            volume += size
            if isinstance(row, dict) and row.get('event') == 'complete':
                check(row, size, 'complete', ('bytes', 'highWater'))
                require(nat(row['bytes']) and row['bytes'] == offset, 'wrong completion extent')
                high = row['highWater']
                require(isinstance(high, dict) and all(map(nat, high.values()))
                        and nat(high.get('inputFrameBytes'))
                        and high.get('outputPayloadBytes') == payload_peak
                        and high.get('outputFrameBytes') == frame_peak, 'invalid transport high-water marks')
                break
            check(row, size, 'chunk', ('offset', 'hex'))
            require(nat(row['offset']) and row['offset'] == offset, 'out-of-order chunk offset')
            text = row['hex']
            require(type(text) is str and 0 < len(text) <= 2 * PAYLOAD_BYTES and len(text) % 2 == 0
                    and HEX.fullmatch(text) is not None, 'invalid hex chunk')
            data = bytes.fromhex(text)
            require(logical.write(data) == len(data), 'short write to report spool')
            offset += len(data)
            payload_peak = max(payload_peak, len(data))
            frame_peak = max(frame_peak, size)
        logical.flush()
        owned = ReportFile(logical)
        cursor = Cursor(owned)
        body = cursor.value()
        require(isinstance(body, dict) and not cursor.token(), 'expected one complete report object')
        if 'diagnostics' in body:
            diag = body['diagnostics']
            require(isinstance(diag, dict) and set(diag) == {'retained', 'dropped', 'retainedBytes', 'spoolBytes'}
                    and all(map(nat, diag.values())) and array(body.get('attempts'))
                    and len(body['attempts']) == diag['retained'] + diag['dropped']
                    and diag['retainedBytes'] <= diag['spoolBytes'], 'inconsistent attempt diagnostics')
    except BaseException:
        logical.close()
        raise
    return body, high, owned, volume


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
