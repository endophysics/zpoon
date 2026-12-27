"""Independent JSON-width accounting for qualified NU8 transport observations.

The caller must first run the acceptance semantic readers: this module prices
those reconstructed/associated values, it does not authenticate a provider or
establish that a reported event was reached.  ``actual`` bytes, when supplied,
are compared with the independently calculated Lean JSON width and value.
The source extent is an upper bound, not an observed-byte-derived capacity.
"""
from dataclasses import asdict, dataclass
import json
import re

from nu8_resource_schedule import script_lines
from nu8_acceptance_stages import projection
from v7_pq_observations import PARAMETERS
import v7_pq_bonsai as bonsai

MIB = 1024 * 1024
# These are representation/transport limits, not consensus rules. A frame body
# limit excludes LF; request and response process byte limits include it.
LIMITS = {
    'mixed_request': 32 * MIB, 'mixed_output': 64 * MIB,
    'mixed_items_exclusive': 65536, 'pq_request': 32 * MIB,
    'pq_output': 32 * MIB, 'pq_retained': 16 * MIB,
    'old_retained': 16 * MIB, 'legacy_retained': 16 * MIB, 'script_request': 40 * MIB - 256 * 1024,
    'script_response': 40 * MIB, 'script_batch': 1024, 'blake_input': 16 * MIB,
    'blake_batch_input': (40 * MIB - 512 * 1024) // 2,
    'tree_frame': 16 * 1024, 'recovery_request': 64 * MIB,
    'recovery_output': 64 * MIB, 'header_output': 64 * MIB,
    'command_body': 32 * MIB,
}


def require(condition, label):
    if not condition:
        raise ValueError(label)


def same(a, b):
    """JSON equality without conflating booleans and integers."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(v, b[k]) for k, v in a.items())
    if isinstance(a, list):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


@dataclass(frozen=True)
class Extent:
    # fixed includes quotes, separators, brackets and literal tokens;
    # text and hex are unescaped UTF-8 bytes and pre-hex binary bytes.
    fixed: int = 0
    text: int = 0
    hex: int = 0
    decimal: int = 0

    def __add__(self, other):
        return Extent(self.fixed + other.fixed, self.text + other.text,
                      self.hex + other.hex, self.decimal + other.decimal)

    @property
    def bound(self):
        return self.fixed + 6 * self.text + 2 * self.hex + self.decimal

    def repeated(self, n):
        require(type(n) is int and n >= 0, 'invalid repetition')
        return Extent(n * self.fixed, n * self.text, n * self.hex, n * self.decimal)


def string_width(s):
    """Lean.Json escapeAux: quotes/backslash/LF/CR use two bytes; other
    controls use six, and non-control Unicode is emitted as UTF-8."""
    if s.isascii() and not re.search(r'["\\\x00-\x1f]', s):
        return 2 + len(s)
    result = 2
    for ch in s:
        n = ord(ch)
        require(not 0xd800 <= n <= 0xdfff, 'invalid Unicode scalar')
        if ch in '"\\\n\r':
            result += 2
        elif n < 32:
            result += 6
        else:
            result += len(ch.encode('utf-8'))
    return result


def _string_extent(s):
    # Recognising ASCII hex is safe even if a particular schema uses it as a
    # textual identifier: its encoding has the same width and no escapes.
    if len(s) % 2 == 0 and re.fullmatch('[0-9a-f]*', s):
        return Extent(fixed=2, hex=len(s) // 2)
    return Extent(fixed=2, text=len(s.encode('utf-8')))


def source_extent(value):
    """Build the Lean Extent algebra from schema values, without JSON encoding."""
    if value is None:
        return Extent(fixed=4)
    if type(value) is bool:
        return Extent(fixed=4 if value else 5)
    if type(value) is int:
        return Extent(decimal=len(str(value)))
    if type(value) is str:
        return _string_extent(value)
    if type(value) is list:
        out = Extent(fixed=2 + max(0, len(value) - 1))
        for x in value:
            out += source_extent(x)
        return out
    if type(value) is dict:
        require(all(type(k) is str for k in value), 'non-string JSON key')
        out = Extent(fixed=2 + max(0, len(value) - 1) + len(value))
        for k, v in value.items():
            out += _string_extent(k) + source_extent(v)
        return out
    raise ValueError('unsupported JSON value')


def encoded_width(value):
    """Count the actual Lean compact encoding without rendering it."""
    if value is None:
        return 4
    if type(value) is bool:
        return 4 if value else 5
    if type(value) is int:
        return len(str(value))
    if type(value) is str:
        return string_width(value)
    if type(value) is list:
        return 2 + max(0, len(value) - 1) + sum(map(encoded_width, value))
    if type(value) is dict:
        require(all(type(k) is str for k in value), 'non-string JSON key')
        return 2 + max(0, len(value) - 1) + sum(string_width(k) + 1 + encoded_width(v)
                                                        for k, v in value.items())
    raise ValueError('unsupported JSON value')


def _unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'duplicate JSON key')
        result[key] = value
    return result


def measure(value, *, lf=True, actual=None):
    """Return source bound and calculated bytes, optionally checking actual wire.

    ``actual`` is the complete one-frame bytes, including LF iff ``lf``.
    This validates widths and value, not JSON object order or provider truth.
    """
    extent = source_extent(value)
    width = encoded_width(value) + int(lf)
    bound = extent.bound + int(lf)
    require(width <= bound, 'source width bound')
    if actual is not None:
        require(type(actual) is bytes, 'actual frame must be bytes')
        if lf:
            require(actual.endswith(b'\n') and b'\n' not in actual[:-1], 'actual LF frame')
            body = actual[:-1]
        else:
            body = actual
        require(len(actual) == width, 'actual frame width')
        try:
            parsed = json.loads(body, object_pairs_hook=_unique,
                                parse_constant=lambda _: (_ for _ in ()).throw(ValueError('nonfinite JSON')))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ValueError('actual frame JSON') from exc
        require(same(parsed, value), 'actual frame value')
    return {'bytes': width, 'bound': bound, 'extent': asdict(extent), 'actualChecked': actual is not None}


def aggregate(items, capacity, *, lf=True):
    """Model an after-render cumulative guard, including the failing item.

    Values are constructed in order. ``constructed`` is cumulative serialized
    bytes through refusal, *not* an allocator or peak RSS measurement.
    """
    require(type(capacity) is int and capacity >= 0, 'invalid capacity')
    accepted = 0
    used = 0
    constructed = 0
    sizes = []
    bounds = []
    for item in items:
        measured = measure(item, lf=lf)
        size = measured['bytes']
        sizes.append(size)
        bounds.append(measured['bound'])
        constructed = used + size
        if constructed > capacity:
            return {'completed': False, 'accepted': accepted, 'retained': used,
                    'constructed': constructed, 'rejectedBytes': size,
                    'sizes': sizes, 'bounds': bounds, 'capacity': capacity}
        accepted += 1
        used = constructed
    return {'completed': True, 'accepted': accepted, 'retained': used,
            'constructed': constructed, 'rejectedBytes': None,
            'sizes': sizes, 'bounds': bounds, 'capacity': capacity}


def each(items, capacity, *, lf=True):
    """One independent frame/child per item, not a cumulative allowance."""
    rows = [measure(x, lf=lf) for x in items]
    return {'count': len(rows), 'total': sum(r['bytes'] for r in rows),
            'bound': sum(r['bound'] for r in rows),
            'max': max((r['bytes'] for r in rows), default=0),
            'capacity': capacity, 'fits': capacity is None or all(r['bytes'] <= capacity for r in rows)}


def pq_exchanges(raw, attempt, rows, *, binary, lock, mode='native'):
    """Reconstruct all native PQ requests from validated sites and original buffer.

    ``rows`` are the independently checked resolved rows. This function covers
    both hash and verify dispatches, including failed verification trials.
    """
    require(type(raw) is bytes, 'original block bytes')
    require(mode in ('native', 'local'), 'PQ mode')
    requests, replies = [], []
    backing = None
    for p in attempt['transparent']['pq']:
        i, ix = p['occurrence'], p['index']
        require(type(i) is int and 0 <= i < len(rows), 'PQ occurrence')
        row = rows[i]
        coins = [c for c in row['spent'] if c['kind'] == 'pq']
        require(type(ix) is int and 0 <= ix < len(coins), 'PQ input')
        start, stop = p['start'], p['stop']
        require(type(start) is int and type(stop) is int and 0 <= start <= stop <= len(raw)
                and raw[start:stop].hex() == p['script'], 'PQ original script')
        source_start, source_limit = int(row['signing']['start']), int(row['signing']['limit'])
        require(0 <= source_start <= start <= stop <= source_limit <= len(raw), 'PQ source interval')
        for e in p['events']:
            if mode == 'local' and e['operation'] == 'verify':
                continue
            require(type(binary) is str and type(lock) is str, 'PQ bound identities')
            if backing is None:
                backing = raw.hex()
            binding = {'id': attempt['resolution']['id'], 'job': str(attempt['generation']),
                       'epoch': str(projection.BRANCH), 'cut': attempt['resolution']['parent']['context'],
                       'occurrence': i, 'source': {'bytes': backing, 'start': str(source_start),
                                                    'limit': str(source_limit)},
                       'kind': 'pq', 'index': ix, 'span': [str(start), str(stop)], 'coin': coins[ix],
                       'body': p['body'], 'lockTime': p['lockTime'], 'sequence': p['sequence'],
                       'sighashVariant': 0, 'revision': bonsai.REVISION, 'parameterHash': PARAMETERS,
                       'binarySha256': binary, 'lockSha256': lock,
                       **{k: e[k] for k in ('pc', 'opcode', 'ordinal')}}
            request = {'binding': binding, 'operation': e['operation']}
            if e['operation'] == 'verify':
                request.update(key=e['key'], signature=e['signature'], message=p['message'],
                               context=b'ZcashT'.hex())
                reply = {'request': request, 'accepted': e['accepted']}
            else:
                require(e['operation'] in ('sha256', 'hash256'), 'PQ operation')
                request['input'] = e['input']
                reply = {'request': request, 'output': e['output']}
            requests.append(request)
            replies.append(reply)
    return requests, replies


def check_actual_sequence(expected, actual):
    """Check complete actual JSONL sequence and exact reconstructed values."""
    require(len(expected) == len(actual), 'frame cardinality')
    return [measure(value, actual=wire) for value, wire in zip(expected, actual)]


def signing_frames(generation, jobs, limits):
    """Checked localBlakeFor batches, not Script child exchanges. Repeated
    verification candidates have different signingRequest coordinates."""
    for job in jobs:
        for ordinal, event in enumerate(job['events']):
            if event['kind'] != 'verify':
                continue
            index = job['input']
            signing = 4 + (index + ordinal) ** 2 + index
            require(all(0 <= n < 2**64 for n in (generation, job['transaction'], index, signing)),
                    'old signing coordinate')
            for layer in job['layers']:
                require(0 < len(layer) <= limits['script_batch'], 'old signing batch cardinality')
                sizes = [len(node['input']) // 2 for node in layer]
                require(max(sizes) <= limits['blake_input'] and sum(sizes) <= limits['blake_batch_input'],
                        'old signing input capacity')
                yield [dict(kind='blake', identity=dict(job=generation, occurrence=job['transaction'],
                    index=index, signingRequest=signing, version=6 if job['version'] == 6 else None,
                    stage=node['stage']), personalization=node['personalization'], input=node['input'])
                    for node in layer]


def header_frames(exchange, local=None):
    """Charge native pipes separately from the retained in-process observation."""
    request = each(() if exchange is None else (exchange['request'],), None)
    response = each(() if exchange is None else (exchange,), LIMITS['header_output'])
    require(response['fits'], 'headerResponse representation limit')
    sizes = {'headerRequest': request, 'headerResponse': response}
    if local is not None:
        sizes['localEquihashObservation'] = each((local,), None, lf=False)
    return sizes


def attempt_frames(raw, attempt, old, rows, *, mode, binary=None, lock=None,
                   pq_actual=None, limits=None):
    """Price a previously semantically validated attempt and reconstructed old jobs.

    ``old`` is the enriched result of nu8_acceptance_scripts.check_scripts;
    ``rows`` are validated resolution rows. For native PQ, pass selected binary
    and lock digests and optionally raw stderr diagnostic lines in exact order.
    Limits are overrideable only for explicitly labelled test-limit controls.
    Shielded/recovery/tree request values must first pass the corresponding
    nu8_acceptance_stages and nu8_resource_counts semantic reconstruction.
    """
    limits = {**LIMITS, **(limits or {})}
    require(mode in ('native', 'local'), 'PQ mode')
    legacy, pq = (attempt['transparent'][k] for k in ('legacy', 'pq'))
    script = list(script_lines(attempt, legacy, old))
    mixed = attempt.get('shielded', [])
    recovery = attempt.get('recovery', [])
    for row in mixed:
        bundle = row['request']['bundle']
        for field in ('spends', 'outputs', 'actions'):
            if field in bundle:
                require(type(bundle[field]) is list and len(bundle[field]) < limits['mixed_items_exclusive'],
                        'mixed item count limit')
    mixed_requests = [x['request'] for x in mixed]
    mixed_responses = [x['response'] for x in mixed]
    out = {
        'scriptRequests': each((q for q, _ in script), limits['script_request']),
        'scriptResponses': each((r for _, r in script), limits['script_response']),
        'oldSigningFrames': each(signing_frames(attempt['generation'], old, limits), limits['script_request']),
        'oldRetention': aggregate((x['events'] for x in old), limits['old_retained'], lf=False),
        'legacyRetention': aggregate(legacy, limits['legacy_retained'], lf=False),
        'pqRetention': aggregate(pq, limits['pq_retained'], lf=False),
        # runWithTrace constructs every JSON job before its encoding loop.
        'mixedJobConstruction': each(mixed_requests, None, lf=False),
        'mixedRequests': aggregate(mixed_requests, limits['mixed_request']),
        'mixedResponses': aggregate(mixed_responses, limits['mixed_output']),
        'recoveryRequests': each((x['request'] for x in recovery), limits['recovery_request']),
        # External response values are observations, not source-derived bounds.
        # Availability and provider correctness are separate assumptions.
        'recoveryResponses': each((x['response'] for x in recovery), limits['recovery_output']),
        'treeRequests': each(([x['request']] for family in ('action', 'sapling')
                              for x in attempt.get(family, [])), limits['tree_frame']),
        'treeResponses': each((x['replies'] for family in ('action', 'sapling')
                               for x in attempt.get(family, [])), limits['tree_frame']),
    }
    requests, replies = pq_exchanges(raw, attempt, rows, binary=binary, lock=lock, mode=mode)
    out['pqRequests'] = each(requests, limits['pq_request'])
    out['pqResponses'] = each(replies, limits['pq_output'])
    if pq_actual is not None:
        check_actual_sequence(replies, pq_actual)
        out['pqActualChecked'] = len(replies)
    return out


def command_frames(request, response, *, request_actual=None, response_actual=None,
                   command_body_limit=LIMITS['command_body'], response_limit=None):
    """Account command and publication response separately (LF excluded from
    the request-body guard). Response limits belong to the selected harness."""
    q = measure(request, actual=request_actual)
    r = measure(response, actual=response_actual)
    return {'request': q, 'response': r, 'requestBodyLimit': command_body_limit,
            'requestFits': q['bytes'] - 1 <= command_body_limit,
            'responseLimit': response_limit,
            'responseFits': None if response_limit is None else r['bytes'] <= response_limit}
