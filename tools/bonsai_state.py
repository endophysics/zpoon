"""Typed comparisons and receipt checks for stateful Bonsai qualifications."""
import math
from pathlib import Path

from bonsai_programs import LOCK
from bonsai_session import MAX_FRAME, MAX_STDOUT
from observations import canonical_hash, sha256
from v7_digest_json import loads, equal


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value, label):
    require(type(value) is int and value >= 0, label + ': expected nonnegative integer')
    return value


def seconds(value):
    require(type(value) in (int, float) and 0 <= value <= 1800 and
            (type(value) is int or math.isfinite(value)), 'invalid elapsed seconds')


def compare(actual, expected, actual_nonce, expected_nonce, path=(), jobs=None):
    """Compare all fields, allowing only the protocol's session-specific receipt IDs."""
    nonce = (path == ('session',) or path[-2:] == ('scope', 'session') or
             len(path) >= 2 and path[-2:] == ('owner', 0) or
             len(path) >= 2 and path[-2:] == ('ticket', 0) or
             len(path) >= 3 and path[-3] == 'issued' and path[-1] == 1)
    if nonce:
        require(type(actual) is int and type(expected) is int and actual == actual_nonce and expected == expected_nonce,
                'receipt nonce mismatch at ' + repr(path))
        return
    if path and path[-1] == 'id' and len(path) >= 2 and path[-2] in ('resolution', 'signing'):
        suffix_a = str(jobs[1]) if jobs else expected.split(':', 1)[1] if type(expected) is str and ':' in expected else ''
        suffix_b = str(jobs[0]) if jobs else suffix_a
        require(type(actual) is str and type(expected) is str and
                actual == str(actual_nonce) + ':' + suffix_a and
                expected == str(expected_nonce) + ':' + suffix_b, 'receipt id mismatch at ' + repr(path))
        return
    if jobs and path and path[-1] in ('job', 'generation', 'treeJob'):
        source, target = (jobs[2], jobs[3]) if path[-1] == 'treeJob' or ('sapling' in path or 'action' in path) else (jobs[0], jobs[1])
        if 'shielded' in path and path[-1] == 'job':
            source, target = str(source), str(target)
        require(type(actual) is type(target) and type(expected) is type(source) and actual == target and expected == source,
                'job mismatch at ' + repr(path))
        return
    require(type(actual) is type(expected), 'type mismatch at ' + repr(path))
    if isinstance(actual, dict):
        require(actual.keys() == expected.keys(), 'fields mismatch at ' + repr(path))
        for key in actual:
            compare(actual[key], expected[key], actual_nonce, expected_nonce, path + (key,), jobs)
    elif isinstance(actual, list):
        require(len(actual) == len(expected), 'length mismatch at ' + repr(path))
        for i, (a, b) in enumerate(zip(actual, expected)):
            compare(a, b, actual_nonce, expected_nonce, path + (i,), jobs)
    else:
        require(actual == expected, 'value mismatch at ' + repr(path))


def events(value):
    if isinstance(value, dict):
        if value.get('operation') == 'verify':
            require(type(value.get('accepted')) is bool, 'verify accepted must be boolean')
            yield value
        for child in value.values():
            yield from events(child)
    elif isinstance(value, list):
        for child in value:
            yield from events(child)


def frames(path, count):
    result = []
    total = 0
    with Path(path).open('rb') as stream:
        while line := stream.readline(MAX_FRAME + 1):
            total += len(line)
            require(len(line) <= MAX_FRAME and total <= MAX_STDOUT, 'retained output limit')
            require(line.endswith(b'\n') and b'\r' not in line, 'unterminated or non-LF retained frame')
            result.append(loads(line.decode('utf-8')))
            require(len(result) <= count, 'surplus retained frame')
    require(len(result) == count, 'missing retained frame')
    return result


def same(a, b, label):
    # Avoid serializing multi-megabyte state trees merely to compare them.
    def identical(x, y):
        if type(x) is not type(y):
            return False
        if isinstance(x, dict):
            return x.keys() == y.keys() and all(identical(x[k], y[k]) for k in x)
        if isinstance(x, list):
            return len(x) == len(y) and all(identical(u, v) for u, v in zip(x, y))
        return equal(x, y) if isinstance(x, float) else x == y
    require(identical(a, b), label)


# Native stderr is not free-form logging. These are the two fixed upstream
# verify records (H602 bad/good) after removing only the four launch bindings.
TRACE = {
    False: 'dee2be13515c5efb4c5c9a45e765ade390ca88e7dd31b1c8f41967bc3879fe47',
    True: '5b9ba8a3238050344c1bee0236cf528baf8629dcc299e58889debe5566ad322f',
}


def diagnostics(text, mode, nonce, binary, *, selection=False):
    if mode == 'local':
        require(text == '', 'unexpected local provider diagnostic')
        return
    require(text.endswith('\n') and text.count('\n') == 2 and '\r' not in text, 'native diagnostic frames')
    jobs = ((601, True), (604, True)) if selection else ((3, False), (4, True))
    for line, (job, verdict) in zip(text[:-1].split('\n'), jobs, strict=True):
        row = loads(line)
        require(isinstance(row, dict) and isinstance(row.get('request'), dict)
                and isinstance(row['request'].get('binding'), dict), 'native diagnostic shape')
        same(row.get('accepted'), verdict, 'native diagnostic verdict')
        binding = row['request']['binding']
        for field, value in {'id': f'{nonce}:{job}', 'job': str(job),
                             'binarySha256': binary, 'lockSha256': sha256(LOCK)}.items():
            same(binding.pop(field, None), value, 'native diagnostic ' + field)
        require(canonical_hash(row) == TRACE[verdict], 'native diagnostic request')
