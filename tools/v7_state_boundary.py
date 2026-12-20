"""One compiled JSONL session. Bracket every refusal with genuine V7 authorizations."""
from copy import deepcopy

from review_transport import require
from v7_block_qualification import frames
import v7_block_reference as block
from v7_digest_json import encoded, equal, loads
import v7_reference as wire
import v7_state_reference as state


TRACE = ('saplingTrace', 'actionTrace')


def attempt(baseline, job):
    """Reindex only the compression jobs of a fully checked, identical input."""
    out = deepcopy(baseline)
    for channel in TRACE:
        for row in out[channel]:
            row['request']['job'] = job
            row['replies'][0]['request']['job'] = job
    return out


def _original(q):
    return {k: v for k, v in q.items() if k not in ('retained', 'authorize', 'shaRows')}


def _named(q, name):
    return dict(q, id=name, resolver=dict(q['resolver'], id=name))


def _budget(q, amount):
    return dict(q, budget=amount, resolver=dict(q['resolver'], budget=str(amount)))


def _refusals(good, invalid):
    framed = block.expected(dict(_original(good), framingOnly=True))
    tx = framed['occurrences'][1]
    start, stop = tx['span']
    # The first transaction still fits. The second misses by one byte.
    yield 'matching-budget', _budget(good, stop - start - 1)
    yield 'count-budget', dict(good, countBudget=framed['count'] - 1)
    value = tx['envelope']['value']
    for role in ('deltas', 'effects', 'auths'):
        for entry in value[role]:
            if int(entry[0]) == 3:
                entry[1] = '7'
    raw = bytearray.fromhex(good['sourceHex'])
    raw[start:stop] = wire.encode(value)
    require(len(raw) == good['limit'], 'variant changed framing')
    yield 'unsupported-variant', dict(good, sourceHex=raw.hex(), shaRows=[])
    yield 'unsupported-mode', dict(good, context=dict(good['context'], mode='other'))
    raw = bytearray.fromhex(good['sourceHex'])
    raw[good['start'] + 36] ^= 1
    bad = dict(good, sourceHex=raw.hex())
    yield 'wrong-merkle', dict(bad, shaRows=block.sha_rows(_original(bad)))
    for key in ('job', 'epoch', 'budget'):
        yield 'foreign-' + key, dict(good, resolver={**good['resolver'], key: str(int(good['resolver'][key]) + 1)})
    bad = deepcopy(good)
    anchors = bad['retained']['pools']['orchard']['anchors']
    anchors.append(anchors[0])
    yield 'duplicate-anchor', bad
    yield 'ambiguous-sha', dict(good, shaRows=[*good['shaRows'], good['shaRows'][0]])
    yield 'missing-sha', dict(good, shaRows=[])
    yield 'envelope-budget', _budget(good, 2_000_001)
    yield 'missing-id', encoded({k: v for k, v in good.items() if k != 'id'})
    yield 'duplicate-id', b'{"\\u0069d":"foreign",' + encoded(good)[1:]
    yield 'malformed-json', b'{"id":"untrusted",\n'
    yield invalid['id'], invalid


def _early(line, trees):
    """Model the selected request defects before the ordinary block reader."""
    def failure(ident, code, category, stage, retained=None):
        return dict(id=ident, retained=retained, error=code, detail=dict(category=category, stage=stage),
                    native=[], saplingTrace=[], actionTrace=[])
    try:
        q = loads(line)
    except ValueError:
        return failure(None, 'request', 'request', 'json')
    if type(q.get('id')) is not str:
        return failure(None, 'request', 'request', 'envelope')
    ident, resolver = q['id'], q['resolver']
    if (ident, q['job'], q['context']['epoch'], q['budget']) != (
            resolver['id'], int(resolver['job']), int(resolver['epoch']), int(resolver['budget'])):
        return failure(ident, 'request', 'request', 'association')
    if q['budget'] > 2_000_000 or q['limit'] - q['start'] > 256 * 1024 or len(resolver['entries']) > 4096:
        return failure(ident, 'limit', 'resource', 'envelope')
    for pool in q['retained']['pools'].values():
        for field in ('anchors', 'nullifiers'):
            if len(dict(pool[field])) != len(pool[field]):
                return failure(ident, 'parent', 'parent', 'retained')
    if len({r['input'] for r in q['shaRows']}) != len(q['shaRows']):
        return failure(ident, 'request', 'request', 'shaRows')
    expected = state.expected({k: v for k, v in q.items() if k != 'shaRows'}, trees)
    # Block preflight precedes SHA; an empty table can't mask a raw refusal.
    if not q['shaRows'] and block.sha_rows(_original(q)):
        return failure(ident, 'provider', 'provider', 'block', q['retained'])
    return dict(expected, saplingTrace=[], actionTrace=[])


def _plan(selection, requests, results, trees):
    pairs = {q['id']: (q, r) for q, r in zip(requests, results, strict=True)}
    good, complete = pairs['native-orchard']
    invalid, rejected = pairs['native-invalid-orchard-binding']
    require(complete.get('scope') == 'v7-shielded' and complete['native'] and rejected['native'] and
            equal(good['retained'], invalid['retained']) and good['authorize'], 'wrong boundary witnesses')
    lines, wanted, cases = [], [], []
    job = 0

    def positive(name):
        nonlocal job
        job += 1
        lines.append(encoded(_named(good, name)))
        wanted.append(dict(attempt(complete, job), id=name))

    positive('boundary-start')
    for (name, q), (label, code, detail) in zip(_refusals(good, invalid), selection, strict=True):
        require(name == label, 'wrong boundary selection')
        if q is invalid:
            job += 1
            lines.append(encoded(q))
            middle = attempt(rejected, job)
        else:
            line = q if isinstance(q, bytes) else encoded(_named(q, name))
            lines.append(line)
            middle = _early(line, trees)
            if middle['retained'] is not None:
                job += 1
                require(equal(middle['retained'], good['retained']), 'different imported parent: ' + name)
        require(middle.get('error') == code and equal(middle.get('detail'), detail),
                'wrong independently selected boundary: ' + name + ': ' + str(middle.get('detail')))
        wanted.append(middle)
        positive('healthy-after-' + name)
        cases.append(dict(id='boundary-' + name, family='state-boundary',
                          outcome=detail['category'] + ':' + detail['stage'] + '-then-authorized'))
    return b''.join(lines), wanted, cases


def _compare(wanted, actual):
    require(len(wanted) == len(actual), 'boundary results differ: cardinality')
    for expected, result in zip(wanted, actual, strict=True):
        require(equal(expected, result), 'boundary results differ: ' + str(expected['id']))


def check(output, selection, requests, results, trees, invoke=None):
    payload, wanted, cases = _plan(selection, requests, results, trees)
    source, response = output / 'boundary.stdin', output / 'boundary.jsonl'
    if invoke is not None:
        source.write_bytes(payload)
        response.write_bytes(invoke(payload))
    require(source.read_bytes() == payload, 'different boundary request bytes')
    actual = frames(response)
    _compare(wanted, actual)
    # A truncated loop and a stale success with the correct ID must both fail.
    index = next(i for i, row in enumerate(wanted) if row['id'] == 'healthy-after-foreign-job')
    stale = dict(actual[index - 2], id=actual[index]['id'])
    for label, replacement, reason in (
            ('missing-continuation', [], 'cardinality'),
            ('stale-continuation-job', [stale], wanted[index]['id'])):
        try:
            _compare(wanted, actual[:index] + replacement + actual[index + 1:])
        except ValueError as exc:
            require(str(exc) == 'boundary results differ: ' + reason, 'wrong boundary control: ' + label)
        else:
            raise ValueError('accepted ' + label)
        cases.append(dict(id='reject-' + label, family='state-consumer', outcome='rejected'))
    return cases
