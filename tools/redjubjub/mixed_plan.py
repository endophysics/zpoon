"""Frozen NU7 checked history and its two genuine Sapling H429 siblings."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sapling_reference import read_block

# default.stdin.raw is the actual checked input, including recovered coinbase
# outputs. The older checked siblings supply original blocks, NOT the profile.
PINS = {
    'profile.json': 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
    'initialize.jsonl': '1f5cbda8e0e0e43d425578c078ba265feb8056af09dfa33e4c578c3300b1ec76',
    'checkpoint-index.jsonl': '0c91330209d916ab343f3ff689fb021054407f24209e066128623600afd85ba9',
    'default.stdin.raw': '2d881105562f5dc78a3c917f3102c232b109895540d67749c23157dbd8fe6061',
    'issued-states.jsonl': '5e64880b2aa51dd8a1fcf6683c601502c36103d279534c6debe331bb37acfbba',
}
# Retain the complete last JSONL frames and pin the original streams separately.
SLICES = {
    'v5.json': ('sapling-context-v5-checked-attempts.jsonl',
                '1a319a3a95dc81a910caebd4363c2a4f45330d6cc3bed65d75b6596039de8f14',
                '5eaface89980f285e816b1a80fbb995511446d8308cdc2f59ceec9d69c33951b'),
    'v6.json': ('sapling-context-v6-checked-attempts.jsonl',
                '120c138727893429ae40f5e7ccff69db9dfd7125f668902917867933944ce2d5',
                '32a96c14409b9c7ee77877ecf95a205338dedce92c90d8d92d930ae8ef7076ce'),
    'v5-baseline.json': ('sapling-context-v5-checked.stdout.log',
                         'a38f3823ca501fc3650dcc8459b9c408da5ac86018be40a2350098b3bd9ddddc',
                         '87cda3a6f0f03c0b7f27bdd393df48f858deed18b5ea3c89f63e74f80e3441de'),
}
PREFIX = (108, 280, 281, 297, 412, 425, 426)
FORKS = ('v5', 'v6')
ROLES = ('spend', 'binding')
HINTS = ('copied-binding-key', 'spend-coordinate', 'output-coordinates', 'output-proof',
         'spend-signature', 'binding-signature', 'count-only')
SCHEDULE = ('wrong-tx-index', 'omitted-receipt', 'reordered-receipts')
ASSOCIATION = (*SCHEDULE, 'failed-surplus', 'success-amount', 'success-order', 'failed-amount', 'failed-order')


def require(value, message):
    if not value:
        raise ValueError(message)


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def same(got, expected, message):
    require(wire(got) == wire(expected), message)


def digest(path):
    with path.open('rb') as stream:
        return sha256_stream(stream)


def sha256_stream(stream):
    h = sha256()
    for data in iter(lambda: stream.read(1024 * 1024), b''):
        h.update(data)
    return h.hexdigest()


def identity(path):
    return {'sha256': digest(path), 'bytes': path.stat().st_size}


def frame(raw):
    def strict(pairs):
        value = dict(pairs)
        require(len(value) == len(pairs), 'duplicate JSON member')
        return value

    def reject(value):
        raise ValueError(f'not an integer: {value}')

    return json.loads(raw, object_pairs_hook=strict, parse_float=reject, parse_constant=reject)


def rows(path):
    with path.open('rb') as stream:
        for line in stream:
            require(line.endswith(b'\n'), 'unterminated frame')
            yield frame(line)


def receipts(item):
    return item['finalize']['receipts']


def sapling(items):
    # H281 also contains a legacy batch; it must stay on the old route.
    row, = (r for r in items if r['job']['kind'] == 6 and
            ('saplingAuthorization' in r or 'saplingFailure' in r))
    return row


def bundle(item, profile):
    job = sapling(receipts(item))['job']
    raw = bytes.fromhex(item['request']['sourceHex'])
    result, = read_block(raw, profile_bytes=profile, height=job['height'],
                         previous_outputs={job['txIndex']: job['previousOutputs']})
    return result


def originals(path):
    for name, pin in {**PINS, **{k: v[2] for k, v in SLICES.items()}}.items():
        same(digest(path / name), pin, f'issued source {name}')
    prefix = list(rows(path / 'default.stdin.raw'))
    same(len(prefix), 429, 'canonical prefix length')
    tips = {key: frame((path / f'{key}.json').read_bytes()) for key in FORKS}
    # The profile is part of every job identity. A receipt from the original
    # fork is not a usable comparison under the new generation of the profile.
    for tip in tips.values():
        for r in receipts(tip):
            r['job']['profileSha256'] = PINS['profile.json']
    same(tips['v6']['request']['sourceHex'], prefix[-1]['request']['sourceHex'], 'V6 raw sibling')
    same(receipts(tips['v6']), receipts(prefix[-1]), 'V6 profile-only rebind')
    tips['v6'] = prefix.pop()
    return prefix, tips


def changed(tip, profile, role):
    spans = bundle(tip, profile).source_spans
    start, stop = spans['bindingSignature'] if role == 'binding' else spans['spends'][0]['spendAuthSig']
    raw = bytearray.fromhex(tip['request']['sourceHex'])
    require(stop - start == 64 and raw[stop-1] < 128, 'signature scalar span')
    # Retain the PoW-checked header and effecting bytes. Authorization is now
    # stale; the point of this case is the local gate *before* checkHeaderM.
    raw[stop-1] |= 128
    item = deepcopy(tip)
    item['request']['sourceHex'] = raw.hex()
    for r in receipts(item):
        r['job']['rawSha256'] = sha256(raw).hexdigest()
    return item


def native_plan(prefix, tips, profile):
    for height in PREFIX:
        item = prefix[height-1]
        yield f'h{height}', item, [sapling(receipts(item))['job']]
    for key, tip in tips.items():
        yield key, tip, [r['job'] for r in receipts(tip)]
        for role in ROLES:
            item = changed(tip, profile, role)
            yield f'{key}-{role}', item, [r['job'] for r in receipts(item)]


def native_frames(plan):
    yield {'schemaVersion': 2, 'command': 'hello'}
    for _, item, jobs in plan:
        yield {'schemaVersion': 2, 'command': 'project', 'rawBlock': item['request']['sourceHex']}
        yield {'schemaVersion': 2, 'command': 'execute', 'jobs': jobs}


def alter(tip, other, fault):
    item = deepcopy(tip)
    rs = receipts(item)
    row = sapling(rs)
    obs = row['saplingAuthorization']
    foreign = sapling(receipts(other))['saplingAuthorization']
    idx = rs.index(row)
    if fault == 'copied-binding-key':
        obs['bindingKey'] = foreign['bindingKey']
    elif fault == 'spend-coordinate':
        obs['spends'][0]['inputs'][0:2] = foreign['spends'][0]['inputs'][0:2]
    elif fault == 'output-coordinates':
        first, second = obs['outputs']
        first['inputs'], second['inputs'] = second['inputs'], first['inputs']
    elif fault == 'output-proof':
        obs['outputs'][1]['proof'] = obs['outputs'][0]['proof']
    elif fault == 'spend-signature':
        obs['spends'][0]['signature'] = foreign['spends'][0]['signature']
    elif fault == 'binding-signature':
        obs['bindingSignature'] = foreign['bindingSignature']
    elif fault == 'count-only':
        del row['saplingAuthorization']
    elif fault == 'wrong-tx-index':
        row['job']['txIndex'] = 0
    elif fault == 'omitted-receipt':
        rs.pop(idx)
    elif fault == 'reordered-receipts':
        rs[idx], rs[idx+1] = rs[idx+1], rs[idx]
    else:
        raise ValueError(fault)
    require(item != tip, f'no-op fault: {fault}')
    return item


def attempts(key, tips, profile, native):
    """All attempts extend the same H428 until the one final publication."""
    tip = tips[key]
    other = tips['v6' if key == 'v5' else 'v5']
    for fault in (*HINTS, *SCHEDULE):
        yield fault, alter(tip, other, fault)
    for role in ROLES:
        wrong = changed(tip, profile, role)
        # Contradictory claims are adapter controls. They are never labelled
        # as actual native answers or as consensus-invalidity evidence.
        yield f'false-success-{role}', wrong
        negative = deepcopy(wrong)
        negative['finalize']['receipts'] = native[f'{key}-{role}']
        if role == 'spend':
            false_failure = deepcopy(tip)
            target = sapling(receipts(false_failure))
            refused = sapling(receipts(negative))
            target.update(refused, job=target['job'])
            del target['saplingAuthorization']
            yield 'failed-surplus', deepcopy(false_failure)
            # A real failed group terminates the native vector at this job.
            rows = receipts(false_failure)
            del rows[rows.index(target)+1:]
            yield 'false-refusal', false_failure
            if key == 'v5':
                for status, candidate in (('success',tip),('failed',false_failure)):
                    for fault in ('amount','order'):
                        forged = deepcopy(candidate)
                        previous = sapling(receipts(forged))['job']['previousOutputs']
                        require(len(previous)==2 and previous[0]['value']==94000 and
                                previous[0]!=previous[1], 'expected two distinguishable V5 inputs')
                        if fault=='amount':
                            previous[0]['value'] += 1
                        else:
                            previous.reverse()
                        yield status+'-'+fault, forged
        yield f'invalid-{role}', negative
    yield 'continue', {**tip, 'finalize': {**tip['finalize'], 'receipts': native[key]}}


def fork_frames(key, prefix, tips, profile, native):
    yield from prefix
    for job, (label, item) in enumerate(attempts(key, tips, profile, native), 429):
        yield {**item, 'request': {**item['request'], 'job': job, 'id': f'{key}-{label}'}}
