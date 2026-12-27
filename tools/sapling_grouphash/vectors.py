"""Bounded component inventory and independent public-data expectations."""
from hashlib import blake2b, blake2s, sha256
import json
from pathlib import Path
import sys

# The detached bundle retains the exact shared references and their bootstrap.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sapling_reference as ref
from redjubjub.arithmetic_reference import verify

URS = b'096b36a5804bfacef1691e173c366a47ff5ba84a44f26ddd7e8d9f79d5b42df0'
PH = b'Zcash_PH'
BINARY = (bytes([128, 255, 1, 2, 3, 4, 5, 0]), bytes([255, 0, 127, 128, 3]))
H429 = '32a96c14409b9c7ee77877ecf95a205338dedce92c90d8d92d930ae8ef7076ce'
FIXED = [('value', b'Zcash_cv', b'v'), ('randomness', b'Zcash_cv', b'r'),
         ('spend', b'Zcash_G_', b''), ('proving', b'Zcash_H_', b''),
         ('position', b'Zcash_J_', b''), ('note', PH, b'r')]
FIXED += [(f'segment-{i+1}', PH, i.to_bytes(4, 'little')) for i in range(6)]


def require(ok, label):
    if not ok:
        raise ValueError(label)


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False) + '\n').encode()


def word(n):
    return n.to_bytes(32, 'little').hex()


def encoded(p):
    if p is None:
        return None
    return {'u': word(p[0]), 'v': word(p[1]), 'encoding': ref.encode(p)}


def digest_stage(digest):
    try:
        pt = ref.point(digest)
    except ref.ReferenceError:
        return dict(decoded=None, cleared=None, result=None)
    cleared = ref.scale(pt, 8)
    return dict(decoded=encoded(pt), cleared=encoded(cleared), result=encoded(None if cleared == ref.IDENTITY else cleared))


def hash_stage(domain, tag, change=None):
    framed = URS + tag
    person = domain
    if change == 'decoded-beacon':
        framed = bytes.fromhex(URS.decode()) + tag
    elif change == 'suffix-beacon':
        framed = tag + URS
    elif change == 'personalization-in-message':
        framed, person = domain + framed, bytes(8)
    digest = (blake2b if change == 'blake2b-256' else blake2s)(framed, digest_size=32, person=person).digest()
    stages = digest_stage(digest)
    if change == 'omit-cofactor' and stages['decoded'] is not None:
        stages['cleared'] = stages['result'] = stages['decoded']
    elif change == 'subgroup-before-clear' and stages['decoded'] is not None:
        if ref.scale(ref.point(digest), ref.R) != ref.IDENTITY:
            stages.update(cleared=None, result=None)
    return dict(tag=tag.hex(), input=framed.hex(), digest=digest.hex(), **stages)


def call(id, op, d, m, **fields):
    return dict(id=id, op=op, domain=d.hex(), message=m.hex(), **fields)


def binding_input(data):
    # The source and receipt are the old configured V6 H429 frame, not issued
    # by this campaign. Independently parse/signing-hash its original tx index.
    raw_frame = (data / 'h429.jsonl').read_bytes()
    require(sha256(raw_frame).hexdigest() == H429, 'binding: wrong original frame')
    frame = json.loads(raw_frame)
    raw = bytes.fromhex(frame['request']['sourceHex'])
    receipt, = (r for r in frame['finalize']['receipts'] if 'saplingAuthorization' in r)
    job, observed = receipt['job'], receipt['saplingAuthorization']
    require(job['height'] == 429 and job['txIndex'] == 1 and
            job['rawSha256'] == sha256(raw).hexdigest() and receipt['ok'] is True, 'binding: changed owner')
    block, stop = ref.v6_reference._block(raw, 0, len(raw))
    row = block['transactions'][job['txIndex']]
    require(stop == len(raw) and row['classification'] == 'v6', 'binding: wrong V6 source')
    tx = ref.zip229_reference.parse(raw, *row['location'])
    context = {'target': 'shielded', 'inputIndex': None, 'hashType': None, 'previousOutputs': job['previousOutputs']}
    msg = ref.zip229_reference.signature_tree(tx, context)['digest']
    spend, = tx.sapling_spends
    spends = [spend.cv.hex()]
    outputs = [o.cv.hex() for o in tx.sapling_outputs]
    rounded = int.from_bytes(tx.sapling_value_balance, 'little', signed=True)
    start, stop = row['location']
    q = dict(id='original-h429-v6', op='binding', rawSha256=job['rawSha256'], ordinal=1,
             transaction=raw[start:stop].hex(), receipt=receipt,
             spends=spends, outputs=outputs, balance=rounded, message=msg,
             rk=spend.rk.hex(), spendSig=spend.spend_auth_sig.hex(), bindingSig=tx.sapling_binding_sig.hex())
    require(len(outputs) == 2 and rounded == observed['balance'] != 0 and msg == observed['sighash'] and
            q['spendSig'] == observed['spends'][0]['signature'] and q['bindingSig'] == observed['bindingSignature']
            and q['rk'] == observed['spends'][0]['rk'] and spends == [r['cv'] for r in observed['spends']] and
            outputs == [r['cv'] for r in observed['outputs']], 'binding: original call readback')
    return q, observed['bindingKey']


def cases(data):
    binding, _ = binding_input(data)
    d, m = BINARY
    binary = call('binary-first', 'find', d, m)
    yield binary
    yield call('binary-single-refusal', 'hash', d, m + b'\0')
    yield call('binary-zero', 'find', d, m[:-1]+b'\0')
    for name, personal, tag in FIXED:
        index = {'segment': int(name.split('-')[1])} if name.startswith('segment-') else {}
        yield call(name, 'find', personal, tag, fixed=name, **index)
    yield call('wide-segment', 'find', PH, (256).to_bytes(4, 'little'), segment=257)
    yield call('max-segment', 'find', PH, b'\xff'*4, segment=2**32)
    for size in (0, 1, 2, 62, 63, 64, 65, 127, 128, 129):
        original = bytes((255 - i) % 256 for i in range(size))
        yield call(f'block-{size}', 'hash', d, original)
        if size in (0, 62, 63, 64):
            yield call(f'find-block-{size}', 'find', d, original)
    for size in (7, 9):
        yield call(f'bad-domain-{size}', 'hash', bytes(size), m)
    for name, n in [('identity', 1), ('order-two', ref.Q - 1), ('order-four', 0),
                    ('zero-sign', (1 << 255) + 1), ('zero-sign-order-two', (1 << 255) + ref.Q - 1),
                    ('v-is-q', ref.Q), ('nonsquare', 2)]:
        yield dict(id='probe-' + name, op='digest', digest=word(n))
    for id, hits in [('model-exhausted', []), ('model-last-byte', [255]), ('model-minimum', [254, 1, 255])]:
        yield dict(id=id, op='search-model', hits=hits)
    yield binding
    yield dict(binary, id='binary-continuation')
    yield dict(binding, id='binding-continuation')


def selected_rows(data):
    planning = json.loads((data / 'planning.json').read_bytes())
    require(planning['urs_ascii'].encode() == URS and len(planning['cases']) == len(FIXED), 'planning roster')
    return dict(zip((n for n, _, _ in FIXED), planning['cases'], strict=True))


def expect(q, data, literals, lane):
    op = q['op']
    if op == 'binding':
        _, prior = binding_input(data)
        ss, os = ([ref.point(bytes.fromhex(cv)) for cv in q[k]] for k in ('spends', 'outputs'))
        balance = q['balance']
        value = ref.point(bytes.fromhex(literals['value']['encoded']))
        require(value == ref.VALUE_BASE, 'binding: source value base differs')
        key = ref.binding_key(ss, os, balance)
        require(key == prior, 'binding: independent key differs from retained original')
        randomness = ref.point(bytes.fromhex(literals['randomness']['encoded']))
        wrong_key = ref.encode(ref.add(ref.point(bytes.fromhex(key)),
                       ref.add(ref.scale(value, balance), ref.scale(randomness, -balance))))
        require(wrong_key != key, 'binding: value base switch did not change key')
        omitted_key, sign_key = ref.binding_key(ss, os[:-1], balance), ref.binding_key(ss, os, -balance)
        def auth(role, key, sig):
            return verify(role, key, q['message'], sig) == 'ok'
        result = dict(original=q, key=key, omittedKey=omitted_key, signKey=sign_key, wrongValueKey=wrong_key,
                      spend=auth('spend', q['rk'], q['spendSig']), binding=auth('binding', key, q['bindingSig']),
                      wrongSpendRole=auth('binding', q['rk'], q['spendSig']),
                      wrongBindingRole=auth('spend', key, q['bindingSig']),
                      omittedOutput=auth('binding', omitted_key, q['bindingSig']),
                      wrongSign=auth('binding', sign_key, q['bindingSig']),
                      wrongValueBase=auth('binding', wrong_key, q['bindingSig']))
        require(result['spend'] and result['binding'] and
                not any(result[k] for k in ('wrongSpendRole','wrongBindingRole','omittedOutput','wrongSign','wrongValueBase')),
                'accepted signatures and negative equations do not separate')
        if lane == 'lean':
            result['sourceAssociated'] = True
        return result
    if op == 'digest':
        return dict(original=q, **digest_stage(bytes.fromhex(q['digest'])))
    if op == 'search-model':
        return dict(original=q, counter=min(q['hits'], default=None))
    d, m = bytes.fromhex(q['domain']), bytes.fromhex(q['message'])
    if len(d) != 8:
        return dict(original=q, admission='lean-width' if lane == 'lean' else 'observer-width')
    attempts, counter = [], None
    for i in range(1 if op == 'hash' else 256):
        row = hash_stage(d, m if op == 'hash' else m + bytes([i]))
        attempts.append(row)
        if row['result'] is not None:
            if op == 'find':
                counter = i
            break
    result, fixed = attempts[-1]['result'], None
    if name := q.get('fixed'):
        planning = literals[name]
        require((d.decode(), m.hex(), counter) == (planning['domain_ascii'], planning['message_hex'],
                planning['counter']), name + ': independent counter or source bytes differ')
        fixed = encoded((int(planning['u'], 16), int(planning['v'], 16)))
        require(fixed == result and fixed['encoding'] == planning['encoded'], name + ': frozen literal differs')
        statuses = []
        for failure in attempts[:-1]:
            try:
                ref.point(bytes.fromhex(failure['digest']))
            except ref.ReferenceError as exc:
                statuses.append({'non-curve point': 'not-on-curve', 'noncanonical point': 'noncanonical-v',
                                 'noncanonical sign': 'zero-sign'}[str(exc)])
            else:
                statuses.append('clears-to-identity')
        require(statuses == planning['earlier_failures'], name + ': frozen refusal list differs')
    if result is not None:
        require(ref.scale(ref.point(bytes.fromhex(result['encoding'])), ref.R) == ref.IDENTITY,
                q['id'] + ': not a subgroup result')
    expected = dict(original=q, beacon=URS.hex(), attempts=attempts, counter=counter, result=result, fixed=fixed)
    if lane == 'sdk-search' and fixed is not None:
        expected['sdkFind'] = fixed
    return expected
