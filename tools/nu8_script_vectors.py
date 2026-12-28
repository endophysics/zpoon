"""Original V7 VM source vectors and omission/substitution controls for §6."""
from copy import deepcopy
from hashlib import sha256

from nu8_local_recovery_cases import digest, need, same, wire
import v7_legacy_cases as fixture
import v7_legacy_qualification as qualified
import v7_legacy_reference as reference

FLAGS = {
    'native': (), 'hashes': ('--local-script-hashes',), 'ecdsa': ('--local-ecdsa',),
    'combined': ('--local-script',), 'hashes-ecdsa': ('--local-script-hashes', '--local-ecdsa'),
    'ecdsa-hashes': ('--local-ecdsa', '--local-script-hashes'),
}
REUSED = ('legacy-multisig-later-key', 'legacy-untried-operand', 'legacy-untried-nonder',
          'legacy-skipped-data', 'legacy-empty-signature', 'legacy-high-s', 'legacy-hybrid-key',
          'legacy-two-distinct-signed', 'legacy-late-failure', 'legacy-retry', 'legacy-p2sh', 'legacy-bad-der')
ALGORITHMS = ('ripemd160', 'sha1', 'sha256', 'hash160', 'hash256')
BOUNDARIES = (0, 1, 55, 56, 63, 64, 65, 75, 76, 255, 256, 520)


def vectors(controls):
    all_rows = fixture.cases()
    same(digest(wire(all_rows).rstrip(b'\n')), controls['canonical_case_json_sha256'], 'prior original V7 corpus')
    old = {r[0]: r for r in all_rows}
    selected = [old[n] for n in REUSED]
    key, other = reference.public_key('a'), reference.public_key('b')
    p2pkh = b'\x76\xa9\x14' + reference.digest('hash160', key) + b'\x88\xac'
    redeem = fixture.push(other) + b'\xac\x91'
    # Spend correctly, consume a genuine false inside the P2SH branch, and
    # distinguish the two input messages and the outer and inner Script sites.
    positive = fixture._make([p2pkh, fixture.p2sh(redeem)])
    m1, m2 = fixture._messages(positive)
    fixture._replace_unlocks(positive, [fixture.push(reference.sign(m1)) + fixture.push(key),
                                       fixture.push(reference.sign(m2)) + fixture.push(redeem)])
    selected.append(('local-p2pkh-and-p2sh-negative-consumed', 'continuation', positive))
    # Put the five opcode bytes in unexecuted data as well as reaching all five.
    hashes = b'\x00\x63' + fixture.push(bytes(range(0xa6, 0xab))) + b'\x68'
    for i, n in enumerate(BOUNDARIES):
        data = bytes((0x81 + i + 37*j) % 256 for j in range(n))
        for a in range(5) if n in (0, 520) else (i % 5,):
            # A one-byte direct push may not use a small-integer equivalent.
            hashes += fixture.push(data) + bytes([0xa6+a]) + fixture.push(reference.digest(ALGORITHMS[a], data)) + b'\x88'
    hashes += b'\x51'
    selected.append(('local-reached-hash-boundaries', 'primitive', fixture._make([hashes])))
    x, y = reference.multiply(reference.test_scalar('a'))
    opposite = bytes([7 - (y & 1)]) + x.to_bytes(32, 'big') + y.to_bytes(32, 'big')
    q = fixture._make([fixture.push(opposite) + b'\xac\x91'])
    fixture._replace_unlocks(q, [fixture.push(reference.sign(fixture._messages(q)[0]))])
    selected.append(('local-hybrid-opposite-parity', 'encoding', q))
    # Restoration of the suffix makes the first failed key trial reachable. It
    # still never reaches the earlier serialized operand, a 2-of-2 early stop.
    q = deepcopy(old['legacy-untried-operand'][2])
    _, _, _, _, _, tr = fixture.coins._frame(q, q['transactions'][1])
    raw = bytes.fromhex(tr['inputs'][0]['auth']['scriptSig'][2])
    _, first, reached = list(reference.instructions(raw))
    fixture._replace_unlocks(q, [b'\x00' + fixture.push(first[3][:-1] + b'\x01') + fixture.push(reached[3])])
    selected.append(('local-untried-restored-suffix', 'operand', q))
    return [(n, f, dict(q, id=n)) for n, f, q in selected]


def records(response):
    return response.get('coverage', response.get('attempts', []))


def events(record, kind):
    return [e for e in record['events'] if e['kind'] == kind]


def reached(responses):
    by = {q['id']: records(q) for q in responses}
    first, second = by['local-p2pkh-and-p2sh-negative-consumed']
    same([first['outcome'], second['outcome']], ['ok', 'ok'], 'both consumed Script outcomes')
    same([(e['phase'], e['result']) for r in (first, second) for e in events(r, 'verify')],
         [('lock', True), ('redeem', False)], 'true P2PKH and consumed P2SH false')
    p2sh, = by['legacy-p2sh']
    verify, = events(p2sh, 'verify')
    same([p2sh['outcome'], verify['phase'], verify['digest'], verify['result']],
         ['ok', 'redeem', p2sh['message'], True], 'P2SH true uses the source message from the outer spent coin')
    need(verify['program'] != p2sh['lock'], 'P2SH distinguishable inner and outer scripts')
    need(first['message'] != second['message'], 'distinguishable V7 messages')
    multi, = by['legacy-multisig-later-key']
    same([(e['keyIndex'], e['result']) for e in events(multi, 'verify')], [(0, False), (1, True)], 'later-key search')
    bad, = by['legacy-untried-operand']
    good, = by['local-untried-restored-suffix']
    same([bad['outcome'], bad['events'], good['outcome'], [(e['signatureIndex'], e['result']) for e in events(good, 'verify')]],
         ['hashType', [], 'ok', [(0, False)]], 'forbidden suffix in untried operand')
    skipped, = by['legacy-skipped-data']
    empty, = by['legacy-empty-signature']
    same([skipped['outcome'], skipped['events'], empty['outcome'], [(e['kind'], e['operand']) for e in empty['events']]],
         ['ok', [], 'ok', [('attempt', '')]], 'skipped and empty do not verify')
    der, = by['legacy-bad-der']
    same([der['outcome'], [e['kind'] for e in der['events']]], ['der', ['attempt']], 'invalid DER does not verify')
    hashes, = by['local-reached-hash-boundaries']
    hs = events(hashes, 'hash')
    same([hashes['outcome'], {e['algorithm'] for e in hs}, {len(bytes.fromhex(e['input'])) for e in hs}],
         ['ok', set(ALGORITHMS), set(BOUNDARIES)], 'exact reached hash inventory')
    high, = by['legacy-high-s']
    hybrid, = by['legacy-hybrid-key']
    inverse, = by['local-hybrid-opposite-parity']
    same([[e['result'] for e in events(r, 'verify')] for r in (high, hybrid, inverse)],
         [[True], [True], [False]], 'encoding controls reach genuine trials')
    return {'reachedHashes': len(hs), 'lengths': list(BOUNDARIES)}


def residual(dataset, expected, mode):
    calls = qualified.primitive_records(dataset, expected)
    if mode == 'native':
        return calls
    left = {'hashes': {'verify'}, 'ecdsa': {'hash'}}.get(mode, set())
    return [(req, rep) for req, rep in calls if req[0]['event']['kind'] in left]


def compare(dataset, expected, actual):
    result = qualified.compare(dataset, expected, actual)
    return {'cases': len(result), **reached(actual)}


def challenges(dataset, expected, actual):
    names = {r['id']: i for i, r in enumerate(actual)}
    boundaries = names['local-reached-hash-boundaries']
    pair = names['legacy-two-distinct-signed']
    p2sh = names['local-p2pkh-and-p2sh-negative-consumed']
    controls = []

    def reject(label, i, update):
        altered = deepcopy(actual)
        update(altered[i])
        try:
            qualified.compare(dataset, expected, altered)
        except ValueError as exc:
            same(str(exc), dataset[i][0] + ': different legacy execution response', label + ' discriminator')
        else:
            raise ValueError('control survived: ' + label)
        controls.append(label)

    def hash160(r):
        return next(e for e in records(r)[0]['events'] if e.get('algorithm') == 'hash160')

    def wrong_leg(r):
        e = hash160(r)
        e['output'] = reference.digest('ripemd160', bytes.fromhex(e['input'])).hex()

    def sha_text_leg(r):
        e = hash160(r)
        e['output'] = reference.digest('ripemd160', sha256(bytes.fromhex(e['input'])).hexdigest().encode()).hex()

    def one_sha(r):
        e = next(e for e in records(r)[0]['events'] if e.get('algorithm') == 'hash256')
        e['output'] = sha256(bytes.fromhex(e['input'])).hexdigest()

    def reverse(r):
        e = hash160(r)
        e['output'] = bytes.fromhex(e['output'])[::-1].hex()

    reject('wrong-sha-leg', boundaries, wrong_leg)
    reject('hex-text-sha-leg', boundaries, sha_text_leg)
    reject('single-hash256-leg', boundaries, one_sha)
    reject('display-order-hash', boundaries, reverse)
    for label, name, result in [('ban-high-s', 'legacy-high-s', False),
                                 ('omit-hybrid-parity', 'local-hybrid-opposite-parity', True)]:
        reject(label, names[name], lambda r, b=result: events(records(r)[0], 'verify')[0].update(result=b))
    reject('true-for-redeem-false', p2sh, lambda r: events(records(r)[1], 'verify')[0].update(result=True))

    def swap(r, field):
        first, second = records(r)
        v1, = events(first, 'verify')
        v2, = events(second, 'verify')
        need(v1[field] != v2[field], 'nondistinguishing source control: ' + field)
        v2[field] = v1[field]

    for field in ('digest', 'key', 'program'):
        reject('foreign-' + field + '-repaired-coordinate', pair, lambda r, f=field: swap(r, f))
    def foreign_event(r):
        v1, v2 = (events(row, 'verify')[0] for row in records(r))
        coordinates = {f: v2[f] for f in ('phase', 'program', 'pc', 'opcode', 'ordinal', 'signatureIndex', 'keyIndex')}
        v2.update(v1 | coordinates)
    reject('foreign-complete-event-repaired-coordinate', pair, foreign_event)
    removed = names['legacy-untried-operand']
    reject('omitted-executed-operand-guard', removed,
           lambda r: r['attempts'][0].update(outcome='ok', events=records(actual[names['local-untried-restored-suffix']])[0]['events']))
    return controls
