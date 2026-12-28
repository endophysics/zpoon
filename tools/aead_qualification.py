#!/usr/bin/env python3
"""AEAD component qualification. `read` uses only Python and bundle-local data."""
import argparse
from copy import deepcopy
from hashlib import blake2b, sha256
import json
from pathlib import Path
import random
import re

from ironwood_recovery_reference import ROLES, _block
from sapling_recovery_reference import source_outputs

LIMIT = ((1 << 32) - 1) * 64
TAG = 16
ZERO = bytes(12)
RFC = bytes.fromhex(
    'd31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6'
    '3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36'
    '92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc'
    '3ff4def08e4b7a9de576d26586cec64b61161ae10b594f09e26a7e902ecbd0600691')
MSG = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."


def require(ok, label):
    if not ok:
        raise ValueError(label)


def fingerprint_bytes(data):
    return {'size': len(data), 'sha256': sha256(data).hexdigest()}


def fingerprint(path):
    return fingerprint_bytes(path.read_bytes())


def decode(text):
    def unique(pairs):
        obj = {}
        for key, value in pairs:
            require(key not in obj, 'duplicate JSON key: ' + key)
            obj[key] = value
        return obj

    def invalid(value):
        raise ValueError('invalid JSON constant: ' + value)

    return json.loads(text, object_pairs_hook=unique, parse_constant=invalid)


def equal(actual, expected):
    """JSON structural equality without Python's bool/int/float coercion."""
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return actual.keys() == expected.keys() and all(equal(actual[k], v) for k, v in expected.items())
    if isinstance(expected, list):
        return len(actual) == len(expected) and all(equal(a, b) for a, b in zip(actual, expected))
    return actual == expected


def records(path):
    return [decode(row) for row in path.read_text().splitlines()]


def dump(path, values):
    path.write_text(''.join(json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n' for value in values))


def flip(data, i):
    return data[:i] + bytes([data[i] ^ 1]) + data[i+1:]


def stream(key, nonce, text):
    blocks = b''.join(_block(key, i + 1, nonce) for i in range((len(text) + 63) // 64))
    return bytes(x ^ y for x, y in zip(text, blocks))


def tag(key, nonce, aad, body):
    otk = _block(key, 0, nonce)
    r = int.from_bytes(otk[:16], 'little') & 0x0ffffffc0ffffffc0ffffffc0fffffff
    s = int.from_bytes(otk[16:32], 'little')
    framed = aad + bytes((-len(aad)) % 16) + body + bytes((-len(body)) % 16)
    framed += len(aad).to_bytes(8, 'little') + len(body).to_bytes(8, 'little')
    acc = 0
    for i in range(0, len(framed), 16):
        acc = ((acc + int.from_bytes(framed[i:i+16] + b'\x01', 'little')) * r) % ((1 << 130) - 5)
    return ((acc + s) % (1 << 128)).to_bytes(16, 'little')


def seal(key, nonce, aad, msg):
    body = stream(key, nonce, msg)
    return body + tag(key, nonce, aad, body)


def opened(key, nonce, aad, wire):
    body, supplied = wire[:-TAG], wire[-TAG:]
    return stream(key, nonce, body) if tag(key, nonce, aad, body) == supplied else None


def answer(status, plaintext=None):
    return {'status': status} if plaintext is None else {'status': status, 'bytes': plaintext.hex()}


def limit(ad, txt):
    if ad >= 1 << 64:
        return answer('aad-length')
    if txt > LIMIT:
        return answer('counter')
    return answer('ok', b'')


def primitive(row, seal_impl=seal, open_impl=opened):
    op = row['op']
    if op == 'limits':
        return limit(row['aadLength'], row['textLength'])
    key, nonce, aad, data = (bytes.fromhex(row[k]) for k in ('key', 'nonce', 'aad', 'input'))
    if len(key) != 32:
        return answer('key-width')
    if len(nonce) != 12:
        return answer('nonce-width')
    if op == 'seal':
        return answer('ok', seal_impl(key, nonce, aad, data))
    if op == 'open-detached':
        mac = bytes.fromhex(row['tag'])
        if len(mac) != TAG:
            return answer('tag-width')
        data += mac
    elif len(data) < TAG:
        return answer('truncated')
    out = open_impl(key, nonce, aad, data)
    return answer('authentication') if out is None else answer('ok', out)


def appendix_vector(bundle):
    text = (bundle / 'upstream/rfc8439.txt').read_text().split('\nA.5.  ChaCha20-Poly1305 AEAD Decryption\n')[1]

    def read_hex(title, width):
        section = text.split(f'\n  {title}\n')[1].split('\n\n')[0]
        rows = [re.match(r'  \d{3}  ((?:[0-9a-f]{2} )*[0-9a-f]{2})', line) for line in section.splitlines()]
        require(all(rows), 'invalid RFC hex text: ' + title)
        raw = bytes.fromhex(' '.join(row.group(1) for row in rows))
        require(len(raw) == width, 'RFC hex width: ' + title)
        return raw

    return (read_hex('The ChaCha20 Key', 32), read_hex('The nonce:', 12), read_hex('The AAD:', 12),
            read_hex('Ciphertext:', 265) + read_hex('Received Tag:', 16), read_hex('Plaintext::', 265))


def vectors(bundle):
    rows = []

    def case(name, op, key, nonce, aad, data, **extra):
        rows.append(dict(id=name, op=op, key=key.hex(), nonce=nonce.hex(), aad=aad.hex(), input=data.hex(), **extra))

    key, nonce, aad = bytes(range(128, 160)), bytes.fromhex('070000004041424344454647'), bytes.fromhex('50515253c0c1c2c3c4c5c6c7')
    require(seal(key, nonce, aad, MSG) == RFC, 'RFC 8439 §2.8.2 known answer')
    case('rfc-8439-seal', 'seal', key, nonce, aad, MSG)
    case('rfc-8439-open', 'open', key, nonce, aad, RFC)
    case('rfc-detached', 'open-detached', key, nonce, aad, RFC[:-TAG], tag=RFC[-TAG:].hex())
    appendix_key, appendix_nonce, appendix_aad, appendix_wire, appendix_plain = appendix_vector(bundle)
    require(opened(appendix_key, appendix_nonce, appendix_aad, appendix_wire) == appendix_plain,
            'RFC 8439 Appendix A.5 known answer')
    case('rfc-8439-appendix-A5', 'open', appendix_key, appendix_nonce, appendix_aad, appendix_wire)
    for i in (0, 7, 15):
        case(f'wrong-tag-byte-{i}', 'open', key, nonce, aad, flip(RFC, len(RFC) - TAG + i))
    case('wrong-key', 'open', flip(key, 0), nonce, aad, RFC)
    case('wrong-nonce', 'open', key, flip(nonce, 11), aad, RFC)
    case('wrong-aad', 'open', key, nonce, flip(aad, 0), RFC)
    case('wrong-ciphertext-tail', 'open', key, nonce, aad, flip(RFC, len(RFC) - 17))
    for width in (0, 11, 13):
        case(f'nonce-width-{width}', 'open', key, bytes(width), aad, RFC)
    for width in (0, 31, 33):
        case(f'key-width-{width}', 'open', bytes(width), nonce, aad, RFC)
    for width in (0, 15, 17):
        case(f'tag-width-{width}', 'open-detached', key, nonce, aad, RFC[:-TAG], tag=bytes(width).hex())
    for width in (0, 1, 15):
        case(f'truncated-{width}', 'open', key, nonce, aad, RFC[:width])
    case('missing-tag-on-nonempty-body', 'open', key, nonce, aad, RFC[:-TAG])
    rng = random.Random(8439)
    for i, (n, a) in enumerate([(0, 0), (0, 15), (15, 0), (16, 16), (17, 17), (63, 64), (64, 63),
                                 (65, 65), (129, 31), (564, 0), (64, 0)] +
                                [(rng.randrange(257), rng.randrange(129)) for _ in range(12)]):
        k, public_nonce = rng.randbytes(32), ZERO if i in (9, 10) else rng.randbytes(12)
        ad, text = rng.randbytes(a), rng.randbytes(n)
        wire = seal(k, public_nonce, ad, text)
        case(f'case-{i}-seal', 'seal', k, public_nonce, ad, text)
        case(f'case-{i}-open', 'open', k, public_nonce, ad, wire)
    for i, (ad, n) in enumerate([(0, 0), (0, 1), (0, LIMIT - 1), (0, LIMIT), (0, LIMIT + 1),
                                  ((1 << 64) - 1, LIMIT), (1 << 64, 0)]):
        rows.append(dict(id=f'limit-{i}', op='limits', aadLength=ad, textLength=n))
    return rows


def sapling_original(bundle):
    folder = bundle / 'original/sapling'
    request, response = (records(folder / f'comparison.{direction}.raw') for direction in ('stdin', 'stdout'))
    require(len(request) == len(response) == 12, 'preserved comparison framing')
    require(request[9]['command'] == 'project' and request[10]['command'] == 'execute', 'original h425 request')
    raw = bytes.fromhex(request[9]['rawBlock'])
    digest = sha256(raw).hexdigest()
    rows = source_outputs(raw)
    require(len(rows) == 3, 'independent Sapling source output count')
    [r] = [r for r in response[10]['receipts'] if r['job']['kind'] == 10]
    require(r['ok'] is True and equal(r['job']['height'], 425) and equal(r['job']['txIndex'], 0) and
            r['job']['rawSha256'] == digest and any(equal(r['job'], j) for j in request[10]['jobs']),
            'original recovery receipt')
    traces = r['saplingRecovery']
    require(len(traces) == len(rows) == len(r['recoveredOutputs']), 'native Sapling row cardinality')
    for row, trace, projection in zip(rows, traces, r['recoveredOutputs']):
        require(all(equal(trace[k], v) for k, v in row.items()) and
                type(trace['format']) is int and trace['format'] in (5, 6), 'original Sapling interval')
        plaintext = bytes.fromhex(trace['sdkPlaintext'])
        pkd = bytes.fromhex(trace['calls'][1]['output'])[:32]
        require(equal(projection, dict(outputIndex=trace['outputIndex'], recipient=(plaintext[1:12] + pkd).hex(),
                                       value=int.from_bytes(plaintext[12:20], 'little'), plaintextVersion=2)),
                'original Sapling full projection')
    require(len({t['sdkPlaintext'] for t in traces}) == 3, 'three distinguishable SDK notes')
    return raw, traces


def ironwood_stage(action, calls, status):
    """Check the keyed operations and the first comparison reached after authentication."""
    require(len(action) == 820 and tuple(c['role'] for c in calls) == ROLES, 'Ironwood operation order')
    cmx, epk = action[96:128], action[128:160]
    for i, person, payload in (
        (0, b'Zcash_Orchardock', bytes(32) + action[:32] + cmx + epk),
        (4, b'Zcash_OrchardKDF', bytes.fromhex(calls[3]['output']) + epk),
    ):
        key = blake2b(payload, digest_size=32, person=person).hexdigest()
        require(calls[i]['input'] == (person + payload).hex() and calls[i]['output'] == key and
                calls[i+1]['input'][:64] == key, 'Ironwood decryption key binding')
    require(calls[5]['output'].startswith('03'), 'Ironwood V3 note')
    commit, public = (bytes.fromhex(calls[i]['output']) for i in (10, 11))
    require(len(commit) == len(public) == 32, 'Ironwood comparison widths')
    actual = ('commitmentMismatch' if commit != cmx else
              'ephemeralKeyMismatch' if public != epk else 'ok')
    require(status == actual, 'Ironwood first failed comparison')


def recovery(bundle):
    cases = []

    def put(id, pool, raw, start, calls, status='ok', direct=None, control=None):
        opened_note = next((c for c in calls if c['role'] == 'note'), None)
        out = calls[1]
        reached = []
        owned = {'out', 'pkd', 'shared', 'note', 'epk'} | ({'gd', 'commit'} if pool == 'sapling' else set())
        for c in calls:
            role = c['role']
            if role not in owned:
                continue
            observed = c['output']
            if role in ('out', 'note'):
                data = bytes.fromhex(c['input'])
                off, n = ((676, 80) if role == 'out' else (96, 580)) if pool == 'sapling' else (
                    (740, 80) if role == 'out' else (160, 580))
                require(data[32:44] == ZERO and data[44:] == raw[start+off:start+off+n], 'wire and nonce binding: ' + id)
                candidate = opened(data[:32], ZERO, b'', data[44:])
                observed = None if candidate is None else candidate.hex()
                if control == 'skip-owned-answer' or control == 'allow-owner-failure-fallback' and observed is None:
                    continue
            reached.append(dict(role=role, input=c['input'], supplied=c['output'], local=observed))
            if observed is None or observed != c['output']:
                require(status == 'transcript', 'owned disagreement before claimed stage: ' + id)
                break
            if role == 'note' and status == 'plaintextVersion':
                break
        result = dict(status=status)
        if status == 'ok':
            require(opened_note is not None, 'complete note missing')
            result.update(plaintext=opened_note['output'], pkd=out['output'][:64])
        want = dict(replay=result, reached=reached)
        if pool == 'sapling':
            want['direct'] = result if direct is None else direct
        request = dict(id=id, op=pool, raw=raw.hex(), start=start, calls=calls)
        if control is not None:
            request['control'] = control
        cases.append((request, want))

    raw, traces = sapling_original(bundle)
    for t in traces:
        require(t['calls'][5]['output'] == t['sdkPlaintext'], 'complete Sapling SDK bytes')
        put(f'sapling-native-output-{t["outputIndex"]}', 'sapling', raw, t['start'], t['calls'])
    a, b = traces[1:]
    start = a['start']
    note = a['calls'][5]
    real = dict(status='ok', plaintext=a['sdkPlaintext'], pkd=a['calls'][1]['output'][:64])
    require(note['role'] == 'note' and b['calls'][5]['output'] != note['output'], 'separating equal-width sites')
    bad = deepcopy(a['calls'])
    bad[5]['output'] = b['calls'][5]['output']
    put('sapling-supplied-note-swap', 'sapling', raw, start, bad, 'transcript', real)
    put('sapling-missing-note-call', 'sapling', raw, start, a['calls'][:5], 'transcript', real)
    key = bytes.fromhex(note['input'][:64])
    original = raw[start+96:start+676]
    later = b'\x01' + bytes.fromhex(note['output'])[1:]
    for name, wire, expected, local in [
        ('bad-authenticator', flip(original, 579), 'transcript', 'authenticationFailure'),
        ('ciphertext-swap', raw[b['start']+96:b['start']+676], 'transcript', 'authenticationFailure'),
        ('authenticated-late-version', seal(key, ZERO, b'', later), 'plaintextVersion', 'plaintextVersion'),
    ]:
        calls = deepcopy(a['calls'][:6])
        calls[5]['input'] = note['input'][:88] + wire.hex()
        if expected == 'plaintextVersion':
            calls[5]['output'] = later.hex()
        put('sapling-' + name, 'sapling', raw[:start+96] + wire + raw[start+676:], start, calls,
            expected, dict(status=local))
    bit_flipped = raw[:start+96] + flip(original, 579) + raw[start+676:]
    bad = deepcopy(a['calls'])
    bad[5]['input'] = note['input'][:88] + flip(original, 579).hex()
    invalid = dict(status='authenticationFailure')
    put('sapling-owner-failure', 'sapling', bit_flipped, start, bad, 'transcript', invalid)
    put('control-fallback-on-owner-failure', 'sapling', bit_flipped, start, bad, 'ok', invalid,
        'allow-owner-failure-fallback')
    bad = deepcopy(a['calls'])
    bad[5]['output'] = flip(bytes.fromhex(note['output']), 563).hex()
    put('sapling-supplied-memo-mismatch', 'sapling', raw, start, bad, 'transcript', real)
    put('control-skip-check-before-use', 'sapling', raw, start, bad, 'ok', real, 'skip-owned-answer')
    put('sapling-unmodified-after-controls', 'sapling', raw, start, a['calls'])

    iron = decode((bundle / 'original/ironwood/sdk.json').read_text())
    raw = bytes.fromhex(iron['fixtureRaw'])
    require(sha256(raw).hexdigest() == iron['fixtureSha256'] and len(raw) == 2 * 820 and
            [case['id'] for case in iron['positives']] == ['sdk-0', 'sdk-1'], 'original multi-Action input')
    for i, case in enumerate(iron['positives']):
        start, stop = i * 820, (i + 1) * 820
        trace = case['trace']
        require(equal(case['span'], [start, stop]) and equal(trace['actionIndex'], i) and
                equal(trace['branchId'], 0x37A5165B), 'original Ironwood occurrence')
        require(raw[start:stop].hex() == trace['action'] and trace['rawSha256'] == iron['fixtureSha256'] and
                trace['calls'][5]['output'] == trace['sdkPlaintext'] == case['sdk']['plaintext'],
                'original Ironwood source and plaintext')
        put(f'ironwood-native-action-{i}', 'ironwood', raw, start, trace['calls'])
        ironwood_stage(raw[start:stop], trace['calls'], 'ok')
    # Only the two authenticated late failures are run by this component.
    later = [c for c in iron['negatives'] if c['id'] in ('late-commit', 'late-epk')]
    require([c['id'] for c in later] == ['late-commit', 'late-epk'], 'original Ironwood late failure roster')
    first = iron['positives'][0]['trace']['calls']
    alternate = iron['alternate']['trace']
    for case in later:
        require(case['sdk'] is None, 'original SDK later negative')
        late_commit = case['id'] == 'late-commit'
        status = 'commitmentMismatch' if late_commit else 'ephemeralKeyMismatch'
        action, calls = bytes.fromhex(case['action']), case['calls']
        put('ironwood-' + case['id'], 'ironwood', action, 0, calls[:11] if late_commit else calls, status)
        ironwood_stage(action, calls, status)
        # Bind the mismatch to the SDK donors. The first case changes only the
        # encrypted note; the second rekeys both ciphertexts for Action 1's epk.
        if late_commit:
            alt = bytes.fromhex(alternate['action'])
            require(action == raw[:160] + alt[160:740] + raw[740:820] and
                    equal(calls, first[:5] + alternate['calls'][5:]), 'Ironwood alternate note source')
        else:
            require(action[:160] == raw[:128] + raw[948:980] and equal(calls[2:4], first[2:4]) and
                    equal(calls[6:], first[6:]) and all(calls[i]['output'] == first[i]['output'] for i in (1, 5)),
                    'Ironwood alternate ephemeral key source')
    return cases


def expected(bundle):
    primitive_rows = vectors(bundle)
    return [(v, primitive(v)) for v in primitive_rows] + recovery(bundle)


def native(bundle):
    from cryptography import __version__ as frontend
    from cryptography.exceptions import InvalidTag
    from cryptography.hazmat.bindings import _rust
    from cryptography.hazmat.bindings.openssl.binding import Binding
    from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305
    binding = Binding()
    backend = binding.ffi.string(binding.lib.OpenSSL_version(0)).decode()

    def encrypt(k, n, a, p):
        return ChaCha20Poly1305(k).encrypt(n, p, a)

    def decrypt(k, n, a, w):
        try:
            return ChaCha20Poly1305(k).decrypt(n, w, a)
        except InvalidTag:
            return None

    dump(bundle / 'openssl.jsonl', (dict(id=row['id'], result=primitive(row, encrypt, decrypt))
         for row in vectors(bundle) if row['op'] != 'limits'))
    dump(bundle / 'openssl.identity.json', [dict(frontend=frontend, backend=backend,
         extension=Path(_rust.__file__).name, artifact=fingerprint(Path(_rust.__file__)))])


def read(bundle):
    suite = expected(bundle)
    require(equal(records(bundle / 'lean.stdin.jsonl'), [row for row, _ in suite]), 'original Lean requests')
    require(equal(records(bundle / 'lean.stdout.jsonl'), [dict(id=row['id'], result=want) for row, want in suite]),
            'Lean values, reached operations or statuses')
    comparable = [dict(id=row['id'], result=want) for row, want in suite if row['op'] in ('open', 'seal', 'open-detached')]
    require(equal(records(bundle / 'openssl.jsonl'), comparable), 'OpenSSL byte comparison')
    refused = sum(item['result']['status'] in {'key-width', 'nonce-width', 'tag-width', 'truncated'}
                  for item in comparable)
    print(f'{len(suite)} Lean observations; {len(comparable) - refused} OpenSSL calls; '
          f'{refused} Python width/truncation refusals; exact original source, plaintext, and reached stages')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['prepare', 'native', 'read'])
    parser.add_argument('bundle', type=Path)
    a = parser.parse_args()
    if a.mode == 'prepare':
        dump(a.bundle / 'lean.stdin.jsonl', (row for row, _ in expected(a.bundle)))
    elif a.mode == 'native':
        native(a.bundle)
    else:
        read(a.bundle)


if __name__ == '__main__':
    main()
