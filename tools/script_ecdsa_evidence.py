#!/usr/bin/env python3
"""Produce and independently read the historical raw ECDSA / specialized VM role."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib
import time

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
UPSTREAM = 'f021f6b15d5730de7215e78652f6000f2efa8d66'
BASE = '356ee8c13eb1d979b0001f9af287b6edb4e78ae1'
RUNTIME = 'e1b43f1f991469287811a87a0987003714cffe6f'
LEAN = '6be762c4573d467cf3159beda61a8e74cc269a36'
MATHLIB = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
PREFIX = 'Zcash.Validation.Historical.ScriptEcdsa'
AUDIT_ROOTS = ['--check-closure', '--module', PREFIX+'Proofs', '--owned-prefix', PREFIX,
               '--owned-prefix', PREFIX+'Proofs', '--owned-prefix', 'Zcash.Primitives.EthLib']
LAW_NAMES = ('be_eq_unsigned', 'unsigned_lt', 'prior_byte_order', 'prior_byte_access', 'strictDER_push_iff',
             'decodeDer_iff', 'canonicalKey_iff', 'decodeKey_iff', 'decodeKey_group', 'fieldOfBytes_iff',
             'decompress_iff', 'verify_iff', 'verify_false_iff', 'verifyChecked_iff', 'verifyChecked_width',
             'normalizeS_eq', 'checked_trial', 'localAnswer_verify', 'localAnswer_meaning',
             'runs_verify_local', 'replay_verify_local')
PRODUCTS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
RETAINED = {'v5-tag-01', 'v6-high-s', 'v5-p2sh-multisig-followup', 'v6-p2sh-multisig-followup'}
LOCKED = {'secp256k1-0.33.1.crate': 'd7f404a8dab7a7a5a631e741d8699aa9c8e1d689fc26ccf897c7187565490b69',
          'secp256k1-sys-0.14.1.crate': 'f6b2992d4a3cd244539a7d5d0966aadbe5ca7fb868a5d7e38c29499b9e709bbd'}
CONTROLS = dict(postHoc='foreign', width='width', foreign='foreign', skipFalse='foreign',
                finalFalse='falseTop', missing='missing', surplus='surplus')
MUTANTS = {'low-s-only': 'native-high-s', 'ignore-parity': 'hybrid-parity-opposite-even',
           'reduce-coordinate': 'coordinate-reduction-x', 'reduce-scalar': 'reduce-s',
           'x-not-mod-n': 'rebuilt-x-r-plus-n', 'rehash': 'native-compressed-even',
           'reverse-digest': 'native-compressed-even', 'forced-true': 'wrong-message',
           'forced-false': 'native-compressed-even'}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def object_pairs(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, 'duplicate JSON key')
        out[key] = value
    return out


def loads(text):
    return json.loads(text, object_pairs_hook=object_pairs)


def dump(value):
    return json.dumps(value, separators=(',', ':'), sort_keys=True, allow_nan=False)


def same(got, expected, label):
    require(dump(got) == dump(expected), label)


def lines(path):
    return [loads(s) for s in path.read_text().splitlines()]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def unsigned(data):
    return int.from_bytes(data, 'big')


def coord(x):
    return x.to_bytes(32, 'big')


def encode_der(r, s):
    def integer(x):
        b = x.to_bytes(max(1, (x.bit_length() + 7) // 8), 'big')
        if b[0] & 128:
            b = b'\0' + b
        return bytes([2, len(b)]) + b
    parts = integer(r) + integer(s)
    return bytes([48, len(parts)]) + parts


def parse_der(der):
    if not (8 <= len(der) <= 72 and der[0] == 48 and der[1] == len(der) - 2):
        return None
    cur, ints = 2, []
    for _ in range(2):
        tag_len = der[cur:cur+2]
        if len(tag_len) != 2 or tag_len[0] != 2:
            return None
        cur += 2
        integer = der[cur:cur+tag_len[1]]
        if len(integer) != tag_len[1] or not integer or integer[0] >= 128:
            return None
        if len(integer) > 1 and integer[0] == 0 and integer[1] < 128:
            return None
        ints.append(unsigned(integer))
        cur += tag_len[1]
    return ints if cur == len(der) else None


def root_at(x, is_odd):
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    if y*y % P != rhs:
        return None
    y = y if y % 2 == is_odd else (-y) % P
    return y if y % 2 == is_odd else None


def parse_key(key, mutation=None):
    tag = key[0] if key else -1
    x = unsigned(key[1:33])
    if mutation == 'reduce-coordinate':
        x %= P
    if x >= P:
        return None
    if len(key) == 33 and tag in (2, 3):
        y = root_at(x, tag % 2)
        return None if y is None else [x, y]
    if len(key) != 65 or tag not in (4, 6, 7):
        return None
    y = unsigned(key[33:])
    if mutation == 'reduce-coordinate':
        y %= P
    if y >= P or (y*y - x**3 - 7) % P:
        return None
    if tag != 4 and tag % 2 != y % 2 and mutation != 'ignore-parity':
        return None
    return [x, y]


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = (3*x*x) * pow(2*y, -1, P) % P
    else:
        slope = ((v - y) * pow((u - x) % P, -1, P)) % P
    z = (slope*slope - x - u) % P
    return z, (slope*(x - z) - y) % P


def mul(k, q):
    value = None
    for bit in bin(k)[2:]:
        value = add(value, value)
        if bit == '1':
            value = add(value, q)
    return value


def reference(row, mutation=None):
    key, der, msg = (bytes.fromhex(row[k]) for k in ('key', 'der', 'digest'))
    point, scalars = parse_key(key, mutation), parse_der(der)
    raw, x, rebuilt = False, None, False
    if len(msg) == 32:
        if point is not None and scalars is not None:
            r, s = scalars
            if mutation == 'reduce-scalar':
                r, s = r % N, s % N
            if 0 < r < N and 0 < s < N and not (mutation == 'low-s-only' and s > N // 2):
                z = unsigned(hashlib.sha256(msg).digest() if mutation == 'rehash' else
                             msg[::-1] if mutation == 'reverse-digest' else msg)
                w = pow(s, -1, N)
                result = add(mul(z*w % N, G), mul(r*w % N, tuple(point)))
                rebuilt = True
                if result is not None:
                    x = result[0]
                    raw = (x if mutation == 'x-not-mod-n' else x % N) == r
        if mutation == 'forced-true':
            raw = True
        if mutation == 'forced-false':
            raw = False
    return dict(id=row['id'], checked=raw if len(msg) == 32 else {'digestWidth': len(msg)},
                point=point, scalars=scalars, raw=raw), dict(rebuilt=rebuilt, x=x)


def native_request(row):
    return {'kind': 'event', 'context': {'id': row['id']}, 'event': dict(
        kind='verify', phase='lock', program='ac', pc=0, opcode=172, ordinal=0,
        signatureIndex=0, keyIndex=0, key=row['key'], der=row['der'], operand=row['der']+'01',
        digest=row['digest'], tag=1, result=False)}


def signed_material(path):
    out = {}
    for line in path.read_text().splitlines():
        label, key, full, der, msg = line.split()
        require(label not in out, 'duplicate signature material')
        k, f, d, m = map(bytes.fromhex, (key, full, der, msg))
        require(parse_key(k) == parse_key(f) and parse_der(d) and len(m) == 32,
                'locked signed fixture malformed')
        out[label] = k, f, d, m
    require(set(out) == {'even', 'odd', 'zero', 'max'}, 'locked signature inventory')
    even, odd = out['even'], out['odd']
    require((even[0][0], odd[0][0]) == (2, 3) and out['zero'][3] == bytes(32) and
            out['max'][3] == bytes([255])*32, 'locked signature fixture distinctions')
    return out


def schedule_primitive(material):
    key, full, der, msg = material['even']
    odd, odd_full, odd_der, odd_msg = material['odd']
    r, s = parse_der(der)
    fixtures = []

    def case(name, k=key, d=der, m=msg):
        fixtures.append(dict(kind='primitive', id=name, key=k.hex(), der=d.hex(), digest=m.hex()))

    case('native-compressed-even')
    case('native-uncompressed-even', full)
    case('native-hybrid-even', b'\x06'+full[1:])
    case('native-compressed-odd', odd, odd_der, odd_msg)
    case('native-uncompressed-odd', odd_full, odd_der, odd_msg)
    case('native-hybrid-odd', b'\x07'+odd_full[1:], odd_der, odd_msg)
    case('hybrid-parity-opposite-even', b'\x07'+full[1:])
    case('hybrid-parity-opposite-odd', b'\x06'+odd_full[1:], odd_der, odd_msg)
    case('wrong-key', odd)
    case('wrong-message', m=msg[:-1]+bytes([msg[-1] ^ 1]))
    case('width-short', m=msg[:-1])
    case('width-long', m=msg+b'\0')
    case('width-empty', m=b'')
    case('native-high-s', d=encode_der(r, N-s))
    for name in ('zero', 'max'):
        k, _, d, m = material[name]
        case('native-'+name+'-message', k, d, m)

    # Use small public coordinate fixtures for boundary tests; no key generation
    # or secret is required for these group identities.
    bx = next(x for x in range(1, 16) if root_at(x, 0) is not None)
    case('coordinate-reduction-x', b'\x02'+coord(P+bx), encode_der(bx, bx), bytes(32))
    case('small-coordinate-positive', b'\x02'+coord(bx), encode_der(bx, bx), bytes(32))
    case('noncanonical-y', full[:33]+coord(P))
    case('coordinate-is-p', b'\x02'+coord(P))
    non_square = next(x for x in range(16) if root_at(x, 0) is None)
    case('nonsquare-x', b'\x02'+coord(non_square))
    case('off-curve-y', full[:-1]+bytes([full[-1] ^ 2]))
    case('key-infinity', b'\x00')
    case('key-prefix', b'\x05'+full[1:])
    case('key-trailing', key+b'\0')
    case('rebuilt-infinity', key, encode_der(1, 1), coord(N-1))
    bx = next(x for x in range(1, 16) if root_at(N+x, 0) is not None)
    xkey = b'\x02'+coord(N+bx)
    case('rebuilt-x-r-plus-n', xkey, encode_der(bx, bx), bytes(32))
    case('reduce-r', xkey, encode_der(N+bx, bx), bytes(32))
    case('reduce-s', xkey, encode_der(bx, N+bx), bytes(32))
    for mode, value in [('zero', 0), ('n-minus-one', N-1), ('n', N), ('overflow', 2**256)]:
        case('r-'+mode, d=encode_der(value, s))
        case('s-'+mode, d=encode_der(r, value))
    case('der-truncated', d=der[:-1])
    case('der-trailing-hash-type', d=der+b'\x01')
    case('der-wrong-sequence-tag', d=b'\x31'+der[1:])
    case('der-inconsistent-len', d=der[:1]+bytes([der[1]-1])+der[2:])
    case('der-inconsistent-integer-len', d=der[:3]+bytes([der[3]+1])+der[4:])
    case('der-negative-r', d=bytes.fromhex('3006020180020101'))
    case('der-negative-s', d=bytes.fromhex('3006020101020180'))
    case('der-overpadded', d=bytes.fromhex('300702020001020101'))
    case('der-empty-r', d=bytes.fromhex('30050200020101'))
    case('der-missing-sign-padding', d=bytes.fromhex('30060201ff020101'))
    case('der-nonminimal-long-len', d=b'\x30\x81'+der[1:])
    case('der-valid-long-overflow', d=b'\x30\x81\x86\x02\x81\x80\x01'+bytes(127)+b'\x02\x01\x01')
    return fixtures


def push(data):
    require(0 < len(data) <= 75, 'specialized fixture push domain')
    return bytes([len(data)]) + data


def hash160(data):
    return hashlib.new('ripemd160', hashlib.sha256(data).digest()).digest()


def site(kind, program, pc, ordinal, **extra):
    return dict(kind=kind, phase='lock', program=program.hex(), pc=pc, opcode=program[pc],
                ordinal=ordinal, **extra)


def attempt(program, pc, ordinal, key, operand):
    return site('attempt', program, pc, ordinal, key=key.hex(), operand=operand.hex(),
                signatureIndex=0, keyIndex=0)


def verified(event, msg, result):
    return dict(event, kind='verify', der=event['operand'][:-2], tag=int(event['operand'][-2:], 16),
                digest=msg.hex(), result=result)


def vm_request(label, unlock, lock, ctx, events, controls=False):
    return dict(kind='vm', id=label, unlock=unlock, lock=lock, controls=controls, **ctx,
                inputs=[{k: e[k]} for e in events if (k := {'verify': 'digest', 'hash': 'output'}.get(e['kind']))])


def schedule_vm(material, retained):
    rows = []
    key, _, der, msg = material['even']
    wrong_key = material['odd'][0]
    operand = der+b'\x01'
    lock_sig, lock_verify = push(key)+b'\xac', push(key)+b'\xad\x51'
    ctx = dict(inputIndex=0, outputCount=1, lockTime=0, sequence=0xfffffffe, policy='modern')

    def case(name, unlock, lock, events, status, **changes):
        row = vm_request(name, unlock.hex(), lock.hex(), ctx | changes, events)
        rows.append((row, dict(id=name, status=status, events=events, controls=None)))

    pk_hash = hash160(key)
    pk_lock = bytes.fromhex('76a914')+pk_hash+bytes.fromhex('88ac')
    pk_attempt = attempt(pk_lock, 24, 4, key, operand)
    pk_hash_event = site('hash', pk_lock, 1, 1, algorithm='hash160', input=key.hex(), output=pk_hash.hex())
    case('p2pkh-fixed-message', push(operand)+push(key), pk_lock,
         [pk_hash_event, pk_attempt, verified(pk_attempt, msg, True)], 'ok')
    wrong_lock = push(wrong_key)+b'\xac\x91'
    wrong_attempt = attempt(wrong_lock, 34, 1, wrong_key, operand)
    case('checksig-false-then-not', push(operand), wrong_lock,
         [wrong_attempt, verified(wrong_attempt, msg, False)], 'ok')
    alt_lock = push(wrong_key)+b'\xad\x51'
    alt_attempt = attempt(alt_lock, 34, 1, wrong_key, operand)
    case('checksigverify-false', push(operand), alt_lock,
         [alt_attempt, verified(alt_attempt, msg, False)], 'verify')
    good_attempt = attempt(lock_verify, 34, 1, key, operand)
    case('checksigverify-true', push(operand), lock_verify,
         [good_attempt, verified(good_attempt, msg, True)], 'ok')
    case('empty-signature', b'\0', lock_sig, [attempt(lock_sig, 34, 1, key, b'')], 'falseTop')
    bad = b'\x31'+operand[1:]
    case('malformed-der', push(bad), lock_sig, [attempt(lock_sig, 34, 1, key, bad)], 'der')
    case('skipped-branch-malformed', push(bad), b'\0\x63'+lock_sig+b'\x68\x51', [], 'ok')
    sint = b'\x05'+key[1:]
    sint_lock = push(sint)+b'\xac'
    case('bad-key-syntax', push(operand), sint_lock, [attempt(sint_lock, 34, 1, sint, operand)], 'falseTop')
    off = b'\x02'+coord(next(x for x in range(16) if root_at(x, 0) is None))
    off_lock = push(off)+b'\xac'
    bad_point = attempt(off_lock, 34, 1, off, operand)
    case('bad-key-point', push(operand), off_lock, [bad_point, verified(bad_point, msg, False)], 'falseTop')
    zero = encode_der(0, 0)+b'\x01'
    bad_scalar = attempt(lock_sig, 34, 1, key, zero)
    case('bad-scalar-valid-der', push(zero), lock_sig, [bad_scalar, verified(bad_scalar, msg, False)], 'falseTop')
    single = der+b'\x03'
    unsupported = der+b'\x04'
    case('sprout-missing-single', push(single), lock_sig,
         [attempt(lock_sig, 34, 1, key, single)], 'falseTop', policy='sprout', outputCount=0)
    case('modern-missing-single', push(single), lock_sig,
         [attempt(lock_sig, 34, 1, key, single)], 'single', outputCount=0)
    case('modern-prohibited-type', push(unsupported), lock_sig,
         [attempt(lock_sig, 34, 1, key, unsupported)], 'hashType')
    zip_trial = attempt(lock_sig, 34, 1, key, single)
    case('zip-missing-output-still-verifies', push(single), lock_sig,
         [zip_trial, verified(zip_trial, msg, True)], 'ok', policy='zip', outputCount=0)

    require({r['request']['id'] for r in retained} == RETAINED and len(retained) == len(RETAINED),
            'retained VM original inventory')
    for original in retained:
        req, out, events = (original[k] for k in ('request', 'response', 'events'))
        raw = bytes.fromhex(req['sourceHex'])
        same(out['source'], dict(start=req['start'], stop=req['limit'], occurrence=req['occurrence'],
                                 wireHex=raw[req['start']:req['limit']].hex()), 'retained source interval')
        same(out['id'], req['id'], 'retained response identity')
        require(out['valid'] is True and out['status'] == 'ok', 'retained positive source')
        same(out['previousOutputs'], req['previousOutputs'], 'retained previous outputs')
        same(out['lock'], req['previousOutputs'][req['inputIndex']]['scriptPubKey'], 'retained lock owner')
        selected = dict(inputIndex=out['inputIndex'], outputCount=out['outputCount'],
                        sequence=out['sequence'], lockTime=out['lockTime'], policy='modern')
        control = 'multisig' in req['id']
        row = vm_request(req['id'], out['unlock'], out['lock'], selected, events, control)
        rows.append((row, dict(id=req['id'], status='ok', events=events, controls=CONTROLS if control else None)))
    return rows


def validate_vm(row, expected):
    verify = [e for e in expected['events'] if e['kind'] == 'verify']
    for event in verify:
        e = dict(event, id=row['id'])
        require(event['operand'] == event['der']+f"{event['tag']:02x}", 'operand / DER / suffix binding')
        same(reference(e)[0]['raw'], event['result'], 'independent VM verification')
    for e in expected['events']:
        if e['kind'] == 'hash':
            same(hash160(bytes.fromhex(e['input'])).hex(), e['output'], 'independent VM hash')
    if row['controls']:
        a, b, c = verify
        require((a['result'], b['result'], c['result']) == (False, True, True) and
                (a['keyIndex'], b['keyIndex'], c['keyIndex']) == (0, 1, 0) and
                a['operand'] == b['operand'] == c['operand'] and a['key'] != b['key'] == c['key'] and
                a['pc'] == b['pc'] != c['pc'] and a['phase'] == b['phase'] == c['phase'] == 'redeem',
                'multisig occurrence and continuation distinctions')


def run(folder, role, command, input_rows, cwd=None):
    raw = ''.join(dump(row)+'\n' for row in input_rows)
    folder.joinpath(role+'.in.jsonl').write_text(raw)
    start = time.monotonic()
    result = subprocess.run(command, input=raw, text=True, capture_output=True, cwd=cwd,
                            timeout=45, check=False)
    folder.joinpath(role+'.out.jsonl').write_text(result.stdout)
    folder.joinpath(role+'.err.txt').write_text(result.stderr)
    folder.joinpath(role+'.run.json').write_text(dump(dict(command=command, label='original-producer',
        cwd=str(cwd) if cwd else None, seconds=time.monotonic()-start, code=result.returncode))+'\n')


def produce(folder, repo, native, retained):
    p = folder/'producer'
    previous = loads(retained.read_text())['transactions'][1]
    records = [r for r in previous['observations'] if r['request']['id'] in RETAINED]
    (p/'retained-vm.json').write_text(dump(dict(label='retained-producer-subset', original=str(retained),
        sha256=sha(retained), binary=previous['binary'], binarySha256=previous['binarySha256'],
        records=records))+'\n')
    m = signed_material(p/'locked-signed-fixtures.txt')
    primitive = schedule_primitive(m)
    vm = schedule_vm(m, records)
    (p/'native-actor.json').write_text(dump(dict(path=str(native), bytes=native.stat().st_size,
        sha256=sha(native), architecture=subprocess.check_output(['file', '-b', str(native)],text=True).strip()))+'\n')
    run(p, 'lean', ['lake','env','lean','--run','Tests/ScriptEcdsa.lean'],
        primitive+[row for row, _ in vm], repo/'lean')
    run(p, 'native', [str(native),'--script-primitive-lines'],
        [[native_request(r) for r in primitive if len(r['digest']) == 64]])
    for r in primitive:
        if len(r['digest']) != 64:
            run(p, 'native-'+r['id'], [str(native),'--script-primitive-lines'], [[native_request(r)]])


def mutation_inputs(primitives):
    by_id = {r['id']: r for r in primitives}
    return [dict(by_id[case], mutant=mutant) for mutant, case in MUTANTS.items()]


def mutate(folder, repo):
    p = folder/'producer'
    primitives = schedule_primitive(signed_material(p/'locked-signed-fixtures.txt'))
    run(p, 'mutants', ['lake','env','lean','--run','Tests/ScriptEcdsaMutants.lean'],
        mutation_inputs(primitives), repo/'lean')


def file_inventory(folder):
    files = {}
    for p in folder.rglob('*'):
        require(not p.is_symlink() and (p.is_dir() or p.is_file()), 'nonportable packet member')
        if p.is_file() and p != folder/'seal.json':
            with p.open('rb') as f:
                magic = f.read(4).hex()
            require(magic not in ('cffaedfe', 'feedfacf', 'cefaedfe', 'feedface', 'cafebabe',
                                  'bebafeca', 'cafebabf', 'bfbafeca', '7f454c46'), 'executable image in packet')
            files[p.relative_to(folder).as_posix()] = sha(p)
    return files


def object_id(kind, data):
    return hashlib.sha1(f'{kind} {len(data)}\0'.encode() + data, usedforsecurity=False).hexdigest()


def tree_entries(data):
    entries = {}
    while data:
        mode_name, _, rest = data.partition(b'\0')
        require(b' ' in mode_name and len(rest) >= 20, 'malformed Git tree')
        mode, name = mode_name.split(b' ', 1)
        name = name.decode()
        require(name not in entries and '/' not in name, 'invalid Git tree name')
        entries[name] = (mode, rest[:20].hex())
        data = rest[20:]
    return entries


def bound_sources(binding, revision, source, paths):
    commit = (binding/'commit').read_bytes()
    require(object_id('commit', commit) == revision and commit.startswith(b'tree '), 'source commit pin')
    root = commit.split(b'\n', 1)[0].split()[1].decode()
    cache = {}

    def tree(oid):
        if oid not in cache:
            raw = (binding/'trees'/oid).read_bytes()
            require(object_id('tree', raw) == oid, 'source tree pin')
            cache[oid] = tree_entries(raw)
        return cache[oid]

    for path in paths:
        current = root
        for parent in path.split('/')[:-1]:
            mode, current = tree(current)[parent]
            require(mode == b'40000', 'source path must descend through a tree')
        mode, expected = tree(current)[path.split('/')[-1]]
        require(mode in (b'100644', b'100755') and object_id('blob', (source/path).read_bytes()) == expected,
                'source blob binding: '+path)
    same(sorted(cache), sorted(p.name for p in (binding/'trees').iterdir()), 'minimal source tree closure')


def validate_audit(folder):
    p = folder/'producer'
    manifest = loads((folder/'component.json').read_text())
    same(manifest['baseline'], BASE, 'component baseline')
    same(manifest['runtimeCut'], RUNTIME, 'runtime cut')
    same(manifest['upstream'], UPSTREAM, 'upstream revision')
    same(manifest['toolchain']['commit'], LEAN, 'Lean compiler identity')
    same(manifest['mathlib'], MATHLIB, 'Mathlib identity')
    same(manifest['audit']['command'],
         ['lake','env','lean','--run','Zcash/Meta/IntegrityExport.lean']+AUDIT_ROOTS, 'private audit command')
    same(manifest['audit']['sha256'], sha(p/'kernel-audit.json'), 'private audit raw stream')
    same(manifest['audit']['code'], 0, 'private audit process succeeded')
    a = loads((p/'kernel-audit.json').read_text())
    same(a['requested_modules'], [PREFIX+'Proofs'], 'private audit roots')
    same(a['owned_prefixes'], [PREFIX, PREFIX+'Proofs','Zcash.Primitives.EthLib'], 'private audit ownership')
    same(a['integrity_violations'], [], 'selected runtime substitutions')
    same(a['axiom_modules'], {'Classical.choice':'Init.Prelude', 'Quot.sound':'Init.Prelude', 'propext':'Init.Core'},
         'kernel axiom inventory')
    selected = loads((folder/'upstream-selection.json').read_text())
    same(selected['revision'], UPSTREAM, 'selected upstream pin')
    same(selected['license'], 'CC0-1.0', 'upstream license')
    upstream_paths = {'lean-toolchain','lake-manifest.json','LICENSE'}
    for module, unit in selected['units'].items():
        same(unit['upstream_path'], module.replace('.', '/')+'.lean', 'upstream module route')
        upstream_paths.add(unit['upstream_path'])
        same(sha(folder/'upstream'/unit['upstream_path']), unit['upstream_sha256'], 'upstream unit digest')
        require(unit['port'] in ('import paths only', 'verification-only slice; signing and RFC 6979 removed',
                'verification-equation and high-S proof slice; no signing or uniqueness claim',
                'verification proof slice; no signing or security declarations'), 'upstream port decision')
        if unit['port'] == 'import paths only':
            raw = (folder/'upstream'/unit['upstream_path']).read_text().splitlines(keepends=True)
            normalized = ''.join(line.replace('EthLib.', 'Zcash.Primitives.EthLib.', 1)
                                 if line.startswith(('import ', 'public import ', 'meta import ')) else line
                                 for line in raw)
            local = folder/'source/lean/Zcash/Primitives'/unit['upstream_path']
            require(local.read_text() == normalized, 'exact import-only port: '+module)
    require(len(selected['units']) == 58, 'upstream source closure width')
    bound_sources(folder/'bindings/upstream', UPSTREAM, folder/'upstream', sorted(upstream_paths))
    project_modules = {m['module'] for m in a['modules'] if m['module'].startswith('Zcash.')}
    expected_sources = {'lean/'+m.replace('.','/')+'.lean' for m in project_modules} | {
        'lean/Tests/ScriptEcdsa.lean','lean/Tests/ScriptEcdsaExample.lean','lean/Tests/ScriptEcdsaMutants.lean',
        'lean/Zcash/Meta/IntegrityExport.lean','lean/Zcash/Meta/CompilerLowering.lean',
        'lean/lakefile.toml','lean/lake-manifest.json',
        'lean/lean-toolchain','toolchains.lock.toml','crates/offline-native/Cargo.lock',
        'crates/offline-native/src/historical/script_primitives.rs','tools/script_ecdsa_evidence.py',
        'lean/Zcash/Primitives/EthLib/LICENSE-CC0'}
    same(manifest['sourcePaths'], sorted(expected_sources), 'component source path inventory')
    bound_sources(folder/'bindings/source', manifest['source'], folder/'source', manifest['sourcePaths'])
    require((folder/'script_ecdsa_evidence.py').read_bytes() ==
            (folder/'source/tools/script_ecdsa_evidence.py').read_bytes(), 'normal reader source identity')
    cfg = tomllib.loads((folder/'source/toolchains.lock.toml').read_text())['lean']
    same(cfg['source_commit'], LEAN, 'Lean lock source')
    same(cfg['mathlib_revision'], MATHLIB, 'Mathlib lock source')
    deps = loads((folder/'source/lean/lake-manifest.json').read_text())['packages']
    same({r['name']: r['rev'] for r in deps}, manifest['lakePackages'], 'exact external dependency pins')
    declarations = {r['name_text']: r for r in a['declarations']}
    require(len(declarations) == len(a['declarations']), 'duplicate audit declarations')
    for law in (*[PREFIX+'.'+n for n in LAW_NAMES],
                'EthLib.Cryptography.Secp256k1.card_point',
                'EthLib.Cryptography.Secp256k1.Point.addOrderOf_generator',
                'EthLib.Cryptography.Secp256k1.Ecdsa.laws',
                'EthLib.Cryptography.Secp256k1.Ecdsa.verify_neg_s',
                'EthLib.Cryptography.Ecdsa.Curve.Laws.verify_eq_true_iff'):
        row = declarations[law]
        require(row['kind'] == 'thm' and row['exported'] and row['proof_term_hash'] and
                row['proof_dependencies'] and set(row['axioms']) <= set(a['axiom_modules']),
                'missing kernel theorem: '+law)
    forbidden = ('signWith', 'IsForgery', 'Rfc6979', 'KeyRecovery')
    require(all(not any(f in key for f in forbidden) for key in declarations), 'non-verification declaration')
    on_disk = manifest['projectArtifacts']
    same(set(on_disk) == project_modules, True, 'project artifact module coverage')
    for m, args in on_disk.items():
        same(args['original'], a['resolved_artifacts'][m], 'resolved artifact origin')
        stem = m.replace('.','/')
        same(sorted(args['roles']), sorted(PRODUCTS), 'public / private / IR companions')
        for role, digest in args['roles'].items():
            same(sha(folder/'artifacts'/(stem+role)), digest, 'artifact component '+m+role)
    native = loads((p/'native-actor.json').read_text())
    prior = loads((folder/'native-deployment.json').read_text())
    same(native['sha256'], prior['programs']['native']['sha256'], 'previously selected native executable')
    require('arm64' in native['architecture'] and native['bytes'] > 0, 'unmodified original producer architecture')
    same((p/'public-example.exit').read_text().strip(), '0', 'public consumer exit')
    same((p/'public-example.out.txt').read_text().strip(),
         'ECDSA verification: valid; empty digest: width error', 'public consumer output')
    return len(project_modules), len(declarations)


def read_component(folder):
    same(file_inventory(folder), loads((folder/'seal.json').read_text()), 'sealed membership')
    for name, digest in LOCKED.items():
        require(sha(folder/'locked'/name) == digest, 'locked native crate digest')
    p = folder/'producer'
    m = signed_material(p/'locked-signed-fixtures.txt')
    recorded = loads((p/'retained-vm.json').read_text())
    require(recorded['label'] == 'retained-producer-subset', 'retained producer role')
    primitive = schedule_primitive(m)
    vm = schedule_vm(m, recorded['records'])
    same(lines(p/'lean.in.jsonl'), primitive+[row for row, _ in vm], 'complete selected input schedule')
    expected = {}
    point_x = {}
    for row in primitive:
        value, x = reference(row)
        expected[row['id']], point_x[row['id']] = value, x
    require(point_x['rebuilt-infinity'] == {'rebuilt': True, 'x': None}, 'infinity must follow the group equation')
    sep = expected['rebuilt-x-r-plus-n']
    require(sep['raw'] and point_x['rebuilt-x-r-plus-n']['x'] == N+sep['scalars'][0], 'x = r+n vector')
    require(expected['r-n-minus-one']['scalars'][0] == expected['s-n-minus-one']['scalars'][1] == N-1,
            'range upper endpoint admitted by syntax')
    require(expected['r-n']['scalars'][0] == expected['s-n']['scalars'][1] == N and
            not expected['r-n']['raw'] and not expected['s-n']['raw'], 'n is not a scalar')
    require(expected['native-zero-message']['raw'] and expected['native-max-message']['raw'], 'raw message bounds')
    for case in ('native-compressed-even', 'native-uncompressed-even', 'native-hybrid-even',
                 'native-compressed-odd', 'native-uncompressed-odd', 'native-hybrid-odd', 'native-high-s'):
        require(expected[case]['raw'], 'positive signature class '+case)
    for row, target in vm:
        validate_vm(row, target)
    same(lines(p/'lean.out.jsonl'), list(expected.values())+[target for _, target in vm],
         'Lean byte / verify / VM outcomes differ from independent reference')
    good = [r for r in primitive if len(r['digest']) == 64]
    current_requests = [native_request(r) for r in good]
    same(lines(p/'native.in.jsonl'), [current_requests], 'native original requests')
    same(lines(p/'native.out.jsonl'), [[dict(request=q, result=expected[r['id']]['raw'])
          for r, q in zip(good, current_requests, strict=True)]], 'locked native agreement and association')
    for name in ('lean', 'native', 'mutants'):
        runmeta = loads((p/(name+'.run.json')).read_text())
        require(runmeta['label'] == 'original-producer' and type(runmeta['code']) is int and
                runmeta['code'] == 0 and not (p/(name+'.err.txt')).read_bytes(), 'successful producer '+name)
    for r in primitive:
        if len(r['digest']) == 64:
            continue
        name = 'native-'+r['id']
        same(lines(p/(name+'.in.jsonl')), [[native_request(r)]], 'invalid-width native request')
        fail = loads((p/(name+'.run.json')).read_text())
        message = 'invalid or oversized lowercase hex' if len(r['digest']) > 64 else 'invalid verify association'
        require(fail['code'] == 2 and not lines(p/(name+'.out.jsonl')) and
                (p/(name+'.err.txt')).read_text().strip() == 'historical-canopy-reference: '+message,
                'invalid-width must be transport refusal')
    changed = mutation_inputs(primitive)
    same(lines(p/'mutants.in.jsonl'), changed, 'algorithm controls input schedule')
    reference_mutants = []
    for row in changed:
        case, mutant = row['id'], row['mutant']
        modified = reference(row, mutant)[0]['raw']
        require(modified != expected[case]['raw'], f'unseparated mutant {mutant}')
        reference_mutants.append(dict(id=case, mutant=mutant, result=modified))
    same(lines(p/'mutants.out.jsonl'), reference_mutants, 'compiled algorithm controls')
    audit = validate_audit(folder)
    return dict(label='detached-readback', claim='component: verification, adapters, specialized VM',
                primitive=len(primitive), vm=len(vm), native=len(good), nativeWidthRefusals=len(primitive)-len(good),
                controls=MUTANTS, replayControls=CONTROLS, kernelAudit=audit)


def pack(folder, repo, shared, deployment):
    """Assemble selected evidence; no recompilation and no native executables."""
    p = folder/'producer'
    a = loads((p/'kernel-audit.json').read_text())
    modules = sorted(m['module'] for m in a['modules'] if m['module'].startswith('Zcash.'))
    source = folder/'source'
    upstream = folder/'upstream'
    git_upstream = shared/('EthLib-'+UPSTREAM)
    for root in (source, upstream, folder/'artifacts', folder/'bindings'):
        require(not root.exists(), 'pack needs an unused destination: '+str(root))
    extra = {'lean/Tests/ScriptEcdsa.lean','lean/Tests/ScriptEcdsaExample.lean','lean/Tests/ScriptEcdsaMutants.lean',
             'lean/Zcash/Meta/IntegrityExport.lean','lean/Zcash/Meta/CompilerLowering.lean',
             'lean/lakefile.toml','lean/lake-manifest.json',
             'lean/lean-toolchain','toolchains.lock.toml','crates/offline-native/Cargo.lock',
             'crates/offline-native/src/historical/script_primitives.rs','tools/script_ecdsa_evidence.py',
             'lean/Zcash/Primitives/EthLib/LICENSE-CC0'}
    paths = sorted(extra | {'lean/'+m.replace('.','/')+'.lean' for m in modules})
    selection = loads((folder/'upstream-selection.json').read_text())
    originals = sorted({'lean-toolchain','lake-manifest.json','LICENSE'} |
                       {r['upstream_path'] for r in selection['units'].values()})

    def put(path, data):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    def git(*args):
        return subprocess.check_output(['git', *args], cwd=repo)

    revision = git('rev-parse','HEAD').decode().strip()
    for path in paths:
        raw = git('show', revision+':'+path)
        require(raw == (repo/path).read_bytes(), 'uncommitted source '+path)
        put(source/path, raw)
    for path in originals:
        put(upstream/path, (git_upstream/path).read_bytes())

    def bind(paths, commit, binding, read_tree):
        put(binding/'commit', commit)
        root = commit.split(b'\n', 1)[0].split()[1].decode()
        trees = {}
        for path in paths:
            current = root
            for part in path.split('/'):
                if current not in trees:
                    raw = read_tree(current)
                    put(binding/'trees'/current, raw)
                    trees[current] = tree_entries(raw)
                _, current = trees[current][part]

    bind(paths, git('cat-file','commit',revision), folder/'bindings/source',
         lambda oid: git('cat-file','tree',oid))
    bind(originals, (shared/'ethlib.commit').read_bytes(), folder/'bindings/upstream',
         lambda oid: (shared/'ethlib-trees'/oid).read_bytes())
    artifacts = {}
    for module in modules:
        origin = a['resolved_artifacts'][module]
        stem = module.replace('.','/')
        roles = {}
        for role in PRODUCTS:
            path = Path(origin.removesuffix('.olean')+role)
            require(path.name == Path(stem+role).name, 'component artifact module path')
            target = folder/'artifacts'/(stem+role)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
            roles[role] = sha(target)
        artifacts[module] = dict(original=origin, roles=roles)
    lock = loads((source/'lean/lake-manifest.json').read_text())
    existing = ['lake','env','lean']
    version = subprocess.check_output(existing+['--version'],cwd=repo/'lean',text=True).strip()
    compiler = Path(subprocess.check_output(['lake','env','which','lean'],cwd=repo/'lean',text=True).strip())
    manifest = dict(baseline=BASE, source=revision, runtimeCut=RUNTIME, upstream=UPSTREAM,
        role='standalone.component.script-ecdsa', sourcePaths=paths,
        toolchain=dict(version=version, commit=LEAN, compilerPath=str(compiler), sha256=sha(compiler)),
        mathlib=MATHLIB,lakePackages={r['name']:r['rev'] for r in lock['packages']},
        audit=dict(code=0, sha256=sha(p/'kernel-audit.json'),
                   command=existing+['--run','Zcash/Meta/IntegrityExport.lean']+AUDIT_ROOTS),
        projectArtifacts=artifacts,
        coverage=dict(present=['selected source', 'private/public Lean audit and artifacts', 'raw producer streams',
                               'normal component reader', 'locked native parser source and observations'],
                    retainedElsewhere=['first-party base acceptance route and original full C++ VM campaign',
                                       'test-only native fixture generator (material and producer identity supplied)',
                                       'selected-pair integration and accepted/retained original-byte history'],
                    externalForRebuild=['exact Lean 4.37.1 toolchain', 'pinned Lake package sources and artifacts',
                                        'original native verification deployment'],
                    notClaimed=['universal native equivalence', 'ECDSA security', 'full pair qualification',
                                'detached recompilation', 'constant time', 'new signing API']))
    shutil.copyfile(deployment, folder/'native-deployment.json')
    shutil.copyfile(source/'tools/script_ecdsa_evidence.py', folder/'script_ecdsa_evidence.py')
    (folder/'component.json').write_text(dump(manifest)+'\n')
    (folder/'seal.json').write_text(dump(file_inventory(folder))+'\n')


def challenge(folder):
    """Corrupt reached, well-shaped evidence, recompute its seal, and reject it."""
    lean_path = 'producer/lean.out.jsonl'
    native_path = 'producer/native.out.jsonl'
    mutation_path = 'producer/mutants.out.jsonl'
    artifact_path = 'artifacts/Zcash/Validation/Historical/ScriptEcdsaProofs.olean.private'
    out = {}
    with tempfile.TemporaryDirectory(dir=folder.parent) as d:
        relocated = Path(d)/'component'
        shutil.copytree(folder, relocated, copy_function=os.link)
        original_seal = loads((folder/'seal.json').read_text())

        def replay(name, rel, raw, expected):
            path = relocated/rel
            path.unlink()
            path.write_bytes(raw)
            seal = relocated/'seal.json'
            seal.unlink()
            seal.write_text(dump(original_seal | {rel: sha(path)})+'\n')
            try:
                read_component(relocated)
            except ValueError as exc:
                same(str(exc), expected, 'wrong rejection stage for '+name)
                out[name] = str(exc)
            else:
                raise ValueError('rehashed mutation survived: '+name)
            finally:
                path.unlink()
                os.link(folder/rel, path)
                seal.unlink()
                os.link(folder/'seal.json', seal)

        observed = lines(folder/lean_path)
        first = observed[0]['raw']
        observed[0]['raw'] = not first
        mismatch = 'Lean byte / verify / VM outcomes differ from independent reference'
        replay('raw-false-rehashed', lean_path, ''.join(dump(x)+'\n' for x in observed).encode(), mismatch)
        observed[0]['raw'] = first
        relevant = next(r for r in observed if r['id'] == 'v5-p2sh-multisig-followup')
        trial = next(e for e in relevant['events'] if e['kind'] == 'verify')
        original_digest = trial['digest']
        trial['digest'] = '00'*32
        replay('rebound-trial-digest-rehashed', lean_path, ''.join(dump(x)+'\n' for x in observed).encode(), mismatch)
        trial['digest'] = original_digest
        replay('omitted-case-rehashed', lean_path, ''.join(dump(x)+'\n' for x in observed[:-1]).encode(), mismatch)
        native = lines(folder/native_path)
        native[0][0]['result'] = int(native[0][0]['result'])
        replay('native-integer-for-boolean-rehashed', native_path, (dump(native[0])+'\n').encode(),
               'locked native agreement and association')
        mutants = lines(folder/mutation_path)
        mutants[0]['result'] = not mutants[0]['result']
        replay('surviving-mutant-rehashed', mutation_path,
               ''.join(dump(x)+'\n' for x in mutants).encode(), 'compiled algorithm controls')
        replay('private-body-substitution-rehashed', artifact_path, b'not the original artifact',
               'artifact component '+PREFIX+'Proofs.olean.private')
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest='command', required=True)
    for command, args in (('produce', ('repo','native','retained')), ('mutate', ('repo',)),
                          ('pack', ('repo','shared','deployment')), ('read', ()), ('challenge', ())):
        parser = sub.add_parser(command)
        parser.add_argument('folder', type=Path)
        for k in args:
            parser.add_argument(k, type=Path)
    args = ap.parse_args()
    if args.command == 'produce':
        produce(args.folder, args.repo, args.native, args.retained)
    elif args.command == 'mutate':
        mutate(args.folder, args.repo)
    elif args.command == 'pack':
        pack(args.folder, args.repo, args.shared, args.deployment)
    elif args.command == 'challenge':
        print(dump(challenge(args.folder)))
    else:
        print(dump(read_component(args.folder)))


if __name__ == '__main__':
    main()
