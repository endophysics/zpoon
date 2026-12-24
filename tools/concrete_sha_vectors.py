#!/usr/bin/env python3
"""SHA-256 raw-byte conformance observations; verify never invokes the producer.

Reference: NIST CAVP byte-oriented SHA-256 ShortMsg, downloaded from
https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/shs/shabytetestvectors.zip
ZIP SHA-256 929ef80b7b3418aca026643f6f248815913b60e01741a44bba9e118067f4c9b8.
The official raw member is pinned; the supplied upstream copy differs only in
CRLF normalization and one final blank line. The official vectors themselves
are unchanged. SHA256ShortMsg.rsp SHA-256 is recorded below.
Reference fixture recipe: this script's freeze --output <fresh-file> command uses the OpenSSL command-line
SHA-256 implementation, not Python hashlib. NIST supplies the first digest for the
65 CAVP messages; OpenSSL supplies SHA256d and synthetic-message expectations.
The provenance of an OpenSSL build must not be conflated with HACL*. The
producer's source hash records the visible source at invocation; it is not a
proof that the supplied binary was built from that source. Verification reads
retained observations and does not execute or authenticate the binary. The
fast qualification gate checks the observed compiler against the project pin.
"""
import argparse
import hashlib
import json
import pathlib
import platform
import subprocess
import sys

from lean_artifacts import selected_lake

ROOT = pathlib.Path(__file__).resolve().parents[1]
NIST = ROOT / 'fixtures/sha256/SHA256ShortMsg.rsp'
REFERENCE = ROOT / 'fixtures/sha256/openssl-reference.json'
NIST_SHA = '75e1cb83994638481808e225b9eb0c1ebd0c232d952ac42b61abce6363be283c'
REFERENCE_SHA = 'de654f3fe67e11827b448c29c8df2c794668b235a874eef846a9dc8b4296e064'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def canonical(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':')) + '\n').encode()


def openssl(data):
    return subprocess.run(['openssl', 'dgst', '-sha256', '-binary'], input=data,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout


# Independent test-only round interpreter. It is not imported by the producer and
# never supplies an expected digest. Its unmodified output must match the pinned
# OpenSSL and NIST values before any semantic fault can count as detected.
K = (
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2)
IV = (0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
      0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19)
MASK = 0xffffffff


def control_hash(message, fault=''):
    size = len(message)
    zeros = (55 - size) % 64
    if fault == 'boundary' and size % 64 == 55:
        zeros += 64
    endian = 'little' if fault == 'length-endian' else 'big'
    padded = message + b'\x80' + bytes(zeros) + (size * 8).to_bytes(8, endian)
    state = list(IV)
    if fault == 'iv':
        state[0] ^= 1
    rotr = lambda x, n: ((x >> n) | (x << (32-n))) & MASK
    for start in range(0, len(padded), 64):
        block = padded[start:start+64]
        w = [int.from_bytes(block[i:i+4], 'big') for i in range(0, 64, 4)]
        for i in range(16, 64):
            x, y = w[i-15], w[i-2]
            s0 = rotr(x,7) ^ rotr(x,18) ^ (x >> 3)
            s1 = rotr(y,17) ^ rotr(y,19) ^ (y >> 10)
            w.append((w[i-16] + s0 + w[i-7] + s1) & MASK)
        a,b,c,d,e,f,g,h = state
        for i in range(64):
            s1 = rotr(e,6) ^ rotr(e,11) ^ rotr(e,25)
            choice = (e & f) ^ (~e & g)
            const = K[i] ^ (1 if fault == 'k' and i == 0 else 0)
            t1 = (h + s1 + choice + const + w[i]) & MASK
            s0 = rotr(a,2) ^ rotr(a,13) ^ rotr(a,22)
            majority = (a & b) ^ (a & c) ^ (b & c)
            t2 = (s0 + majority) & MASK
            a,b,c,d,e,f,g,h = (t1+t2)&MASK,a,b,c,(d+t1)&MASK,e,f,g
        state = [(x+y)&MASK for x,y in zip(state, (a,b,c,d,e,f,g,h))]
    return b''.join(x.to_bytes(4, 'big') for x in state)


def semantic_controls(rows):
    # Positive constrains the interpreter against every immutable reference row.
    for row in rows:
        msg = bytes.fromhex(row['input'])
        first = control_hash(msg)
        if first.hex() != row['hash'] or control_hash(first).hex() != row['double']:
            raise ValueError('control interpreter positive disagrees with reference')
    witness = next(row for row in rows if len(bytes.fromhex(row['input'])) == 55)
    message = bytes.fromhex(witness['input'])
    expected = witness['hash']
    for fault in ('boundary', 'length-endian', 'iv', 'k'):
        # Both hypothetical execution and model receive the same fault; agreement
        # between them is not the oracle. The unchanged NIST output is.
        execution = control_hash(message, fault)
        model = control_hash(message, fault)
        if execution != model or execution.hex() == expected:
            raise ValueError('coupled fault not detected: ' + fault)
    first = bytes.fromhex(witness['hash'])
    expected_double = witness['double']
    variants = [first, control_hash(first[::-1]), control_hash(first.hex().encode('ascii'))]
    if any(v.hex() == expected_double for v in variants):
        raise ValueError('SHA256d composition control not detected')


def nist_rows(data):
    if digest(data) != NIST_SHA:
        raise ValueError('NIST source digest mismatch')
    lines = data.decode('ascii').splitlines()
    rows = []
    pending = {}
    for line in lines:
        if line.startswith(('Len = ', 'Msg = ', 'MD = ')):
            key, value = line.split(' = ')
            if key in pending:
                raise ValueError('duplicate CAVP field')
            pending[key] = value
            if key == 'MD':
                if set(pending) != {'Len', 'Msg', 'MD'}:
                    raise ValueError('incomplete CAVP row')
                bits = int(pending['Len'])
                msg = bytes.fromhex(pending['Msg']) if bits else b''
                md = bytes.fromhex(pending['MD'])
                if bits % 8 or len(msg) * 8 != bits or len(md) != 32:
                    raise ValueError('bad CAVP dimensions')
                rows.append((msg, md))
                pending = {}
    if pending or [len(x[0]) for x in rows] != list(range(65)):
        raise ValueError('incomplete CAVP inventory')
    return rows


def messages(cavp):
    extra = [b'abc', bytes([0, 0x80, 0xff, 0, 1, 0x7f]),
             *[bytes((37*i + 19*(i//64) + 11) % 256 for i in range(n))
               for n in (55, 56, 63, 64, 65, 119, 120, 127, 128, 129, 255, 256, 511)]]
    return [m for m, _ in cavp] + extra


def freeze(output):
    cavp = nist_rows(NIST.read_bytes())
    rows = []
    for i, msg in enumerate(messages(cavp)):
        first = openssl(msg)
        if i < len(cavp) and first != cavp[i][1]:
            raise ValueError('OpenSSL disagrees with NIST')
        rows.append({'input': msg.hex(), 'hash': first.hex(), 'double': openssl(first).hex()})
    version = subprocess.run(['openssl', 'version', '-a'], check=True, capture_output=True, text=True).stdout
    data = canonical({'backend': 'OpenSSL command-line dgst -sha256 -binary',
                      'version': version, 'nist_sha256': NIST_SHA, 'rows': rows})
    with output.open('xb') as stream:
        stream.write(data)
    print(digest(data))


def json_strict(data):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError('duplicate JSON field: ' + key)
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=pairs, parse_constant=lambda value: (_ for _ in ()).throw(
        ValueError('non-finite JSON number: ' + value)))


def load_reference(data, nist):
    if digest(data) != REFERENCE_SHA:
        raise ValueError('reference fixture digest mismatch')
    ref = json_strict(data)
    if set(ref) != {'backend', 'version', 'nist_sha256', 'rows'} or ref['nist_sha256'] != NIST_SHA:
        raise ValueError('invalid reference metadata')
    cavp = nist_rows(nist)
    rows = ref['rows']
    if [r['input'] for r in rows] != [m.hex() for m in messages(cavp)]:
        raise ValueError('invalid reference inventory')
    for i, row in enumerate(rows):
        if set(row) != {'input', 'hash', 'double'} or any(len(bytes.fromhex(row[k])) != 32 for k in ('hash', 'double')):
            raise ValueError('invalid reference row')
        if i < len(cavp) and row['hash'] != cavp[i][1].hex():
            raise ValueError('reference disagrees with NIST')
    return ref


def validate(ref, result):
    if set(result) != {'rows', 'batch', 'lengths'}:
        raise ValueError('invalid observation fields')
    expected_batch = {'positive', 'independent_digest', 'shuffled_rejected', 'wrong_occurrence_rejected',
                      'wrong_digest_checked_but_untruthful'}
    if set(result['batch']) != expected_batch or any(v is not True for v in result['batch'].values()):
        raise ValueError('batch association/truth controls failed')
    bits = [0, 8, 448, 0x0102030405060708, 2**64 - 8, 2**64, 2**64 + 8]
    expected_lengths = [{'bits': n, 'bytes': (n % 2**64).to_bytes(8, 'big').hex()} for n in bits]
    if result['lengths'] != expected_lengths:
        raise ValueError('big-endian modular length encoding mismatch')
    semantic_controls(ref['rows'])
    if len(result['rows']) != len(ref['rows']):
        raise ValueError('observation count mismatch')
    for expected, observed in zip(ref['rows'], result['rows']):
        if set(observed) != {'input', 'hash', 'model', 'double'}:
            raise ValueError('unexpected observation field')
        if observed != {**expected, 'model': expected['hash']}:
            raise ValueError('primitive, model or raw-intermediate SHA256d mismatch')


def verify(folder):
    expected_names = {'nist.rsp', 'reference.json', 'input.json', 'observation.json', 'producer.json', 'manifest.json'}
    if {p.name for p in folder.iterdir()} != expected_names or any(not p.is_file() or p.is_symlink() for p in folder.iterdir()):
        raise ValueError('incomplete or unexpected evidence membership')
    manifest = json_strict((folder / 'manifest.json').read_bytes())
    if set(manifest) != expected_names - {'manifest.json'}:
        raise ValueError('invalid manifest')
    for name, h in manifest.items():
        if digest((folder / name).read_bytes()) != h:
            raise ValueError('evidence digest mismatch: ' + name)
    ref = load_reference((folder / 'reference.json').read_bytes(), (folder / 'nist.rsp').read_bytes())
    inputs = json_strict((folder / 'input.json').read_bytes())
    if inputs != [r['input'] for r in ref['rows']]:
        raise ValueError('input inventory mismatch')
    producer = json_strict((folder / 'producer.json').read_bytes())
    if set(producer) != {'binary_sha256', 'binary_path', 'command', 'stderr', 'exit_code',
                        'source_sha256', 'reader_sha256', 'architecture', 'lean_command', 'lean_version'} or producer['exit_code'] != 0:
        raise ValueError('producer failed or malformed')
    if any(len(producer[k]) != 64 for k in ('binary_sha256', 'source_sha256', 'reader_sha256')):
        raise ValueError('missing source, reader or binary identity')
    if producer['reader_sha256'] != digest(pathlib.Path(__file__).read_bytes()):
        raise ValueError('reader identity differs from original')
    validate(ref, json_strict((folder / 'observation.json').read_bytes()))
    print(f"verified {len(inputs)} observations; NIST 65; batch 5; length 7; coupled faults 4; composition faults 3 (retained outputs only)")
    return producer


def run(probe, folder):
    refdata, nist = REFERENCE.read_bytes(), NIST.read_bytes()
    ref = load_reference(refdata, nist)
    folder.mkdir(parents=True, exist_ok=False)
    inp = canonical([r['input'] for r in ref['rows']])
    process = subprocess.run([str(probe.resolve())], input=inp, capture_output=True)
    (folder / 'nist.rsp').write_bytes(nist)
    (folder / 'reference.json').write_bytes(refdata)
    (folder / 'input.json').write_bytes(inp)
    (folder / 'observation.json').write_bytes(process.stdout)
    lean_command = [selected_lake(), 'env', 'lean', '--version']
    producer = {'binary_sha256': digest(probe.read_bytes()), 'binary_path': str(probe.resolve()),
                'command': [str(probe.resolve())], 'stderr': process.stderr.decode('utf-8', 'replace'),
                'exit_code': process.returncode,
                'source_sha256': digest((ROOT / 'lean/Tests/Sha256Vectors.lean').read_bytes()),
                'reader_sha256': digest(pathlib.Path(__file__).read_bytes()),
                'architecture': platform.machine(),
                'lean_command': lean_command,
                'lean_version': subprocess.run(lean_command, cwd=ROOT / 'lean',
                                               check=True, capture_output=True, text=True).stdout.strip()}
    (folder / 'producer.json').write_bytes(canonical(producer))
    names = ('nist.rsp', 'reference.json', 'input.json', 'observation.json', 'producer.json')
    (folder / 'manifest.json').write_bytes(canonical({n: digest((folder / n).read_bytes()) for n in names}))
    verify(folder)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action', required=True)
    f = sub.add_parser('freeze', help='reproduce reference fixture with local OpenSSL')
    f.add_argument('--output', type=pathlib.Path, required=True, help='fresh file; never overwrites the pinned fixture')
    r = sub.add_parser('run')
    r.add_argument('--probe', type=pathlib.Path, required=True)
    r.add_argument('--output', type=pathlib.Path, required=True)
    v = sub.add_parser('verify')
    v.add_argument('--output', type=pathlib.Path, required=True)
    args = parser.parse_args()
    if args.action == 'freeze':
        freeze(args.output)
    elif args.action == 'run':
        run(args.probe, args.output)
    else:
        verify(args.output)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError, KeyError, TypeError) as error:
        print(f'concrete SHA vector evidence: {error}', file=sys.stderr)
        sys.exit(1)
