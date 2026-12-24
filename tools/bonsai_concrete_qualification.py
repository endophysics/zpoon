"""Focused concrete Bonsai qualification against frozen fixtures and native verifier."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import resource
import time

from bonsai_session import Session
from observations import canonical_hash, sha256
import v7_digest_json as strict
import v7_pq_bonsai as reference

ROOT = Path(__file__).resolve().parents[1]
DOMAINS = {"s-tree": (hashlib.blake2s, bytes(8), 32),
           "s-wot": (hashlib.blake2s, b"ZPQWOTv1", 32),
           "b-tree": (hashlib.blake2b, bytes(16), 64),
           "b-message": (hashlib.blake2b, b"ZPQMSGv1" + bytes(8), 64),
           "b-digest": (hashlib.blake2b, b"ZPQDGSv1" + bytes(8), 64)}
LENGTHS = (0, 1, 63, 64, 65, 127, 128, 129, 257)
RSS_MEANING = "maximum over child processes, bytes on macOS and KiB on Linux"


def require_equal(actual, expected, stage):
    if not strict.equal(actual, expected):
        raise ValueError(stage)


def duration(value):
    # Elapsed monotonic seconds, not a consensus integer. Timeouts apply to I/O,
    # not the elapsed time including process creation and cleanup.
    if type(value) not in (int, float) or value < 0 or (type(value) is float and not math.isfinite(value)):
        raise ValueError("invalid duration")


def exchange(executable, request):
    start = time.monotonic()
    with Session([str(executable)], cwd=ROOT, timeout=300, step_timeout=300) as session:
        session.send(strict.encoded(request))
        session.close_input()
        reply = session.receive()
        stderr = session.finish()
    if stderr:
        raise ValueError(f"bad reply from {executable}: {stderr}")
    return reply, time.monotonic() - start


def requests_for(fixtures, vectors):
    requests = []
    for name, case in fixtures['cases'].items():
        for index, signature in enumerate(case['signatures']):
            key = case['secondKey'] if name == 'threshold' and index == 1 else case['key']
            message = case['messages'][0 if name == 'threshold' else index]
            requests.append((f'{name}-{index}', dict(key=key, message=message,
                context=case['context'], signature=signature), True, {}))
    kat = strict.load(vectors / 'kat.json')
    names = set()
    for case in kat['cases']:
        name = 'kat-' + case['name']
        if name in names or type(case['valid']) is not bool:
            raise ValueError('invalid upstream KAT inventory or verdict')
        names.add(name)
        requests.append((name, dict(key=case['public_key'], message=case['message'],
            context=case['context'], signature=case['signature']), case['valid'], case))
    if 'kat-second-counter-in-layer-0' not in names:
        raise ValueError('missing nonminimal-counter vector')
    # Original upstream kat.json, public key and all ten binary pairs, not
    # a checksum selected by the submitted differential report.
    files = ['kat.json', 'pk.bin', *(f'{i}.{suffix}' for i in range(130, 140) for suffix in ('msg', 'sig'))]
    if canonical_hash({name: sha256(vectors / name) for name in files}) != (
            '56696830c38927a036fe3ffdbde477bc7bbbcf75c6e329d2afb0f060d83d4a50'):
        raise ValueError('upstream vector identity')
    public_key = (vectors / 'pk.bin').read_bytes().hex()
    for index in range(130, 140):
        requests.append((f'binary-{index}', dict(key=public_key,
            message=(vectors / f'{index}.msg').read_bytes().hex(), context='',
            signature=(vectors / f'{index}.sig').read_bytes().hex()), True, {}))
    original = requests[0][1]
    raw = bytearray.fromhex(original['signature']); raw[0] ^= 1
    requests += [('tampered-signature', dict(original, signature=raw.hex()), False, {}),
                 ('wrong-context', dict(original, context=b'ZcashX'.hex()), False, {})]
    return requests


def reference_record(name, fields, expected, case):
    calls = []
    trace = reference.inspect(*(bytes.fromhex(fields[k]) for k in
        ('key', 'message', 'context', 'signature')), calls)
    require_equal(trace['accepted'], expected, f'fixture expectation changed: {name}')
    if 'fors_leaves' in case:
        intermediate = {'fors_leaves': trace['fors_leaves'], 'hypertree_index': trace['hypertree_index'],
            'fors_public_key': trace['fors_public_key'], 'layer_roots': [x['root'] for x in trace['layers']],
            'one_time_counters': [x['counter'] for x in trace['layers']]}
        require_equal({k: case[k] for k in intermediate}, intermediate, f'upstream intermediate mismatch: {name}')
    roots = None if trace['stage'] != 'root' else [trace['fors_public_key']] + [x['root'] for x in trace['layers']]
    return {'name': name, 'request': fields, 'actual': {'accepted': expected, 'roots': roots},
        'native': {'accepted': expected, 'request': {'binding': {}, 'operation': 'verify', **fields}},
        'referenceHashCalls': {'short': sum(len(c[0]) == 8 for c in calls),
                               'long': sum(len(c[0]) == 16 for c in calls)},
        'referenceStage': trace['stage'], 'referenceRoots': roots,
        'counters': [layer['counter'] for layer in trace.get('layers', [])]}


def validate_record(row, expected):
    if not isinstance(row, dict) or set(row) != set(expected) | {'seconds', 'nativeSeconds'}:
        raise ValueError('signature record shape')
    duration(row['seconds']); duration(row['nativeSeconds'])
    require_equal({k: row[k] for k in expected}, expected, 'signature observation')


def validate_hash(row, domain, n):
    fn, person, size = DOMAINS[domain]
    answer = fn(bytes(i % 256 for i in range(n)), person=person, digest_size=size).hexdigest()
    if not isinstance(row, dict) or set(row) != {'domain', 'bytes', 'expected', 'actual', 'seconds'}:
        raise ValueError('hash record shape')
    duration(row['seconds'])
    require_equal({k: row[k] for k in ('domain', 'bytes', 'expected', 'actual')},
                  {'domain': domain, 'bytes': n, 'expected': answer, 'actual': {'output': answer}}, 'hash observation')


def verify_retained(root: Path, ids: dict, *, legacy: bool):
    try:
        _verify_retained(root, ids)
    except (KeyError, TypeError, IndexError, AttributeError) as exc:
        raise ValueError('malformed differential report or fixture') from exc


def _verify_retained(root, ids):
    report = strict.load(root / 'differential.json')
    if not isinstance(report, dict) or set(report) != {'fixtureSha256', 'probeSha256', 'nativeSha256', 'upstreamKatSha256', 'hashes', 'signatures', 'childrenPeakRssPlatformUnits', 'rssMeaning'}:
        raise ValueError('differential report shape')
    fixture_path = ROOT / 'fixtures/v7-pq/signatures.json'
    vectors = root / 'upstream/vectors'
    if fixture_path.read_bytes() != (root / 'signatures.json').read_bytes():
        raise ValueError('fixture identity')
    for key, value in [('fixtureSha256', hashlib.sha256(fixture_path.read_bytes()).hexdigest()),
        ('upstreamKatSha256', hashlib.sha256((vectors / 'kat.json').read_bytes()).hexdigest()),
        ('probeSha256', ids['probe']['sha256']), ('nativeSha256', ids['pq']['sha256']), ('rssMeaning', RSS_MEANING)]:
        require_equal(report[key], value, key)
    if type(report['childrenPeakRssPlatformUnits']) is not int or report['childrenPeakRssPlatformUnits'] < 0:
        raise ValueError('RSS type')
    hashes = [(domain, n) for domain in DOMAINS for n in LENGTHS]
    if not isinstance(report['hashes'], list) or len(report['hashes']) != len(hashes):
        raise ValueError('hash inventory')
    for row, (domain, n) in zip(report['hashes'], hashes, strict=True):
        validate_hash(row, domain, n)
    requests = requests_for(strict.load(fixture_path), vectors)
    if not isinstance(report['signatures'], list) or len(report['signatures']) != len(requests):
        raise ValueError('signature inventory')
    for row, request in zip(report['signatures'], requests, strict=True):
        validate_record(row, reference_record(*request))


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument('--probe', type=Path, required=True)
    parser.add_argument('--native', type=Path, required=True)
    parser.add_argument('--upstream-vectors', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args(argv)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'differential.json').unlink(missing_ok=True)
    fixture_path = ROOT / 'fixtures/v7-pq/signatures.json'
    report = {'fixtureSha256': hashlib.sha256(fixture_path.read_bytes()).hexdigest(),
        'probeSha256': hashlib.sha256(args.probe.read_bytes()).hexdigest(),
        'nativeSha256': hashlib.sha256(args.native.read_bytes()).hexdigest(),
        'upstreamKatSha256': hashlib.sha256((args.upstream_vectors / 'kat.json').read_bytes()).hexdigest(),
        'hashes': [], 'signatures': []}
    for domain, (fn, person, size) in DOMAINS.items():
        for n in LENGTHS:
            data = bytes(i % 256 for i in range(n))
            actual, seconds = exchange(args.probe, {'operation': 'hash', 'domain': domain, 'input': data.hex()})
            row = {'domain': domain, 'bytes': n, 'expected': fn(data, person=person, digest_size=size).hexdigest(), 'actual': actual, 'seconds': seconds}
            validate_hash(row, domain, n); report['hashes'].append(row)
    for request in requests_for(strict.load(fixture_path), args.upstream_vectors):
        expected = reference_record(*request)
        fields = request[1]
        native, native_seconds = exchange(args.native, {'binding': {}, 'operation': 'verify', **fields})
        actual, seconds = exchange(args.probe, {'operation': 'verify', **fields})
        row = dict(expected, native=native, actual=actual, seconds=seconds, nativeSeconds=native_seconds)
        validate_record(row, expected); report['signatures'].append(row)
    report['childrenPeakRssPlatformUnits'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    report['rssMeaning'] = RSS_MEANING
    (args.output / 'differential.json').write_text(json.dumps(report, indent=2, allow_nan=False) + '\n')
    print(f"passed {len(report['hashes'])} hashes, {len(report['signatures'])} signatures")


if __name__ == '__main__':
    main()
