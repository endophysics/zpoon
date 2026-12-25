#!/usr/bin/env python3
"""NU8 §7.3: resolved-input components and an original accepted H601 receipt.

`vectors` uses real providers on public test vectors, not mined blocks. It
compares the serial drivers and the production parallel VM callbacks/prefix
reducers, not pool scheduling or publication. `retained` checks a previous
acceptance run without executing providers or treating it as fresh coverage.
"""
import argparse
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from bonsai_session import Session
from nu8_acceptance_exact import exact
from nu8_acceptance_scripts import check_scripts
from nu8_resource_counts import signing_sites
from nu8_resource_script import LEGACY_SOURCE, frames as legacy_frames
from observations import canonical_hash
from review_transport import digest, require
from v7_digest_json import encoded, load, loads
import v7_legacy_provider
import v7_legacy_qualification
import v7_legacy_reference
import v7_pq_cases
import v7_pq_observations as pq_obs
import v7_pq_reference

ROOT = Path(__file__).resolve().parents[1]
# In both lanes, the request after a refusal uses the same long-lived probe.
LEGACY = ('legacy-multisig-later-key', 'legacy-arbitrary-dummy', 'legacy-untried-operand',
          'legacy-untried-nonder', 'legacy-skipped-data', 'legacy-empty-signature',
          'legacy-late-failure', 'legacy-retry')
PQ = ('pq-dead-charged', 'pq-skipped-nonminimal', 'pq-if-63-invalid', 'pq-if-63-one',
      'pq-invalid-not', 'pq-empty-checksig', 'pq-late-refusal', 'pq-signed-repeated',
      'pq-signed-two-pq')
H601 = 'expired-09-h601'
H601_SOURCE = 'f6f2124ecd4e811599414650685cef2cdce518b0bf8ad5f24034bfba4eba19cc'


def pq_requests():
    # Build just the selected original vectors with the existing factories.
    # The per-case pins below disallow changing their bytes or signing data.
    make, push, signed = v7_pq_cases.make, v7_pq_cases.push, v7_pq_cases.signed_request
    fixtures = load(v7_pq_cases.FIXTURES)['cases']
    repeated = fixtures['repeated']
    key = bytes.fromhex(repeated['key'])
    sig, = map(bytes.fromhex, repeated['signatures'])
    changed = bytes([sig[0] ^ 1]) + sig[1:]
    two = fixtures['two-pq']
    checksig_not = push(b'K' * 40) + b'\xba\x91'
    return {
        'pq-dead-charged': make(b'\x75\x00\x63\xba\xbb\xbc\x68\x51', [bytes(7812)]),
        'pq-skipped-nonminimal': make(b'\x00\x63\x01\x01\x68\x51'),
        'pq-if-63-invalid': make(b'\x63\x68\x51', [b'\x02']),
        'pq-if-63-one': make(b'\x63\x68\x51', [b'\x01']),
        'pq-invalid-not': make(checksig_not, [bytes(7812)]),
        'pq-empty-checksig': make(checksig_not, [b'']),
        'pq-late-refusal': signed('repeated', key, [sig, changed]),
        'pq-signed-repeated': signed('repeated', key, [sig, sig]),
        'pq-signed-two-pq': signed('two-pq', bytes.fromhex(two['key']), list(map(bytes.fromhex, two['signatures']))),
    }


def vectors(legacy_requests):
    exact(digest(legacy_requests), LEGACY_SOURCE, 'original legacy corpus')
    originals = {q['id']: q for q in legacy_frames(legacy_requests)}
    labels = load(ROOT / 'fixtures/v7-legacy/controls.json')['cases']
    families = {r['id']: r['family'] for r in labels}
    legacy = [(i, families[i], originals[i]) for i in LEGACY]
    pins = {r['id']: r for r in load(ROOT / pq_obs.CONTROLS)['cases']}
    sources = pq_requests()
    exact(set(sources), set(PQ), 'PQ case inventory')
    pq = [(i, pins[i]['family'], dict(sources[i], id=i)) for i in PQ]
    expected = ([v7_legacy_reference.expected(q) for _, _, q in legacy],
                [v7_pq_reference.expected(q) for _, _, q in pq])
    for (i, family, q), reply in zip(pq, expected[1], strict=True):
        exact(dict(id=i, family=family, request=canonical_hash(q), response=canonical_hash(reply)),
              pins[i], i + ': original request and expected response')
    return ((legacy, expected[0]), (pq, expected[1]))


def records(response):
    return response.get('coverage', response.get('attempts', []))


def result_shapes(responses):
    """Explicit required reachability; the independent oracles check all fields."""
    def single(i):
        r, = records(responses[i])
        return r

    def legacy_trials(r):
        return [[e['signatureIndex'], e['keyIndex'], e['result']]
                for e in r['events'] if e['kind'] == 'verify']

    for i in LEGACY[:2]:
        exact(legacy_trials(single(i)), [[0, 0, False], [0, 1, True]], i + ': ordered false then true')
    r = single('legacy-untried-operand')
    exact([r['outcome'], r['events']], ['hashType', []], 'multisig operand suffix is a local precheck')
    r = single('legacy-untried-nonder')
    exact([r['outcome'], legacy_trials(r)], ['ok', [[0, 0, False]]], 'no request for unreached multisig operand')
    exact(single('legacy-skipped-data')['events'], [], 'legacy conditional must skip the CHECKSIG')
    r = single('legacy-empty-signature')
    exact([(e['kind'], e['operand']) for e in r['events']], [('attempt', '')], 'legacy empty signature is local only')
    for i, answers in [('legacy-late-failure', [True, False]), ('legacy-retry', [True, True])]:
        sites = records(responses[i])
        exact([r['index'] for r in sites], [0, 1], i + ': input order')
        exact([legacy_trials(r) for r in sites], [[[0, 0, x]] for x in answers], i + ': site verdicts')
        require(sites[0]['message'] != sites[1]['message'], i + ': distinct per-input messages')

    r = single('pq-dead-charged')
    exact([r['static'], r['sigops'], r['budget'], r['dynamic'], r['events']], [3, 1, 1, 0, []],
          'PQ budget and static sigops are not dynamic requests')
    for i in ('pq-skipped-nonminimal', 'pq-if-63-one', 'pq-empty-checksig'):
        exact([single(i)['outcome'], single(i)['events']], ['ok', []], i + ': no native call')
    exact(single('pq-if-63-invalid')['failure'], dict(phase='instruction', reason='conditional', pc=0),
          'PQ invalid IF operand fails at IF')
    r = single('pq-invalid-not')
    exact(r['body'], single('pq-empty-checksig')['body'], 'PQ empty/nonempty use the same body')
    exact(r['failure'], dict(phase='instruction', reason='verify', pc=41), 'PQ refusal stops before OP_NOT')
    e, = r['events']
    exact([e['operation'], e['accepted'], len(bytes.fromhex(e['signature']))], ['verify', False, 7812],
          'PQ nonempty false reply consumed once')
    for i, answers in [('pq-late-refusal', [True, False]), ('pq-signed-repeated', [True, True])]:
        exact([(e['pc'], e['accepted']) for e in single(i)['events']], list(zip((41, 83), answers)),
              i + ': second continuation')
    sites = records(responses['pq-signed-two-pq'])
    exact([r['index'] for r in sites], [0, 1], 'both PQ inputs reached')
    require(sites[0]['message'] != sites[1]['message'], 'distinct PQ per-input messages')


def compare(rows, expected, actual, wanted, exchanges):
    ids = [i for i, _, _ in rows]
    exact([r['id'] for r in actual], ids, 'VM response inventory or order')
    for i, seen, want in zip(ids, actual, expected, strict=True):
        exact(seen, want, i + ': original-source proposal, result and reached events')
    exact(len(exchanges), len(wanted), 'native exchange inventory')
    for i, (seen, want) in enumerate(zip(exchanges, wanted, strict=True)):
        exact(seen, want, f'native exchange {i}: operands, scope, message and reply')


def reject(action, expected):
    try:
        action()
    except ValueError as exc:
        exact(str(exc), expected, 'wrong control refusal')
    else:
        raise ValueError('control survived: ' + expected)


def run_vectors(legacy_requests, legacy_native, pq_native, out):
    datasets = vectors(legacy_requests)
    out.mkdir(parents=True, exist_ok=False)
    lock_path = ROOT / pq_obs.LOCK
    binary, lock = digest(pq_native), digest(lock_path)
    identities = {'legacyNative': digest(legacy_native), 'legacyRequests': LEGACY_SOURCE,
                  'pqNative': binary, 'pqLock': lock,
                  'scope': 'public vectors, real providers, component callbacks (no pool or publication)'}
    result = {}
    with TemporaryDirectory(prefix='nu8-parallel-scripts-') as tmp:
        for lane in ('serial', 'parallel'):
            responses = {}
            for family, (rows, expected) in zip(('legacy', 'pq'), datasets, strict=True):
                tag = f'{lane}-{family}'
                requests = [encoded(q) for _, _, q in rows]
                (out / (tag + '.requests.jsonl')).write_bytes(b''.join(requests))
                (out / (tag + '.expected.jsonl')).write_bytes(pq_obs.frames(expected))
                legacy_path = legacy_native
                if family == 'legacy':
                    trace = out / (tag + '.native.jsonl')
                    trace.touch()
                    proxy = Path(tmp) / 'legacy-provider'
                    env = dict(NATIVE=str(legacy_native), EXCHANGES=str(trace), FAULT='healthy')
                    proxy.write_text('#!/usr/bin/env python3\nimport os\nos.environ.update(' + repr(env) + ')\n'
                                     + v7_legacy_provider.PROXY)
                    proxy.chmod(0o700)
                    legacy_path = proxy
                command = ['.lake/build/bin/nu8_parallel_scripts', lane, family, legacy_path, pq_native,
                           binary, lock, lock_path]
                with Session(command, cwd=ROOT / 'lean', timeout=60, step_timeout=15,
                             stdout_path=out / (tag + '.stdout.jsonl'),
                             stderr_path=out / (tag + '.stderr')) as worker:
                    actual = [worker.exchange(q) for q in requests]
                    stderr = worker.finish()
                if family == 'legacy':
                    require(not stderr, tag + ': unexpected diagnostics')
                    wanted = [dict(request=q, genuine=r, sent=r) for q, r in
                              v7_legacy_qualification.primitive_records(rows, expected)]
                    exchanges = v7_legacy_provider.read_jsonl(trace)
                else:
                    wanted = pq_obs.exchanges(rows, expected, binary, lock)
                    exchanges = [loads(line) for line in stderr.splitlines()]
                compare(rows, expected, actual, wanted, exchanges)
                # Run through the same successful comparator, not a bespoke predicate.
                reject(lambda: compare(rows, expected, actual, wanted, exchanges[1:]), 'native exchange inventory')
                if family == 'legacy':
                    altered = deepcopy(actual)
                    events = altered[0]['coverage'][0]['events']
                    false_trial = next(i for i, e in enumerate(events)
                                       if e['kind'] == 'verify' and e['result'] is False)
                    events.pop(false_trial)
                    reject(lambda: compare(rows, expected, altered, wanted, exchanges),
                           LEGACY[0] + ': original-source proposal, result and reached events')
                else:
                    altered = deepcopy(exchanges)
                    previous, last = altered[-2:]
                    last['request']['message'] = previous['request']['message']
                    reject(lambda: compare(rows, expected, actual, wanted, altered),
                           f'native exchange {len(altered) - 1}: operands, scope, message and reply')
                responses.update((r['id'], r) for r in actual)
                result[tag] = dict(cases=len(actual), nativeExchanges=len(exchanges))
            result_shapes(responses)
    report = dict(identities, **result)
    (out / 'report.json').write_bytes(encoded(report))
    return report


def retained(campaign):
    manifest = load(campaign / 'expired.run.json')
    exact(manifest['exit'], 0, 'retained run exit')

    def read_exchange(name):
        path = campaign / (name + '.json')
        request = load(campaign / (name + '.request.json'))
        exact(manifest['records'][name], dict(request=canonical_hash(request), response=digest(path)),
              name + ': retained request/reply seal')
        result = load(path)
        exact(result['status'], 'ok', name + ': retained acceptance')
        return request, result

    _, before = read_exchange('expired-07-h600')
    request, after = read_exchange(H601)
    frame, = request['blocks']
    attempt, = after['attempts']
    raw = bytes.fromhex(frame['sourceHex'])
    exact([attempt['scope']['fingerprint'], sha256(raw).hexdigest()], [H601_SOURCE] * 2,
          'retained H601 original source')
    parent = before['observed']
    tip = parent['historical']['snapshot'][0]['state']['tip']
    exact([raw[4:36][::-1].hex(), attempt['parent'], after['session']], [tip, tip, before['session']],
          'retained predecessor association')
    # The existing reader reconstructs all sites and signing uses from the
    # original bytes and independently resolved predecessor coins.
    _, occurrences, frames, *_ = signing_sites(raw, attempt, after['session'], parent['entries'])
    rows = attempt['resolution']['rows']

    def check(receipt):
        check_scripts('h601', 'h601', receipt, occurrences, frames, rows)

    check(attempt)
    signed, uncalled = attempt['transparent']['legacy']
    exact([(r['occurrence'], r['index']) for r in (signed, uncalled)], [(1, 0), (3, 0)], 'original H601 sites')
    exact([e['digest'] for e in signed['events'] if e['kind'] == 'verify'], [signed['message']], 'reached message')
    exact(uncalled['events'], [], 'zero-call site must still carry its message')
    require(signed['message'] != uncalled['message'], 'distinct original H601 messages')
    omitted = deepcopy(attempt)
    omitted['transparent']['legacy'].pop(1)
    reject(lambda: check(omitted), 'h601 legacy trace')
    substituted = deepcopy(attempt)
    substituted['transparent']['legacy'][1]['message'] = signed['message']
    reject(lambda: check(substituted), 'h601 legacy trace')
    return {'scope': 'retained original accepted block; no fresh worker evidence', 'sourceSha256': H601_SOURCE,
            'messages': [[r['occurrence'], r['index'], r['message']] for r in (signed, uncalled)],
            'controls': ['omitted zero-call site', 'substituted per-site message']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    witness = modes.add_parser('retained', help='check the existing accepted H601 campaign receipt')
    witness.add_argument('campaign', type=Path)
    runtime = modes.add_parser('vectors', help='run both VM lanes over the public vectors')
    for name in ('legacy-requests', 'legacy-native', 'pq-native', 'out'):
        runtime.add_argument('--' + name, type=lambda s: Path(s).resolve(), required=True)
    args = parser.parse_args()
    result = (retained(args.campaign) if args.mode == 'retained' else
              run_vectors(args.legacy_requests, args.legacy_native, args.pq_native, args.out))
    print(encoded(result).decode().rstrip())


if __name__ == '__main__':
    main()
