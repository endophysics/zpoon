"""Exercise both V7 components on the same batch. This is not a block validator."""
from copy import deepcopy
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import v7_authorization_qualification as shielded
import v7_legacy_qualification as legacy
from observations import sha256, source_closure
from review_transport import require
from v7_digest_json import encoded, equal, load, loads

corpus = shielded.corpus
POOLS = {2: 'sapling', 3: 'orchard', 4: 'ironwood'}


def cases(fixture):
    q = corpus._base()
    coin = corpus.tc._coin(9, 20)
    coin['script'] = (legacy.corpus.push(legacy.reference.public_key('a')) + b'\xac').hex()
    pq = corpus.tc._coin(12, 10, kind='pq', created=499, version=7)
    q['entries'] = [corpus.tc._entry(c) for c in (coin, pq)]
    unsigned = {typ: fixture(name, []) for typ, name in POOLS.items()}
    corpus.tc._add(q, corpus._envelope(unsigned, coin, pq))
    message, = legacy.corpus._messages(q)
    signed = {}
    for (typ, name), plan in zip(POOLS.items(), corpus.ref.inventory(q, 1), strict=True):
        messages = [c['args']['message'] for c in plan['calls'] if c['args']['kind'] == 'signature']
        signed[typ] = fixture(name, messages)
        require(plan['pool'] == name and signed[typ]['effect'] == unsigned[typ]['effect'] and
                signed[typ]['balance'] == unsigned[typ]['balance'], 'fixture changed effects: ' + name)
    source = corpus._envelope(signed, coin, pq)
    budgets = {k: q['budget'] for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    envelope = corpus.wire.observe({**source, 'op': 'exact', 'queries': [], 'budget': budgets})['value']
    require(envelope['auths'][0][:2] == ['0', '0'], 'missing transparent authorization')
    for ident in ('legacy-refusal', 'ironwood-refusal', 'healthy-retry'):
        row = deepcopy(q)
        row['id'] = ident
        # Querying just one Action must not suppress any authorization work.
        row['transactions'][1]['selection'] = {'type': 3, 'variant': 0, 'kind': 'action', 'index': 0}
        signature = legacy.reference.sign(message, 'b' if ident == 'legacy-refusal' else 'a')
        envelope['auths'][0][2] = (corpus.tr.record(script=legacy.corpus.push(signature)) + corpus.tr.record()).hex()
        row['transactions'][1]['source'] = corpus._source(corpus.wire.encode(envelope))
        if ident == 'ironwood-refusal':
            sig = corpus._read_pool(row, 1, 4)['signatures'][1]['signature']
            data = bytearray.fromhex(sig[2]); data[0] ^= 1
            corpus._replace(row, 1, sig, data)
        yield row


def predict(rows):
    left, right = [], []
    for row in rows:
        result = legacy.reference.expected(row)
        normal = deepcopy(row)
        for tx in normal['transactions']:
            tx['selection'] = None
        proposal = corpus.coinref.expected(normal)
        jobs = corpus.ref.inventory(row, 1)
        invalid = row['id'] == 'ironwood-refusal'
        if invalid:
            call, = (c for c in jobs[-1]['calls'] if c['role'] == 'actionSignature' and c['index'] == 1)
            call['accepted'] = False
        target = shielded.expectation(dict(request=row, id=row['id'], native=jobs, expected=proposal,
                                           classification='crypto' if invalid else 'positive'))
        require((result.get('error') == 'script' if row['id'] == 'legacy-refusal' else
                 equal(result.get('proposal'), proposal)), 'wrong legacy classification')
        record, = result.get('coverage', result.get('attempts', []))
        trial, = (event for event in record['events'] if event['kind'] == 'verify')
        require(trial['result'] is (row['id'] != 'legacy-refusal') and record['occurrence'] == 1 and
                [j['pool'] for j in jobs] == list(POOLS.values()), 'missing mixed authorization')
        left.append(result)
        right.append(target)
    require(equal(left[-1]['proposal'], right[-1]['proposal']), 'different resolver proposals')
    return left, right


def lines(path):
    return [loads(line) for line in path.read_bytes().splitlines()]


def run(output, factory, programs):
    output.mkdir()
    with subprocess.Popen([factory], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as worker, \
            (output / 'fixtures.jsonl').open('xb') as log:
        def fixture(name, messages):
            request = dict(fixture=name, messages=messages)
            worker.stdin.write(encoded(request)); worker.stdin.flush()
            result = loads(worker.stdout.readline())
            log.write(encoded(dict(request=request, result=result)))
            return result
        rows = list(cases(fixture))
        worker.stdin.close()
        require(worker.wait(timeout=30) == 0, 'factory failed')
    predict(rows)
    payload = b''.join(map(encoded, rows))
    (output / 'requests.jsonl').write_bytes(payload)
    with tempfile.TemporaryDirectory() as work:
        proxy = Path(work) / 'capture'
        proxy.write_text('#!' + sys.executable + '\n' + legacy.PROXY)
        proxy.chmod(0o700)
        env = dict(os.environ, V7_NATIVE=str(programs['historical-canopy-reference']),
                   V7_REQUESTS=str(output / 'primitive-requests.jsonl'), V7_REPLIES=str(output / 'primitive-replies.jsonl'))
        for label, probe, backend in [('legacy', 'v7_legacy_probe', proxy),
                                      ('shielded', 'v7_authorization_probe', programs['shielded-native'])]:
            result = subprocess.run([programs[probe], backend], cwd=ROOT / 'lean', input=payload, env=env,
                                    capture_output=True, timeout=180, check=True)
            require(not result.stderr, label + ': unexpected diagnostics')
            (output / (label + '.jsonl')).write_bytes(result.stdout)


def verify(output):
    records = iter(lines(output / 'fixtures.jsonl'))
    def fixture(name, messages):
        item = next(records, None)
        require(item and equal(item['request'], dict(fixture=name, messages=messages)), 'wrong signing request')
        return item['result']
    rows = list(cases(fixture))
    require(next(records, None) is None and equal(rows, lines(output / 'requests.jsonl')), 'mixed input mismatch')
    left, right = predict(rows)
    tagged = [(q['id'], 'mixed', q) for q in rows]
    legacy.compare(tagged, left, lines(output / 'legacy.jsonl'))
    legacy.check_primitives(tagged, left, lines(output / 'primitive-requests.jsonl'), lines(output / 'primitive-replies.jsonl'))
    shielded.compare(right, lines(output / 'shielded.jsonl'))
    return [{'id': q['id'], 'legacy': l.get('error', l.get('scope')), 'shielded': r.get('error', r.get('scope'))}
            for q, l, r in zip(rows, left, right, strict=True)]


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--factory', type=Path, required=True)
    cli.add_argument('--output', type=Path, required=True)
    args = cli.parse_args()
    output = args.output.resolve()
    require(not output.is_relative_to(ROOT), 'use fresh external output')
    programs = {p.name: p for p in (ROOT / legacy.review.PROBE, ROOT / shielded.PROBE, ROOT / shielded.NATIVE,
                ROOT / 'crates/offline-native/target/release/historical-canopy-reference')}
    factory = args.factory.resolve(strict=True)
    def selection():
        return dict(sourceSha256=source_closure(ROOT), contractDigest=load(ROOT / 'requirements/current-contract.json')['digest'],
                    programs={name: sha256(path) for name, path in programs.items()}, fixtureSha256=sha256(factory))
    selected = selection()
    run(output, factory, programs)
    results = verify(output)
    require(equal(selected, selection()), 'mixed evidence inputs changed')
    (output / 'component.json').write_bytes(encoded(dict(selected, cases=results)))
    print(results)
