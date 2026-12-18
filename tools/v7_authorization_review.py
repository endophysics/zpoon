"""Read a shielded campaign as data from a separately trusted matching checkout."""
import argparse
from collections import Counter
from pathlib import Path
import re
import tempfile

import integrity
from mutation_module_closure import Closure
from observations import canonical_hash, sha256
import review_transport as transport
from review_transport import require
import v7_authorization_qualification as q
import v7_authorization_mutations as lean
from v7_digest_json import encoded, equal, load, loads
import v7_native_mutations as native

MANIFEST = 'shielded-delivery.json'


def lines(path):
    return [loads(row) for row in path.read_bytes().splitlines()]


def replay(gate):
    fixtures = iter(lines(gate / 'fixtures.jsonl'))
    def fixture(name, messages):
        item = next(fixtures, None)
        require(item and equal(item['request'], dict(fixture=name, messages=messages)), 'different signing request')
        return item['result']
    rows = q.corpus.cases(fixture)
    require(next(fixtures, None) is None, 'surplus signing fixture')
    rows.extend(list(q.raw_controls(rows)))
    require(equal(q.controls(rows), load(q.ROOT / q.CONTROLS)), 'unreviewed fixture set')
    targets = [q.expectation(r) for r in rows]
    q.compare([r['request'] for r in rows], lines(gate / 'requests.jsonl'))
    q.compare(targets, lines(gate / 'expected.jsonl'))
    observed = lines(gate / 'observed.jsonl')
    q.compare(targets, observed)
    controls = [dict(id=r['id'], family=r['classification'], outcome=t.get('error', 'shielded-coverage'))
                for r, t in zip(rows, targets, strict=True)]
    controls.append(dict(family='model-only', id='le16-65535-65536', outcome='checked'))
    controls.extend(q.challenge(targets, observed))
    healthy = next(t for t in targets if t['id'] == 'three-pool')
    for fault in q.faults.FAULTS:
        target = q.corrupted(healthy, fault)
        require(equal(load(gate / 'receipts' / (fault + '.json')), target), 'different fault: ' + fault)
        controls.append(dict(family='receipts', id=fault, outcome=target['error']))
    return rows, targets, controls


def matrices(sdk, targets, campaign):
    jobs = [(t['id'], e) for t in targets for e in t['native'] if e['request']['pool'] != 'sapling']
    expected = [r for _, r in jobs]
    for name in ('native-output', 'instrumented-output'):
        require(equal(expected, load(sdk / (name + '.json'))), 'wrong SDK verification trace')
    rows = [dict(id=case, ordinal=e['request']['scope']['ordinal'], pool=e['request']['pool'],
                 instances=e['calls'][0]['args']['instances']) for case, e in jobs]
    summary = load(sdk / 'summary.json')
    ids = summary['identities']
    require(equal(rows, load(sdk / 'observed-matrices.json')) and summary['cases'] == campaign['matrices'] == len(rows)
            and ids['nativeSha256'] == campaign['nativeSha256']
            and ids['originalCircuitSha256'] == campaign['keys']['PostNu6_3']['constructorSha256']
            and ids['originalLockSha256'] == campaign['lockSha256'] == sha256(sdk / 'original-Cargo.lock')
            and ids['instrumentedLockSha256'] == sha256(sdk / 'instrumented-Cargo.lock')
            and ids['instrumentationPatchSha256'] == sha256(sdk / 'orchard-instance-observer.patch'),
            'wrong consumed matrix or observer identity')
    return [dict(family='consumed-matrix', id=f"{r['id']}-{r['ordinal']}-{r['pool']}", outcome='exact') for r in rows]


def mutations(gate, rows, targets, tools):
    cases = {r['id']: r for r in rows}
    expected = {r['id']: r for r in targets}
    directory = gate / 'lean-mutations'
    closure = Closure(q.ROOT, [lean.PROBE], None)
    closure.verify_retained(directory / 'pristine', closure.order, compiler=tools['lean'], sysroot=tools['sysroot'])
    for name, edits, witness, preserved, fault in lean.FAULTS:
        dst = directory / name
        changes = {}
        for module, old, new in edits:
            path = Path(closure.relative(module))
            text = (q.ROOT / 'lean' / path).read_text()
            require(text.count(old) == 1, 'ambiguous retained change: ' + name)
            changes[module] = text.replace(old, new)
            require(changes[module] == (dst / path.name).read_text(), 'wrong retained source: ' + name)
        affected = closure.affected(changes, [lean.PROBE])
        require(affected[-1] == lean.PROBE, 'missing mutation consumer')
        closure.verify_retained(dst / 'modules', affected[:-1], changes, tools['lean'], tools['sysroot'], lean.PROBE)
        result = load(dst / 'execution.json')
        single = expected[witness]
        baseline = [q.corrupted(single, fault) if fault else single, expected[preserved]]
        require(equal(lines(dst / 'requests.jsonl'), [cases[x]['request'] for x in (witness, preserved)]) and
                equal(result['baseline'], baseline) and equal(result['fresh'], baseline) and
                equal(result['edits'], edits) and result['fault'] == fault and result['witness'] == witness and
                result['preserved'] == preserved, 'changed baseline: ' + name)
        lean.challenge(name, baseline, result['mutant'])
    index = []
    for name, witness, preserved in native.FAULTS:
        path = name + '.json'
        data = load(gate / 'native-mutations' / path)
        for key, case in (('witnessTrace', witness), ('preservedTrace', preserved)):
            original, = expected[case]['native']
            trace = data[key]
            require(equal(trace['expected'], original) and equal(trace['production'], original),
                    'changed production call: ' + case)
            if key == 'preservedTrace':
                require(equal(trace['mutant'], original), 'wrong preserved native control')
        trace = data['witnessTrace']
        stage = native._kill(name, trace['production'], trace['mutant'])
        require(equal(data['stage'], stage) and data['id'] == name and data['witness'] == witness and
                data['preserved'] == preserved, 'different mutant stage')
        index.append(dict(id=name, witness=witness, preserved=preserved, stage=stage, evidence=path))
    require(equal(index, load(gate / 'native-mutations/index.json')), 'wrong native mutations')


def check(gate):
    selected = q.selection(q.ROOT)
    contract = integrity.read_contract(q.ROOT / 'requirements/current-contract.json')
    campaign = load(gate / 'campaign.json')
    sources = q.review.sources(q.ROOT, q.ROOT / 'vendor/zebra')
    require(campaign['sourceSha256'] == canonical_hash(sources) and campaign['contractDigest'] == contract['digest']
            and equal(campaign['authorities'], q.authorities(q.ROOT))
            and sha256(gate / 'audit.stdout') == q.AUDIT_SHA256
            and campaign['lockSha256'] == sha256(q.ROOT / q.CRATE / 'Cargo.lock')
            and campaign['profileSha256'] == sha256(q.ROOT / 'profiles/configured-regtest-nu7.json')
            and campaign['zipRevision'] == q.review.PIN and equal(campaign['zebra'], load(q.ROOT / 'requirements/vendor-zebra.json'))
            and dict(sources)['vendor/zebra'] == campaign['zebra']['contentSha256'], 'different authorization inputs')
    claims = [c for c in contract['claims'] if c['rule'] == 'rule:transaction:experimental-' + q.GATE]
    require(claims and equal(load(gate / 'claims.json'), claims), 'different contract claims')
    rows, targets, results = replay(gate)
    results.extend(matrices(gate / 'sdk', targets, campaign))
    mutations(gate, rows, targets, campaign['tools'])
    results.extend(dict(family='mutation', id=f['fault'], outcome=f['kind']) for f in q.inventory())
    families = dict(Counter(c['family'] for c in results))
    require(set(families) == set(selected['required_families']), 'missing family')
    receipt = dict(schemaVersion=1, gate=q.GATE, status='passed', families=families, executions=len(results),
                   cases=results, artifacts=q.artifacts(gate), failure=None)
    require(equal(load(gate / 'receipt.json'), receipt), 'changed receipt or artifact inventory')
    return dict(schema=1, contractDigest=contract['digest'], sourceSha256=canonical_hash(sources),
                receiptSha256=sha256(gate / 'receipt.json'), families=families)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_subparsers(dest='operation', required=True)
    make = modes.add_parser('export')
    make.add_argument('--revision', required=True)
    make.add_argument('--gate', required=True, type=Path)
    verify = modes.add_parser('verify')
    verify.add_argument('--manifest-sha256', required=True)
    for parser in (make, verify): parser.add_argument('--archive', type=Path, required=True)
    args = cli.parse_args()
    if args.operation == 'export':
        root = args.gate.resolve(strict=True)
        require(re.fullmatch('[a-f0-9]{40}', args.revision), 'full source revision required')
        manifest = dict(check(root), revision=args.revision)
        files = {'gate/' + name: root / name for name in transport.archive_files(root)}
        print(transport.pack(args.archive, files, MANIFEST, encoded(manifest)))
    else:
        with tempfile.TemporaryDirectory() as work:
            destination = Path(work).resolve() / 'issued'
            transport.unpack(args.archive, destination, MANIFEST, args.manifest_sha256)
            saved = load(destination / MANIFEST)
            require({p.name for p in destination.iterdir()} == {'gate', MANIFEST} and
                    re.fullmatch('[a-f0-9]{40}', saved['revision']) and
                    equal(saved, dict(check(destination / 'gate'), revision=saved['revision'])), 'wrong delivery')
            print(encoded(saved).decode(), end='')


if __name__ == '__main__':
    main()
