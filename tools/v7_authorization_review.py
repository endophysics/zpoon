"""Read a shielded campaign as data from a separately trusted matching checkout."""
import argparse
from collections import Counter
from pathlib import Path
import re
import shutil
import tempfile

import integrity
from mutation_module_closure import Closure
from observations import canonical_hash, sha256
import review_transport as transport
from review_transport import require
import v7_authorization_qualification as q
import v7_authorization_mutations as lean
import v7_authorization_source as source
from v7_digest_json import encoded, equal, load, loads
import v7_native_mutations as native
from v7_action_observer import RECOVERY

MANIFEST = 'shielded-delivery.json'


def lines(path):
    return [loads(row) for row in path.read_bytes().splitlines()]


def replay(root, gate):
    fixtures = iter(lines(gate / 'fixtures.jsonl'))
    def fixture(name, messages):
        item = next(fixtures, None)
        require(item and equal(item['request'], dict(fixture=name, messages=messages)), 'different signing request')
        return item['result']
    rows = q.corpus.cases(fixture)
    require(next(fixtures, None) is None, 'surplus signing fixture')
    rows.extend(list(q.raw_controls(rows)))
    require(equal(q.controls(root, rows), load(root / q.CONTROLS)), 'unreviewed fixture set')
    targets = [q.expectation(r) for r in rows]
    q.compare([r['request'] for r in rows], lines(gate / 'requests.jsonl'))
    q.compare(targets, lines(gate / 'expected.jsonl'))
    observed = lines(gate / 'observed.jsonl')
    q.compare(targets, observed)
    controls = [dict(id=r['id'], family=r['classification'], outcome=t.get('error', 'shielded-coverage'))
                for r, t in zip(rows, targets, strict=True)]
    controls.append(q.evidence.index_control(root, gate, False))
    controls.extend(q.challenge(gate, targets, observed, False))
    controls.extend(q.evidence.operational(root, gate, rows, targets, False))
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


def mutations(root, gate, rows, targets, tools):
    cases = {r['id']: r for r in rows}
    expected = {r['id']: r for r in targets}
    directory = gate / 'lean-mutations'
    closure = Closure(root, lean.ROOTS, None)
    closure.verify_retained(directory / 'pristine', closure.order, compiler=tools['lean'], sysroot=tools['sysroot'])
    lean.scheme_experiment(closure, directory, tools)
    for name, edits, witness, preserved, fault in lean.FAULTS:
        dst = directory / name
        changes = {}
        for module, old, new in edits:
            path = Path(closure.relative(module))
            text = (root / 'lean' / path).read_text()
            require(text.count(old) == 1, 'ambiguous retained change: ' + name)
            changes[module] = text.replace(old, new)
            require(changes[module] == (dst / path.name).read_text(), 'wrong retained source: ' + name)
        affected = closure.affected(changes, [lean.PROBE])
        require(affected[-1] == lean.PROBE, 'missing mutation consumer')
        closure.verify_retained(dst / 'modules', affected[:-1], changes, tools['lean'], tools['sysroot'], lean.PROBE)
        result = load(dst / 'execution.json')
        single = expected[witness]
        baseline = [q.corrupted(single, fault) if fault else single, expected[preserved]]
        checked = lean.record(name, edits, witness, preserved, fault, affected, baseline, result['fresh'],
                              result['mutant'], result['providerInputs'])
        require(equal(lines(dst / 'requests.jsonl'), [cases[x]['request'] for x in (witness, preserved)]) and
                equal(result, checked), 'changed mutation experiment: ' + name)
    native.verify(root, gate / 'native-mutations', targets)


def check(root, gate):
    selected = q.selection(root)
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    campaign = load(gate / 'campaign.json')
    sources = q.review.sources(root, root / 'vendor/zebra')
    require(campaign['sourceSha256'] == canonical_hash(sources) and campaign['contractDigest'] == contract['digest']
            and equal(campaign['authorities'], q.authorities(root))
            and sha256(gate / 'audit.stdout') == q.AUDIT_SHA256
            and campaign['lockSha256'] == sha256(root / q.CRATE / 'Cargo.lock')
            and campaign['profileSha256'] == sha256(root / 'profiles/configured-regtest-nu7.json')
            and campaign['zipRevision'] == q.review.PIN and equal(campaign['zebra'], load(root / 'requirements/vendor-zebra.json'))
            and dict(sources)['vendor/zebra'] == campaign['zebra']['contentSha256'], 'different authorization inputs')
    claims = [c for c in contract['claims'] if c['rule'] == 'rule:transaction:experimental-' + q.GATE]
    require(claims and equal(load(gate / 'claims.json'), claims), 'different contract claims')
    rows, targets, results = replay(root, gate)
    require(load(gate / 'sdk/summary.json')['identities']['sharedRecoverySha256'] ==
            sha256(root / 'crates' / RECOVERY), 'wrong SDK recovery source')
    results.extend(matrices(gate / 'sdk', targets, campaign))
    mutations(root, gate, rows, targets, campaign['tools'])
    results.append(lean.SCHEME_CASE)
    results.extend(dict(family='mutation', id=f['fault'], outcome=f['kind']) for f in q.inventory())
    families = dict(Counter(c['family'] for c in results))
    require(set(families) == set(selected['required_families']), 'missing family')
    receipt = dict(schemaVersion=1, gate=q.GATE, status='passed', families=families, executions=len(results),
                   cases=q.evidence.link(gate, root / q.CONTROLS, results, False), artifacts=q.artifacts(gate), failure=None)
    require(equal(load(gate / 'receipt.json'), receipt), 'changed receipt or artifact inventory')
    return dict(schema=2, contractDigest=contract['digest'], sourceSha256=canonical_hash(sources),
                receiptSha256=sha256(gate / 'receipt.json'), families=families)


def reports(path, selected, root):
    names = transport.archive_files(path)
    required = {'HANDOFF.md', 'statements.txt', 'pure.log', 'checks.json', 'consumers.log'}
    require(required <= names, 'missing handoff, statements or integrity reports')
    handoff = (path / 'HANDOFF.md').read_text()
    require(all(text in handoff for text in (selected['revision'], selected['contractDigest'], selected['sourceSha256'],
            '## Proved', '## Executed', '## Adversarially challenged', '## Conditional and deferred')),
            'handoff does not cover this source and contract')
    require('integrity contract ' + selected['contractDigest'] + ' (external expectation checked)' in
            (path / 'pure.log').read_text(), 'missing independently selected all-target check')
    checks = load(path / 'checks.json')
    require(all(checks.get(name, {}).get('exit') == 0 and checks[name]['argv'] for name in
                ('configuration', 'docs', 'pure', 'consumers', 'statements')), 'incomplete check transcript')
    statements = (path / 'statements.txt').read_text()
    require(all(x in statements for x in ('Authorization.Bound', 'SaplingAdapter', 'ActionRepresentation',
            'ActionReceiptMeaning', 'ActionVerifierMeaning', 'SaplingExtractionLaws', 'ActionExtraction',
            'Planned.message_at', 'Planned.accounting', 'Planned.actions', 'Planned.sapling',
            'ActionAlgorithms.callMeaning', 'ActionRawVerified', 'ActionSemanticAlgorithms',
            'ActionVerified.actionAt', 'ActionExtraction.bindingSignature', 'sem.bindingSignature',
            'sem.spendSignature', 'raw.bindingSignature', 'raw.spendSignature')),
            'incomplete expanded proof chain')
    for gate in ('catalog-integrity', 'lean-integrity', 'v7-digests', 'typed-coins'):
        receipt = load(path / gate / 'receipt.json')
        require(receipt['gate'] == gate and receipt['status'] == 'passed' and receipt['executions'] > 0,
                'missing required regression: ' + gate)
        for item in receipt['artifacts']:
            name = Path(item['path'])
            if gate in ('lean-integrity', 'catalog-integrity'):
                name = Path(name.name)
            member = path / gate / transport.relative(str(name))
            require(equal(q.review.content(member), {key: item[key] for key in ('sha256', 'bytes')}),
                    'changed regression artifact: ' + str(name))
        if gate in ('v7-digests', 'typed-coins'):
            campaign = load(path / gate / 'campaign.json')
            require(campaign['contractDigest'] == selected['contractDigest'] and
                    campaign['sourceSha256'] == selected['sourceSha256'], 'regression on different source: ' + gate)
            from v7_digest_preservation import verify
            require(verify(root, path / gate / 'preservation')['complete-nu8-refused'] == 'passed',
                    'missing full-validator refusal')
    return {name: q.review.content(path / name) for name in sorted(names)}


def delivery_manifest(destination):
    saved = load(destination / MANIFEST)
    require({p.name for p in destination.iterdir()} == {'gate', 'reports', MANIFEST} and
            saved.get('schema') == 2 and 'source' in saved and re.fullmatch('[a-f0-9]{40}', saved['revision']),
            'a gate alone is not a review delivery')
    return saved


def verify(archive, sources, digest, extract=None):
    with tempfile.TemporaryDirectory() as work:
        destination = Path(work).resolve() / 'issued'
        transport.unpack(archive, destination, MANIFEST, digest)
        saved = delivery_manifest(destination)
        root = source.unpack(sources, destination / 'project', saved)
        checked = dict(check(root, destination / 'gate'), revision=saved['revision'], source=saved['source'])
        checked['reports'] = reports(destination / 'reports', checked, root)
        require(equal(checked, saved), 'wrong delivery')
        if extract is not None:
            require(not extract.exists() and not extract.is_symlink(), 'use a fresh source directory')
            shutil.move(root, extract)
        return {k: v for k, v in checked.items() if k != 'reports'}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    modes = cli.add_subparsers(dest='operation', required=True)
    make = modes.add_parser('export')
    make.add_argument('--revision', required=True)
    make.add_argument('--gate', required=True, type=Path)
    make.add_argument('--reports', required=True, type=Path)
    read = modes.add_parser('verify')
    read.add_argument('--manifest-sha256', required=True)
    read.add_argument('--extract-source', type=Path)
    for parser in (make, read):
        parser.add_argument('--archive', type=Path, required=True)
        parser.add_argument('--source-archive', type=Path, required=True)
    args = cli.parse_args()
    archive = args.archive.parent.resolve(strict=True) / args.archive.name
    sources = args.source_archive.parent.resolve(strict=True) / args.source_archive.name
    if args.operation == 'export':
        gate, report = args.gate.resolve(strict=True), args.reports.resolve(strict=True)
        require(all(not p.is_relative_to(q.ROOT) for p in (gate, report, sources, archive)), 'use external outputs')
        manifest = dict(check(q.ROOT, gate), revision=args.revision)
        manifest['reports'] = reports(report, manifest, q.ROOT)
        manifest['source'] = source.export(q.ROOT, sources, args.revision, manifest['sourceSha256'])
        files = {'gate/' + name: gate / name for name in transport.archive_files(gate)}
        files.update({'reports/' + name: report / name for name in manifest['reports']})
        digest = transport.pack(archive, files, MANIFEST, encoded(manifest))
        verify(archive, sources, digest)
        print(digest)
    else:
        print(encoded(verify(archive, sources, args.manifest_sha256, args.extract_source)).decode(), end='')


if __name__ == '__main__':
    main()
