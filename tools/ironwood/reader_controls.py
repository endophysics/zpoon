#!/usr/bin/env python3
"""Exercise retained evidence on disposable copies. Optional Lean decoding only."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode = True
from native.campaign import (ADAPTER_FAILURES, PREFIX, PROOF_CASES, campaign_records, decode, event, lines,
                             qualified_proof)
from qualify import (NATIVE_SEAL, REPORT_SCHEMA, checked_result, comparison, digest, encoded_input, require,
                     validate_matched)
from review import compare, files, inventory

ROOT = Path(__file__).resolve().parent
V7 = 'v7-h601-ironwood'
MULTI = 'h428-v6-ironwood-multi'
ONE = 'h421-ironwood-one'


def load(path):
    return json.loads(path.read_bytes())


def save(path, doc):
    path.write_text(json.dumps(doc, separators=(',', ':'), sort_keys=True) + '\n')


def boolean_tap(case, count):
    # Every submitted copy agrees. Only a check against the native schema can reject it.
    updates = {'proof': {'count': True}} if count else {
        'proof': {'items': True, 'item': False}, 'proofRead': {'item': False}}
    proof = load(case / 'proof.json')
    proof.update(updates['proof'])
    if not count:
        proof['read'].update(updates['proofRead'])
    save(case / 'proof.json', proof)
    for name, prefix in [('captured.boundary.jsonl', b''), ('captured.stderr', PREFIX)]:
        path = case / name
        records = path.read_bytes().splitlines(keepends=True)
        for i, line in enumerate(records):
            if line.startswith(prefix):
                record = json.loads(line[len(prefix):])
                if record['event'] in updates:
                    record.update(updates[record['event']])
                    records[i] = prefix + json.dumps(record).encode() + b'\n'
        path.write_bytes(b''.join(records))


def wrong_type(check, diagnostic):
    try:
        check()
    except ValueError as error:
        require(diagnostic in str(error), f'{diagnostic}: wrong gate: {error}')
    else:
        raise ValueError(f'{diagnostic}: accepted malformed evidence')


def type_controls(evidence, proofs):
    case = evidence / ONE
    events = lines((case / 'captured.boundary.jsonl').read_bytes())
    proof = event(events, 'proof')
    rows = [row for (row,) in proof['instances']]
    row, verdict, binding = comparison(case)
    report = load(proofs / 'comparisons.json')
    observed = next(r for r in report['results'] if r['name'] == ONE)

    def verify():
        qualified_proof(events, 'singletonBatch', proof['proof'], rows, accepted=True)

    def associate():
        return checked_result(row, verdict, binding, observed)

    verify()
    require(associate()['inputSha256'] == observed['inputSha256'], 'integer job identity changed')
    for label, obj, fields, check in (
        ('proof', proof, ('count', 'items', 'item', 'proofBytes', 'k', 'paramsBytes'), verify),
        ('proofRead', event(events, 'proofRead'), ('item', 'supplied', 'read', 'remaining'), verify),
        ('batchVerdict', event(events, 'batchVerdict'), ('items',), verify),
        ('source', row['source'], ('flags',), associate),
        ('boundary', row['boundary'], ('count',), associate),
    ):
        for key in fields:
            original = obj[key]
            for bad in (True, False, float(original), str(original), -1, None):
                obj[key] = bad
                wrong_type(check, f'{label}.{key}: expected a natural number')
            obj[key] = original
    # The reviewer shape probes and the numeric tests overlap. Exercise strings,
    # arrays and JSON structure separately without rejecting well-typed bad inputs.
    for obj, label, keys in (
        (row, 'comparison', ('name',)),
        (row['source'], 'source', ('pool', 'revision', 'anchor', 'proof')),
        (row['source']['actions'][0], 'source.actions', ('cv', 'nf', 'rk', 'cmx', 'epk')),
        (row['boundary'], 'boundary', ('proof', 'description', 'vkTranscript')),
    ):
        for key in keys:
            original = obj[key]
            for bad in (None, True, 0, [], {}):
                obj[key] = bad
                wrong_type(lambda: encoded_input(row), f'{label}: expected string fields')
            obj[key] = original
    for obj, field, invalid, label in (
        (row['source'], 'actions', (None, True, {}, '[]', [True], [[]]), 'source.actions'),
        (row['boundary'], 'instances', (None, True, {}, '[]', [None], [[None]], [[[False]]], [[[0]]]),
         'boundary.instances'),
    ):
        original = obj[field]
        for bad in invalid:
            obj[field] = bad
            wrong_type(lambda: encoded_input(row), label)
        obj[field] = original
    for bad in ('{"x":1,"x":2}', '{"x":{"y":1,"y":2}}'):
        wrong_type(lambda: decode(bad), 'duplicate JSON field')
    print('accepted integer job; rejected malformed counters, effects and instance arrays')

    for key, reason in (('nativeSha256', 'different native seal'), ('outcome', 'unfinished comparison'),
                        ('schema', 'report schema'), ('results', 'missing comparison results')):
        incomplete = dict(report)
        del incomplete[key]
        wrong_type(lambda: validate_matched(incomplete), reason)
    for bad in (None, True, '', '00' * 31, '00' * 33, '00' * 32 + '\n'):
        wrong_type(lambda: validate_matched(dict(report, checkerSha256=bad)), 'checkerSha256')
    wrong_type(lambda: validate_matched(dict(report, outcome='correspondence-failure')), 'unfinished comparison')
    for control in ('missing-executable', 'stopped-executable'):
        incomplete = load(proofs / 'controls' / (control + '.json'))
        require(incomplete.get('schema') == REPORT_SCHEMA and incomplete.get('nativeSha256') == NATIVE_SEAL and
                incomplete.get('outcome') == 'operational' and incomplete.get('results') == [],
                f'{control}: expected an operational report without any verdicts')
        if control == 'missing-executable':
            require('checkerSha256' not in incomplete, f'{control}: identity assigned to absent executable')
        else:
            require(re.fullmatch('[0-9a-f]{64}', incomplete.get('checkerSha256', '')),
                    f'{control}: missing executed process identity')
        wrong_type(lambda: validate_matched(incomplete), 'unfinished comparison')
    print('rejected malformed report envelopes, checker identities and incomplete operational reports')


def producer_controls(original, parent):
    derived = [*(f'{name}/proof.json' for name in PROOF_CASES),
               *(f'adapter-{name}.json' for name in ADAPTER_FAILURES)]
    for label, rejected_field in (
        ('original', None), ('Boolean count', 'proof.count'), ('Boolean invocation index', 'proof.items'),
    ):
        with tempfile.TemporaryDirectory(dir=parent) as tmp:
            evidence = Path(tmp) / 'evidence'
            shutil.copytree(original, evidence)
            if rejected_field:
                boolean_tap(evidence / ONE, rejected_field == 'proof.count')
            for name in [*derived, 'result.json']:
                (evidence / name).unlink()
            if rejected_field:
                wrong_type(lambda: campaign_records(evidence, produce=True),
                           f'{rejected_field}: expected a natural number')
                require(not (evidence / ONE / 'proof.json').exists(), f'{label}: invalid proof record published')
            else:
                campaign_records(evidence, produce=True)
                require(all(digest(evidence / name) == digest(original / name) for name in derived),
                        'producer derived records differ from the original observations')
    print('producer reproduced original derived records and refused malformed proof observations before publication')


def check_lean(checker, case, path):
    # The unsupported revision stops at Source.input, before proof verification.
    row, _, _ = comparison(case)
    row['source']['revision'] = 'FixedPostNu6_2'

    def run():
        save(path, row)
        return sp.run([checker, path], capture_output=True, text=True, timeout=30)

    valid = run()
    require(valid.returncode == 0, 'integer input did not decode at the unsupported-revision control')
    observed = checked_result(row, 'unsupported', {}, decode(valid.stdout))
    require(observed['disposition'] == 'matched', 'unexpected verdict at the unsupported-revision control')
    for section, key in [('boundary', 'count'), ('source', 'flags')]:
        original = row[section][key]
        row[section][key] = True
        bad = run()
        require(bad.returncode != 0 and not bad.stdout and key in bad.stderr,
                f'{section}.{key}: expected a Lean decoding error, got {bad.stderr[:200]}')
        row[section][key] = original
    print('Lean decoder accepted integer fields and rejected Boolean count/flags before a verdict')


def mutate(control, native, proofs):
    evidence = native / 'evidence'
    manifest = native / 'manifest.json'
    seal = load(manifest)
    results = proofs / 'comparisons.json'
    report = load(results)
    rows = report['results']
    if control in ('boolean-action-count', 'boolean-item-index'):
        boolean_tap(evidence / ONE, control == 'boolean-action-count')
    elif control == 'missing-proof-occurrence':
        path = evidence / MULTI / 'proof.json'
        tap = load(path)
        path.unlink()
        totals = seal['totals']
        totals['proofInvocations'] -= 1
        totals['acceptedOriginalOccurrences'] -= 1
        totals['verifierInputScalarCells'] -= 10 * tap['count']
        totals['suppliedProofBytes'] -= tap['proofBytes']
        totals['readProofBytes'] -= tap['read']['read']
        report['results'] = [r for r in rows if r['name'] != MULTI]
    elif control == 'unchecked-negative-emptied':
        for path in (evidence / 'h424-bad-binding').iterdir():
            path.unlink()
    elif control == 'duplicate-family':
        dest = evidence / MULTI
        shutil.rmtree(dest)
        shutil.copytree(evidence / 'h424-v6-orchard-multi', dest)
    elif control == 'retained-disagrees':
        path = evidence / V7 / 'acceptance.json'
        retained = load(path)
        retained['attempts'][0]['shielded'][0]['response']['calls'][-1]['accepted'] = False
        save(path, retained)
    elif control in ('wrong-signature-site', 'coherent-signature-veto'):
        # Alter all three replies together: agreement between workers is not site validation.
        for name in ('captured.reply.jsonl', 'unmodified.reply.jsonl', 'acceptance.json', 'proof.json'):
            path = evidence / V7 / name
            doc = load(path)
            if name == 'proof.json':
                sigs = doc['signatureCalls']
            else:
                reply = doc['attempts'][0]['shielded'][0]['response'] if name == 'acceptance.json' else doc
                sigs = reply['calls'][1:]
            if control == 'coherent-signature-veto':
                sigs[0]['accepted'] = False
            else:
                sigs[0]['args']['message'] = sigs[-1]['args']['message']
            save(path, doc)
    elif control in ('signature-false', 'signature-negative-emptied', 'release-proof-disagrees'):
        name = 'signature-only-failure' if control == 'signature-negative-emptied' else V7
        release = control == 'release-proof-disagrees'
        path = evidence / name / ('unmodified.reply.jsonl' if release else 'captured.reply.jsonl')
        doc = load(path)
        call = doc['calls'][0 if release else 1]
        call['accepted'] = not call['accepted']
        save(path, doc)
    elif control == 'checker-identity-omitted':
        del report['checkerSha256']
    elif control == 'checker-identity-malformed':
        report['checkerSha256'] = 'not-a-sha256'
    elif control == 'checker-identity-uppercase':
        report['checkerSha256'] = 'A' * 64
    elif control == 'missing-report-schema':
        del report['schema']
    elif control == 'missing-row-schema':
        del rows[0]['schema']
    elif control == 'namespaced-verdict':
        rows[0]['result'] = 'Zcash.Validation.Historical.Ironwood.Replay.Result.' + rows[0]['result']
    elif control == 'boolean-accepted-work':
        next(r for r in rows if r['name'] == ONE)['acceptedWork']['actions'] = True
    elif control == 'formal-work-omitted':
        for row in rows:
            del row['acceptedWork']
    elif control == 'formal-duplicate':
        rows[1] = rows[0]
    elif control == 'prefix-off-by-one':
        rows[0]['acceptedWork']['challengePrefixBytes'][0] += 1
    elif control == 'msm-off-by-one':
        rows[0]['acceptedWork']['finalMsmPairs'] += 1
    elif control == 'work-on-rejection':
        next(r for r in rows if r['expected'] == 'formalReject')['acceptedWork'] = rows[0]['acceptedWork']
    else:
        raise ValueError(control)
    save(results, report)
    save(proofs / 'inventory.json', files(proofs))
    return seal


def invoke(*args):
    return sp.run([sys.executable, *args], text=True, capture_output=True, timeout=60)


def rejected(control, result, reasons):
    errors = [line for line in result.stderr.splitlines() if line.startswith('ValueError:')]
    require(result.returncode != 0 and errors and any(r in errors[-1].lower() for r in reasons),
            f'{control}: survived or failed at wrong gate: {result.stderr[-600:]}')
    return errors[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('native', type=Path)
    parser.add_argument('proofs', type=Path)
    parser.add_argument('--checker', type=Path, help='optional existing ironwood_compare for decoding controls')
    args = parser.parse_args()
    native_gate = ROOT / 'native/audit.py'
    invoke(native_gate, args.native).check_returncode()
    inventory(args.proofs)
    compare(args.native, args.proofs)
    type_controls(args.native / 'evidence', args.proofs)
    cases = {
        'boolean-action-count': ('proof.count: expected a natural number',),
        'boolean-item-index': ('proof.items: expected a natural number',),
        'coherent-signature-veto': ('signature role/index',),
        'signature-false': ('response', 'signature'),
        'release-proof-disagrees': ('response', 'verdict'),
        'signature-negative-emptied': ('response', 'signature'),
        'retained-disagrees': ('response', 'retained'),
        'wrong-signature-site': ('signature', 'site'),
        'unchecked-negative-emptied': ('h424-bad-binding',),
        'missing-proof-occurrence': (MULTI,),
        'duplicate-family': (MULTI, 'historical raw block', 'original block'),
    }
    work = {
        'checker-identity-omitted': ('checkersha256',), 'checker-identity-malformed': ('checkersha256',),
        'checker-identity-uppercase': ('checkersha256',), 'boolean-accepted-work': ('acceptedwork.actions',),
        'missing-report-schema': ('report schema',), 'missing-row-schema': ('row schema',),
        'namespaced-verdict': ('invalid comparator result',),
        'formal-work-omitted': ('missing acceptedwork',), 'formal-duplicate': ('membership/order',),
        'prefix-off-by-one': ('acceptedwork.challengeprefixbytes',),
        'msm-off-by-one': ('acceptedwork.finalmsmpairs',), 'work-on-rejection': ('without acceptance',),
    }
    with tempfile.TemporaryDirectory() as tmp:
        producer_controls(args.native / 'evidence', tmp)
        native, proofs = Path(tmp) / 'native', Path(tmp) / 'proofs'
        shutil.copytree(args.native, native)
        shutil.copytree(args.proofs, proofs)
        if args.checker:
            check_lean(args.checker.resolve(), native / 'evidence' / ONE, Path(tmp) / 'decode.json')
        manifest = native / 'manifest.json'
        manifest.unlink()
        invoke(native_gate, native, '--seal').check_returncode()
        invoke(native_gate, native).check_returncode()
        print('accepted original, new seal and associated comparisons')
        for control, reasons in (cases | work).items():
            seal = mutate(control, native, proofs)
            if control in cases:
                if control in ('signature-false', 'boolean-action-count'):
                    msg = rejected(control, invoke(native_gate, native), ('changed evidence object',))
                    print('rejected fixed-seal:', msg)
                if control in ('boolean-action-count', 'boolean-item-index'):
                    wrong_type(lambda: comparison(native / 'evidence' / ONE), reasons[0])
                manifest.unlink()
                msg = rejected(control, invoke(native_gate, native, '--seal'), reasons)
                require(not manifest.exists(), 'invalid campaign published')
                # Independently re-inventory as if the submitted seal had been regenerated elsewhere.
                seal['files'] = {p.relative_to(native).as_posix(): {'sha256': digest(p), 'size': p.stat().st_size}
                                 for p in native.rglob('*') if p.is_file()}
                save(manifest, seal)
                require(msg == rejected(control, invoke(native_gate, native), reasons), 'producer/reader divergence')
                for path, identity in load(args.native / 'manifest.json')['files'].items():
                    if seal['files'].get(path) != identity:
                        shutil.copyfile(args.native / path, native / path)
                shutil.copyfile(args.native / 'manifest.json', manifest)
            else:
                inventory(proofs)
                try:
                    compare(native, proofs)
                except ValueError as error:
                    msg = str(error)
                    require(any(r in msg.lower() for r in reasons), f'{control}: wrong gate: {msg}')
                else:
                    raise ValueError(f'{control}: inconsistent results accepted')
            print('rejected resealed', control, msg)
            for name in ('comparisons.json', 'inventory.json'):
                shutil.copyfile(args.proofs / name, proofs / name)
        # The digest is run-specific metadata, not a universal executable pin.
        report = load(proofs / 'comparisons.json')
        report['checkerSha256'] = 'ab' * 32
        save(proofs / 'comparisons.json', report)
        save(proofs / 'inventory.json', files(proofs))
        inventory(proofs)
        compare(native, proofs)
        print('accepted alternate canonical checker identity as metadata only')


if __name__ == '__main__':
    main()
