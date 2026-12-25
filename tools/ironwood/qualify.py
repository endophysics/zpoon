#!/usr/bin/env python3
"""Run the Lean verifier on the separately sealed SDK inputs. Never infer acceptance from a process error."""

import argparse
import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode = True
from native.campaign import PROOF_CASES, decode, naturals, proof_numbers, read_json, reader_numbers, same_json

ROOT = Path(__file__).resolve().parent
CHECKER = ROOT.parents[1] / 'lean/.lake/build/bin/ironwood_compare'
ROW_SCHEMA = 'zcash.ironwood.comparison.v1'
REPORT_SCHEMA = 'zcash.ironwood.comparison-report.v1'
VERDICTS = ('unsupported', 'inputMismatch', 'keyMismatch', 'formalReject', 'formalAccept')
NATIVE_SEAL = '9573a0e8feb1a75f7b9d58313276259954096309288d5f1f0b0984c239534c96'
PARAMS = '773ee1d3dcc65a13e97e4d88119d1d20fb12a8db4443361f370c75bdc2c91382'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def last(path):
    return decode(path.read_bytes().splitlines()[-1])


def source(case, historical):
    if historical:
        leaf, = last(case / 'captured.reply.jsonl')['receipts']
        bundle = leaf['actionAuthorization']
        require(bundle['revision'] == 'postNu63', 'unsupported historical key')
        pool, revision = bundle['pool'], 'PostNu6_3'
    else:
        request = last(case / 'captured.request.jsonl')
        pool, revision, bundle = request['pool'], request['revision'], request['bundle']
    naturals(bundle, 'source', 'flags')
    actions = []
    for i, a in enumerate(bundle['actions']):
        if historical:
            require(same_json(a['ordinal'], i), 'unordered Action readback')
        actions.append(dict(cv=a['cv'], nf=a['nullifier' if historical else 'nf'], rk=a['rk'],
                            cmx=a['cmx'], epk=a['ephemeralKey' if historical else 'epk']))
    return dict(pool=pool, revision=revision, flags=bundle['flags'], anchor=bundle['anchor'],
                proof=bundle['proof'], actions=actions)


def comparison(case):
    tap = read_json(case / 'proof.json')
    proof_numbers(tap)
    reader_numbers(tap['read'])
    require(tap['path'] in ('singletonBatch', 'single') and tap['items'] == 1 and tap['item'] == 0,
            'outer proof aggregation is outside this checker')
    require(tap['paramsBlake2b256'] == PARAMS and tap['k'] == 11 and tap['paramsBytes'] == 131140,
            'parameter identity mismatch')
    fields = ('proof', 'instances', 'count', 'vkTranscript')
    boundary = {k: tap[k] for k in fields}
    boundary['description'] = bytes.fromhex(tap['vkPinned']).decode('utf-8')
    original = source(case, tap['path'] == 'singletonBatch')
    expected = PROOF_CASES[case.name]
    revision = 'FixedPostNu6_2' if case.name == 'wrong-selected-key' else 'PostNu6_3'
    require(tap['revision'] == revision, f'{case.name}: wrong native key')
    binding = {k: tap[k] for k in ('path', 'count', 'proofBytes', 'pool', 'ordinal', 'transaction',
                                    'proofSpan', 'format', 'sourceSha256', 'revision') if k in tap}
    binding.update(nativeProof=tap['accepted'], nativeRead=tap['read']['read'],
                   nativeRemaining=tap['read']['remaining'], proofSha256=hashlib.sha256(bytes.fromhex(tap['proof'])).hexdigest())
    return dict(name=case.name, source=original, boundary=boundary), expected, binding


def controls(evidence, good):
    for name in ('noncanonical-field', 'truncated', 'trailing'):
        row = dict(good, name=name, source=source(evidence / name, False))
        yield row, 'unsupported', {'control': 'pre-verifier'}
    for name in ('omitted-bit', 'swapped-tap', 'copied-proof', 'wrong-count', 'wrong-key-text',
                 'wrong-transcript-repr', 'wrong-revision', 'wrong-field', 'wrong-pool', 'substituted-source'):
        row = copy.deepcopy(good)
        tap, src = row['boundary'], row['source']
        columns = tap['instances']
        expected = 'inputMismatch'
        if name == 'omitted-bit':
            columns[0][0].pop()
        elif name == 'swapped-tap':
            columns.reverse()
        elif name == 'copied-proof':
            tap['proof'] = comparison(evidence / 'v7-h602-ironwood-disabled-spends')[0]['boundary']['proof']
        elif name == 'wrong-count':
            tap['count'] += 1
        elif name == 'wrong-key-text':
            tap['description'] += ' '
            expected = 'keyMismatch'
        elif name == 'wrong-transcript-repr':
            tap['vkTranscript'] = '00' * 32
            expected = 'keyMismatch'
        elif name == 'wrong-revision':
            src['revision'] = 'FixedPostNu6_2'
            expected = 'unsupported'
        elif name == 'wrong-field':
            # pallasQ is not a canonical base element, but is less than pallasR.
            q = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
            src['anchor'] = q.to_bytes(32, 'little').hex()
            for col in columns:
                col[0][0] = src['anchor']
            expected = 'unsupported'
        elif name == 'wrong-pool':
            src['pool'], src['flags'] = 'orchard', 3
        elif name == 'substituted-source':
            changed = comparison(evidence / 'v7-h602-ironwood-disabled-spends')[0]['source']['proof']
            require(len(changed) == len(src['proof']) and changed != src['proof'], 'not a length-preserving substitution')
            src['proof'] = changed
        yield dict(row, name='adapter-' + name), expected, {'control': 'adapter'}


def jobs_for(evidence):
    jobs = [comparison(evidence / name) for name in PROOF_CASES]
    baseline, = [c[0] for c in jobs if c[0]['name'] == 'v7-h601-ironwood']
    jobs.extend(controls(evidence, baseline))
    jobs.sort(key=lambda c: (c[0]['name'] != 'h424-v6-ironwood-one', c[0]['name']))
    require(len({row['name'] for row, _, _ in jobs}) == len(jobs), 'duplicate comparator job')
    return jobs


# Exact structural counts for the two reviewed Action shapes, not timings or
# bounds on primitive work. Eleven pre-IPA squeezes, then k=11 IPA rounds.
SCHEDULE = {
    1: (2150, [749, 1140, 1141, 1597, 2118, 5221, 5222, 5288, 5454, 5520, 5521]),
    2: (2173, [1464, 2245, 2246, 3092, 3613, 8333, 8334, 8400, 8566, 8632, 8633]),
}


def encoded_input(row):
    """Check the comparator's JSON types, not whether the verifier should accept."""
    def strings(obj, label, *fields):
        require(type(obj) is dict and all(type(obj.get(k)) is str for k in fields),
                f'{label}: expected string fields {fields}')

    strings(row, 'comparison', 'name')
    src, boundary = row.get('source'), row.get('boundary')
    strings(src, 'source', 'pool', 'revision', 'anchor', 'proof')
    naturals(src, 'source', 'flags')
    require(type(src.get('actions')) is list, 'source.actions: expected an array')
    for effect in src['actions']:
        strings(effect, 'source.actions', 'cv', 'nf', 'rk', 'cmx', 'epk')
    strings(boundary, 'boundary', 'proof', 'description', 'vkTranscript')
    naturals(boundary, 'boundary', 'count')
    instances = boundary.get('instances')
    require(type(instances) is list and all(
        type(cols) is list and all(type(col) is list and all(type(cell) is str for cell in col)
                                   for col in cols) for cols in instances),
        'boundary.instances: expected three nested arrays of strings')
    return json.dumps(row, sort_keys=True, separators=(',', ':')).encode()


def validate_matched(report):
    """A run-specific identity, not authentication of the excluded executable."""
    require(type(report) is dict and report.get('nativeSha256') == NATIVE_SEAL and
            report.get('outcome') == 'matched', 'unfinished comparison or different native seal')
    require(report.get('schema') == REPORT_SCHEMA,
            'unsupported comparison report schema; use the original reader for historical reports')
    checker = report.get('checkerSha256')
    require(type(checker) is str and re.fullmatch('[0-9a-f]{64}', checker),
            'missing or noncanonical checkerSha256')
    require(type(report.get('results')) is list and report['results'] and
            all(type(r) is dict for r in report['results']), 'missing comparison results')


def checked_result(row, expected, binding, result):
    """Build the only admissible record from the job and the raw checker output."""
    identity = hashlib.sha256(encoded_input(row)).hexdigest()
    name = row['name']
    require(type(result) is dict and result.get('schema') == ROW_SCHEMA,
            f'{name}: unexpected comparator row schema')
    require(result.get('name') == name, f'{name}: reordered or substituted result')
    verdict = result.get('result')
    require(verdict in VERDICTS, f'{name}: invalid comparator result')
    naturals(result, name, 'elapsedMs')
    require('acceptedWork' in result, f'{name}: missing acceptedWork')
    work = result['acceptedWork']
    if verdict == 'formalAccept':
        n = len(row['source']['actions'])
        size = len(bytes.fromhex(row['source']['proof']))
        require(n in SCHEDULE and size == 2720 + 2272 * n, f'{name}: unexpected accepted shape')
        pairs, pre = SCHEDULE[n]
        exact = dict(actions=n, proofBytes=size, instanceScalars=10 * n, commitmentPoints=n,
                     finalMsmPairs=pairs, challengePrefixBytes=pre + [pre[-1] + 131 * i for i in range(1, 12)])
        require(isinstance(work, dict) and work.keys() == exact.keys(), f'{name}: missing or extra work fields')
        for field, value in exact.items():
            require(same_json(work[field], value), f'{name}: inconsistent acceptedWork.{field}')
    else:
        require(work is None, f'{name}: work claimed without acceptance')
    return dict(binding, schema=ROW_SCHEMA, name=name, inputSha256=identity,
                result=verdict, acceptedWork=work, elapsedMs=result['elapsedMs'], expected=expected,
                disposition='matched' if verdict == expected else 'correspondence-failure')


def recorded(evidence):
    case = evidence / 'h424-v6-ironwood-one'
    tap = read_json(case / 'proof.json')
    accepted = read_json(evidence / 'historical-acceptance.json')
    history = accepted['cases']['mixed-repair']
    repaired = history['candidate']['response']
    leaf, = last(case / 'unmodified.reply.jsonl')['receipts']
    require(repaired['outcome'] == 'accepted' and repaired['height'] == 424 and
            repaired['blockHash'] == tap['blockHash'] == leaf['job']['blockHash'] and
            same_json((tap['ordinal'], leaf['job']['txIndex']), (1, 1)) and tap['pool'] == 'ironwood' and
            same_json(tap['transaction'], [1592, 16742]) and same_json(tap['proofSpan'], [11622, 16614]) and
            leaf['ok'] is True and same_json((leaf['proofs'], leaf['bindingSignatures'], leaf['spendSignatures']), (1, 1, 1)),
            'missing accepted original occurrence')
    original, _, _ = comparison(case)
    def receipt(folder, record):
        events = map(decode, (folder / 'captured.boundary.jsonl').read_bytes().splitlines())
        batch, = (e for e in events if e['event'] == 'signatureBatchVerdict')
        job, action = record['job'], record['actionAuthorization']
        return dict(raw=(folder / 'block.raw').read_bytes().hex(), blockHash=job['blockHash'],
                    height=job['height'], kind=job['kind'], ordinal=job['txIndex'], pool=action['pool'],
                    revision=action['revision'], ok=record['ok'], proofs=record['proofs'],
                    spends=record['spendSignatures'], bindings=record['bindingSignatures'],
                    signatures=batch['count'], signaturesAccepted=batch['accepted'])

    bad = evidence / 'h424-bad-binding'
    denied, = last(bad / 'unmodified.reply.jsonl')['receipts']
    other = read_json(evidence / 'h421-ironwood-one/proof.json')
    return dict(candidate=repaired, reference=history['reference']['outcome'], original=receipt(case, leaf),
                boundary=original['boundary'], badBinding=receipt(bad, denied), alternate=other['proof'],
                proofStart=tap['proofSpan'][0], proofStop=tap['proofSpan'][1])


def run_comparisons(evidence, tmp, executable, timeout, report):
    jobs = jobs_for(evidence)
    files = []
    for row, _, _ in jobs:
        path = tmp / (row['name'] + '.json')
        path.write_bytes(encoded_input(row))
        files.append(path)

    # Keep any complete rows emitted before a stop, but never promote a partial,
    # timed-out or nonzero-exit run to a semantic verdict or a matched report.
    failure = None
    try:
        process = sp.run([executable, *files], stdout=sp.PIPE, timeout=timeout)
        stdout = process.stdout
        if process.returncode:
            failure = 'formal verifier execution failed (operational)'
    except sp.TimeoutExpired as stopped:
        failure = 'formal verifier timed out (operational)'
        stdout = stopped.output or b''
        stdout = stdout[:stdout.rfind(b'\n') + 1]
    lines = stdout.splitlines()
    for (row, expected, binding), line in zip(jobs, lines):
        record = checked_result(row, expected, binding, decode(line))
        report['results'].append(record)
        print(row['name'], record['result'], record['disposition'], flush=True)
    if failure:
        raise ValueError(failure)
    require(len(lines) <= len(jobs), 'extra verifier outputs (operational)')
    require(len(lines) == len(jobs), 'incomplete verifier output (operational)')
    if any(r['disposition'] != 'matched' for r in report['results']):
        report['outcome'] = 'correspondence-failure'
        raise ValueError('formal/native disagreement')
    matched = dict(report, outcome='matched')
    validate_matched(matched)
    report['outcome'] = matched['outcome']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('native', type=Path, help='sealed native .tar.xz')
    parser.add_argument('out', type=Path, help='new evidence directory')
    parser.add_argument('--executable', type=Path, default=CHECKER)
    parser.add_argument('--timeout', type=int, default=600, help='comparison process deadline in seconds')
    args = parser.parse_args()
    require(args.timeout > 0, 'timeout must be positive')
    require(digest(args.native) == NATIVE_SEAL, 'unexpected native evidence capsule')
    args.out.mkdir(parents=True)
    output = args.out / 'comparisons.json'
    report = dict(schema=REPORT_SCHEMA, nativeSha256=NATIVE_SEAL, outcome='operational', results=[])
    output.write_text(json.dumps(report, indent=2) + '\n')
    try:
        executable = args.executable.resolve()
        if not executable.is_file():
            raise SystemExit('formal verifier unavailable (operational)')
        sp.run([sys.executable, ROOT / 'check.py'], check=True)
        report['checkerSha256'] = digest(executable)
        with tempfile.TemporaryDirectory() as work:
            tmp = Path(work)
            sp.run(['tar', '-xf', args.native.resolve(), '-C', tmp], check=True)
            sp.run([sys.executable, ROOT / 'native/audit.py', tmp], check=True)
            evidence = tmp / 'evidence'
            (args.out / 'h424.json').write_text(json.dumps(recorded(evidence), sort_keys=True,
                                                         separators=(',', ':')) + '\n')
            run_comparisons(evidence, tmp, executable, args.timeout, report)
    finally:
        output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
