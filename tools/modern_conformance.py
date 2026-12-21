"""Opt-in standalone comparisons, with pre-execution selection and detached transcript checks."""
from __future__ import annotations

import argparse
import importlib
import json
from pathlib import Path
import subprocess

import integrity
import modern_shielded
from modern_build import CRATE, build, sources, validate
from modern_review import decision, SELECTED
from observations import canonical_hash, sha256, source_closure

ROOT = Path(__file__).resolve().parents[1]
SELECTION = Path('decisions/modern-corpus.json')
OPERATIONS = ('callback', 'cut', 'difficulty', 'economics', 'history', 'shielded', 'state', 'transaction', 'transparent')


def encoded(row):
    return json.dumps(row, ensure_ascii=True, sort_keys=True, separators=(',', ':'), allow_nan=False).encode() + b'\n'


def _unique(pairs):
    value = dict(pairs)
    if len(value) != len(pairs):
        raise ValueError('duplicate key in observation')
    return value


def frames(path):
    with path.open('rb') as stream:
        for line in stream:
            if not line.endswith(b'\n'):
                raise ValueError('incomplete observation frame')
            yield json.loads(line, object_pairs_hook=_unique)


def corpus(root):
    selected = decision(root)
    discovery = {'protocol': 'zpoon.modern.v1', 'backend': 'zebra', 'revision': selected['zebra']['revision'],
                 'decisionSha256': SELECTED, 'lockSha256': sha256(root / CRATE / 'Cargo.lock'),
                 'operations': list(OPERATIONS)}
    yield {'op': 'discover', 'id': 'capabilities', 'input': {}}, discovery
    for op in OPERATIONS:
        module = importlib.import_module('modern_' + op)
        suites = [module.cases]
        if op == 'transaction':
            suites.append(module.nu8_cases)
        statuses = set()
        for suite in suites:
            for name, request, want in suite(root):
                status = want['status']
                if status not in ('ok', 'precondition', 'refused', 'unsupported') or (status != 'ok' and not want.get('stage')):
                    raise ValueError(f'unknown expected observation class: {op}/{name}')
                statuses.add(status)
                yield {'op': op, 'id': op + '/' + name, 'input': request}, want
        if 'ok' not in statuses or len(statuses) < 2:
            raise ValueError(f'missing positive or separating context for {op}')


def selection(rows):
    result = {}
    for request, want in rows:
        name = request['id']
        if name in result:
            raise ValueError(f'duplicate case: {name}')
        result[name] = {'request': canonical_hash(request), 'expected': canonical_hash(want)}
    return {'decisionSha256': SELECTED, 'order': list(result), 'cases': result}


def require_equal(want, got, label):
    if encoded(want) != encoded(got):
        raise ValueError(f'{label} differs: expected {canonical_hash(want)}, received {canonical_hash(got)}')


def checked_corpus(root):
    rows = list(corpus(root))
    modern_shielded.validate(rows)
    require_equal(json.loads((root / SELECTION).read_bytes()), selection(rows), 'frozen case selection')
    return rows


def replies(rows):
    return (dict(id=req['id'], op=req['op'], result=want) for req, want in rows)


def compare(rows, requests, expected, actual):
    count = 0
    shielded = []
    for (req, want), sent, frozen, got in zip(rows, requests, expected, actual, strict=True):
        name = req['id']
        require_equal(req, sent, name + ' original request')
        answer = dict(id=name, op=req['op'], result=want)
        require_equal(answer, frozen, name + ' frozen result')
        require_equal(answer, got, name + ' observation')
        if req['op'] == 'shielded':
            shielded.append((sent, got['result']))
        count += 1
    modern_shielded.validate(shielded)
    return count - 1


def _files(output):
    return {f: sha256(output / f) for f in ('requests.jsonl', 'expected.jsonl', 'responses.jsonl', 'stderr.log',
                                           'build.jsonl', 'build.log', 'closure.json', 'challenges.json')}


def readback(root, output, receipt_sha):
    """Reconsume observations only. An absent executable does not become an authenticated rerun."""
    receipt = output / 'receipt.json'
    if sha256(receipt) != receipt_sha:
        raise ValueError('unrecognized receipt')
    sealed = json.loads(receipt.read_bytes(), object_pairs_hook=_unique)
    if sealed['outcome'] != 'completed' or sealed['exit'] != 0:
        raise ValueError('incomplete execution cannot be a component refusal')
    require_equal(_files(output), sealed['files'], 'original artifacts')
    require_equal(sha256(root / SELECTION), sealed['selection'], 'selection')
    require_equal(integrity.read_contract(root / 'requirements/current-contract.json')['digest'], sealed['contract'], 'contract')
    require_equal(source_closure(root), sealed['source'], 'source')
    sources(root)
    closure = json.loads((output / 'closure.json').read_bytes())
    require_equal(closure['binary'], sealed['binary'], 'executable identity')
    validate(root, output, closure)
    count = compare(checked_corpus(root), *(frames(output / f) for f in ('requests.jsonl', 'expected.jsonl', 'responses.jsonl')))
    require_equal(count, sealed['cases'], 'case count')
    return count


def run(root, output, model, expected_digest):
    from modern_controls import challenge
    output.mkdir(parents=True, exist_ok=False)
    stage = 'selection'
    try:
        pin = sources(root)
        contract = integrity.read_contract(root / 'requirements/current-contract.json')
        if expected_digest is not None and expected_digest != contract['digest']:
            raise ValueError('unselected contract')
        require_equal(contract['requirements']['discrepancies'], sorted(model['discrepancies'], key=lambda row: row['id']), 'adjudication contract')
        before = source_closure(root)
        rows = checked_corpus(root)
        with (output / 'requests.jsonl').open('xb') as sent, (output / 'expected.jsonl').open('xb') as expected:
            for (request, _), reply in zip(rows, replies(rows), strict=True):
                sent.write(encoded(request))
                expected.write(encoded(reply))
        stage = 'build'
        binary, closure = build(root, output)
        (output / 'closure.json').write_bytes(encoded(closure))
        stage = 'backend'
        with (output / 'requests.jsonl').open('rb') as sent, (output / 'responses.jsonl').open('xb') as out, (output / 'stderr.log').open('xb') as err:
            result = subprocess.run([binary], stdin=sent, stdout=out, stderr=err, timeout=180, cwd=output, env={})
        if result.returncode:
            stage = 'panic' if result.returncode == 101 else 'process-exit'
            raise ValueError(f'{stage} {result.returncode}; see {output / "stderr.log"}')
        stage = 'comparison'
        count = compare(rows, *(frames(output / f) for f in ('requests.jsonl', 'expected.jsonl', 'responses.jsonl')))
        stage = 'controls'
        killed = challenge(rows, list(frames(output / 'responses.jsonl')))
        (output / 'challenges.json').write_bytes(encoded(killed))
        if sha256(binary) != closure['binary'] or before != source_closure(root) or sources(root) != pin:
            raise ValueError('input or executable changed during comparison')
        report = {'outcome': 'completed', 'exit': 0, 'backend': pin['zebra']['revision'], 'scope': 'component only',
                  'acceptance': 'pending', 'operations': OPERATIONS, 'cases': count, 'source': before,
                  'contract': contract['digest'], 'selection': sha256(root / SELECTION), 'binary': closure['binary'],
                  'files': _files(output), 'discrepancies': ['difficulty/short-window-h102-discrepancy']}
        receipt = output / 'receipt.json'
        receipt.write_bytes(encoded(report))
        print(f'{count} component observations, {len(killed)} challenges; retained H102 divergence; {receipt} {sha256(receipt)}')
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        if isinstance(error, subprocess.TimeoutExpired):
            stage = 'timeout'
        (output / 'failure.json').write_bytes(encoded({'outcome': stage, 'diagnostic': str(error)}))
        raise ValueError(f'modern {stage} failed: {error}') from error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('propose', help='emit the independently generated selection; never run the candidate')
    read = sub.add_parser('read', help='fully compare original observations; not a new execution')
    read.add_argument('directory', type=Path)
    read.add_argument('--receipt-sha256', required=True)
    args = parser.parse_args()
    if args.command == 'propose':
        print(json.dumps(selection(corpus(ROOT)), indent=2))
    else:
        print(readback(ROOT, args.directory, args.receipt_sha256), 'original observations; no rebuild or execution')


if __name__ == '__main__':
    main()
