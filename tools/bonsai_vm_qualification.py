"""Exercise local and native PQ drivers on frozen signed and budget requests."""
import argparse
import hashlib
import json
from pathlib import Path
import time

from bonsai_session import Session
import v7_digest_json as strict
import v7_pq_cases as cases
import v7_pq_reference as reference
from bonsai_concrete_qualification import duration, require_equal

ROOT = Path(__file__).resolve().parents[1]
IDS = ('pq-signed-single', 'pq-invalid-not-signed', 'pq-signed-two-pq',
       'pq-signed-repeated', 'pq-late-refusal', 'pq-empty-checksig',
       'pq-budget-exhausted', 'pq-signed-cap-20', 'pq-signed-cap-21',
       'pq-sha256', 'pq-hash256')


def inputs():
    by_id = {ident: q for ident, _, q in cases.rows()}
    requests = [by_id[i] for i in IDS]
    return requests, [reference.expected(q) for q in requests]


def validate_outputs(outputs, expected):
    if not isinstance(outputs, dict) or set(outputs) != {'native', 'local'}:
        raise ValueError('VM output modes')
    for mode in ('native', 'local'):
        output = outputs[mode]
        if not isinstance(output, dict) or set(output) != {'seconds', 'rows', 'argv'}:
            raise ValueError(f'{mode}: output shape')
        duration(output['seconds'])
        require_equal(output['rows'], expected, f'{mode}: differs from independent source reference')
    rows = dict(zip(IDS, outputs['local']['rows'], strict=True))
    for name in ('pq-empty-checksig', 'pq-budget-exhausted'):
        records = rows[name].get('coverage', rows[name].get('attempts', []))
        if any(e['operation'] == 'verify' for r in records for e in r['events']):
            raise ValueError(f'{name} incorrectly called verifier')


def validate_controls(controls, expected):
    single = expected[IDS.index('pq-signed-single')]
    sha = expected[IDS.index('pq-sha256')]
    wanted = {'local/pq-signed-single': single,
              'native/pq-signed-single': {'error': 'capability', 'id': single['id'], 'parent': single['parent']},
              'local/pq-sha256': {'error': 'capability', 'id': sha['id'], 'parent': sha['parent']}}
    require_equal(controls, wanted, 'missing native capability traps')


def verify_retained(root: Path, ids: dict, *, legacy: bool):
    try:
        _verify_retained(root, ids)
    except (KeyError, TypeError, IndexError, AttributeError) as exc:
        raise ValueError('malformed VM report or fixture') from exc


def _verify_retained(root, ids):
    report = strict.load(root / 'vm.json')
    if not isinstance(report, dict) or set(report) != {'requests', 'expected', 'outputs', 'controls', 'binarySha256', 'lockSha256'}:
        raise ValueError('VM report shape')
    sha = ids['pq']['sha256']
    lock = hashlib.sha256((ROOT / 'crates/bonsai-native/Cargo.lock').read_bytes()).hexdigest()
    require_equal(report['binarySha256'], sha, 'VM binary identity')
    require_equal(report['lockSha256'], lock, 'VM lock identity')
    requests, expected = inputs()
    require_equal(report['requests'], requests, 'VM requests')
    require_equal(report['expected'], expected, 'VM expected')
    validate_outputs(report['outputs'], expected)
    validate_controls(report['controls'], expected)
    # Recorded paths are identity labels only; never execute them. Legacy reports do
    # not record probe hashes separately, so bind the launch to the identities record.
    for mode in ('native', 'local'):
        argv = [ids['vm']['path'], ids['pq']['path'], sha, lock]
        if mode == 'local':
            argv.append('--local-bonsai')
        require_equal(report['outputs'][mode]['argv'], argv, f'{mode}: VM launch identity')


def run_session(argv, requests, timeout=600):
    with Session(argv, cwd=ROOT / 'lean', timeout=timeout, step_timeout=timeout) as session:
        # The probe replies to each frame as it arrives; exchange avoids a pipe
        # deadlock when responses are larger than the operating system pipe buffer.
        rows = [session.exchange(strict.encoded(q)) for q in requests]
        stderr = session.finish()
    if stderr:
        raise ValueError(f'provider diagnostic: {stderr}')
    return rows


def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument('--probe', type=Path, required=True)
    p.add_argument('--native', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args(argv)
    a.output.mkdir(parents=True, exist_ok=True)
    (a.output / 'vm.json').unlink(missing_ok=True)
    requests, expected = inputs()
    by_id = dict(zip(IDS, requests, strict=True))
    sha = hashlib.sha256(a.native.read_bytes()).hexdigest()
    lock = hashlib.sha256((ROOT / 'crates/bonsai-native/Cargo.lock').read_bytes()).hexdigest()
    outputs = {}
    for mode in ('native', 'local'):
        argv = [str(a.probe.resolve()), str(a.native.resolve()), sha, lock]
        if mode == 'local':
            argv.append('--local-bonsai')
        start = time.monotonic()
        rows = run_session(argv, requests)
        outputs[mode] = {'seconds': time.monotonic() - start, 'rows': rows, 'argv': argv}
    validate_outputs(outputs, expected)
    missing = str((a.output / 'intentionally-missing-native').resolve())
    controls = {}
    for mode, ident in (('native', 'pq-signed-single'), ('local', 'pq-signed-single'), ('local', 'pq-sha256')):
        argv = [str(a.probe.resolve()), missing, sha, lock]
        if mode == 'local':
            argv.append('--local-bonsai')
        controls[mode + '/' + ident] = run_session(argv, [by_id[ident]], timeout=60)[0]
    validate_controls(controls, expected)
    a.output.joinpath('vm.json').write_text(json.dumps({'requests': requests, 'expected': expected,
        'outputs': outputs, 'controls': controls, 'binarySha256': sha, 'lockSha256': lock}, indent=2, allow_nan=False) + '\n')
    print(f'passed {len(IDS)} source-bound native/local VM cases')


if __name__ == '__main__':
    main()
