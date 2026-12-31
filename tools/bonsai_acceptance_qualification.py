"""Replay frozen retained acceptance requests with native and local PQ providers."""
import argparse
import hashlib
from pathlib import Path
import time

import bonsai_programs
from bonsai_session import Session
from bonsai_state import compare, diagnostics, events, frames, integer, require, same, seconds
from observations import canonical_hash, sha256
from nu8_reports import array, iter_wire, logical_file
from v7_digest_json import load
from nu8_selection_campaign import LEGACY_PINS

ROOT = Path(__file__).resolve().parents[1]
CASES = ('isolates-00-h600', 'isolates-01-h601-forward-reference', 'isolates-02-h601',
         'isolates-03-h602-bad-pq-signature', 'isolates-04-h602')
FIELDS = {'announced', 'attempts', 'basis', 'generation', 'height', 'issued',
          'observed', 'phase', 'progress', 'reason', 'session', 'status'}
ADDITIONAL = {'diagnostics', 'monetary'}


def inputs(campaign):
    requests = [load(campaign / (name + '.request.json')) for name in CASES]
    expected = [load(campaign / (name + '.json')) for name in CASES]
    # The five original request/response pairs are the comparator, not selected
    # by the submitted report. Their nonce is rebound only at the protocol fields.
    files = {case + suffix: sha256(campaign / (case + suffix))
             for case in CASES for suffix in ('.request.json', '.json')}
    require(canonical_hash(files) == '19202f6981ab88f598f803b04bcebebbd24fac58d4ad94be88eeab09b540b3e9',
            'original acceptance input identity')
    return requests, expected


def genesis_check(observed, prefix):
    path = prefix / 'h599.json'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == LEGACY_PINS['h599.json'],
            'genesis source identity')
    source = load(path)['state']
    require(isinstance(observed, dict) and observed.keys() ==
            {'decision', 'entries', 'fdldf', 'historical', 'nu8Activation', 'stop'}, 'genesis observed fields')
    for key, value in {'decision': 'decision:nu8-conformance-2026-12-21', 'fdldf': 0,
                       'nu8Activation': 600, 'stop': None}.items():
        same(observed[key], value, 'genesis ' + key)
    historical = observed['historical']
    require(isinstance(historical, dict) and historical.keys() == source.keys(), 'genesis historical fields')
    for key in source.keys() - {'profile'}:
        same(historical[key], source[key], 'genesis historical ' + key)
    profile = source['profile'].copy()
    profile['consensus'] = profile['consensus'].copy()
    profile['consensus']['activations'] = dict(profile['consensus']['activations'], nu8=600)
    same(historical['profile'], profile, 'genesis historical profile')
    entries = observed['entries']
    utxos = source['maps']['utxos']
    require(array(entries) and len(entries) == len(utxos), 'genesis entries')
    for entry, (key, value) in zip(entries, utxos, strict=True):
        expected = {'coinbase': value['coinbase'], 'created': value['originHeight'], 'creator': None,
                    'hash': value['hash'], 'index': value['index'], 'version': value['originVersion'],
                    'payload': {'kind': 'legacy', 'scriptPubKey': value['scriptPubKey'], 'value': value['value']}}
        same(key, [value['hash'], value['index']], 'genesis source outpoint')
        same(entry, expected, 'genesis entry')


def initial_check(initial):
    require(isinstance(initial, dict) and initial.keys() - ADDITIONAL == FIELDS, 'acceptance initial fields')
    integer(initial['session'], 'acceptance session')
    for key, value in {'announced': None, 'attempts': [], 'basis': 'historical', 'generation': 0,
                       'height': 599, 'issued': [], 'phase': 'historical', 'progress': 0,
                       'reason': '', 'status': 'initialized'}.items():
        same(initial[key], value, 'acceptance initial ' + key)
    require(isinstance(initial['observed'], dict), 'acceptance initial observed')


def validate(initial, rows, stale, expected):
    initial_check(initial)
    nonce = initial['session']
    require(array(rows) and len(rows) == len(CASES), 'acceptance row count')
    for ordinal, (name, old, actual) in enumerate(zip(CASES, expected, rows, strict=True), 1):
        require(isinstance(actual, dict) and actual.keys() - ADDITIONAL == FIELDS, name + ': acceptance fields')
        integer(actual['session'], 'acceptance session')
        integer(old['session'], 'source acceptance session')
        same(actual['generation'], ordinal, name + ': generation')
        for field in ('height', 'progress'):
            integer(actual[field], name + ': ' + field)
        compare({k: actual[k] for k in FIELDS}, old, nonce, old['session'])
        for _ in events(actual['attempts']):
            pass
    require(any(e['accepted'] is False for e in events(rows[3]['attempts'])), 'missing invalid signature')
    require(any(e['accepted'] is True for e in events(rows[4]['attempts'])), 'missing valid signature')
    same(rows[3]['observed'], rows[2]['observed'], 'invalid signature changed state')
    require(isinstance(stale, dict) and stale.keys() - ADDITIONAL == FIELDS, 'stale acceptance fields')
    if 'monetary' in stale:
        same(stale['monetary'], rows[-1]['monetary'], 'stale changed monetary state')
    for key in FIELDS - {'status', 'reason', 'attempts', 'progress'}:
        same(stale[key], rows[-1][key], 'stale changed ' + key)
    for key, value in {'status': 'stale', 'reason': 'session/generation', 'attempts': [], 'progress': 0}.items():
        same(stale[key], value, 'stale ' + key)


def verify_retained(root: Path, ids: dict, *, legacy: bool):
    try:
        bonsai_programs.check_prefix(root / 'worker/Prefix-complete')
        report = logical_file(root / 'acceptance.json')
        require(isinstance(report, dict) and report.keys() == {'workerSha256', 'requestNames', 'requests', 'results'}, 'acceptance report fields')
        same(report['workerSha256'], ids['worker']['sha256'], 'acceptance worker identity')
        same(report['requestNames'], list(CASES), 'acceptance request names')
        requests, expected = inputs(root / 'worker/Campaign')
        same(report['requests'], requests, 'acceptance requests')
        require(isinstance(report['results'], dict) and report['results'].keys() == {'native', 'local'}, 'acceptance modes')
        initials = []
        for mode in ('native', 'local'):
            r = report['results'][mode]
            require(isinstance(r, dict) and r.keys() == {'seconds', 'argv', 'rows', 'stale', 'stderr'}, 'acceptance result fields')
            seconds(r['seconds'])
            bonsai_programs.check_argv(r['argv'], mode, ids)
            require(type(r['stderr']) is str, 'acceptance stderr type')
            same((root / (mode + '-acceptance.stderr')).read_bytes().decode('utf-8'), r['stderr'], 'acceptance stderr capture')
            raw = frames(root / (mode + '-acceptance.raw.jsonl'), 7)
            same(raw[1:6], r['rows'], 'acceptance raw rows')
            same(raw[6], r['stale'], 'acceptance raw stale')
            validate(raw[0], r['rows'], r['stale'], expected)
            diagnostics(r['stderr'], mode, raw[0]['session'], ids['pq']['sha256'])
            genesis_check(raw[0]['observed'], root / 'worker/Prefix-complete')
            initials.append(raw[0])
        compare(initials[0], initials[1], initials[0]['session'], initials[1]['session'])
    except (KeyError, TypeError, IndexError, OSError, UnicodeError) as exc:
        raise ValueError('invalid retained acceptance: ' + str(exc)) from exc


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument('--worker', type=Path, required=True)
    parser.add_argument('--campaign', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    bonsai_programs.add_arguments(parser)
    args = parser.parse_args(argv)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'acceptance.json').unlink(missing_ok=True)
    requests, expected = inputs(args.campaign)
    base = bonsai_programs.command(args, args.campaign.parent / 'Prefix-complete')
    results = {}
    initials = []
    for mode in ('native', 'local'):
        argv = base.copy()
        if mode == 'local':
            argv.insert(1, '--local-bonsai')
        start = time.monotonic()
        with Session(argv, cwd=ROOT, stdout_path=args.output / (mode + '-acceptance.raw.jsonl'),
                     stderr_path=args.output / (mode + '-acceptance.stderr')) as session:
            initial = session.receive()
            initial_check(initial)
            genesis_check(initial['observed'], args.campaign.parent / 'Prefix-complete')
            previous = initial
            rows = []
            for request in requests:
                previous = session.exchange_json(dict(request, session=previous['session'], generation=previous['generation']))
                rows.append(previous)
            stale = dict(requests[-1], session=previous['session'] + 1, generation=previous['generation'])
            stale_reply = session.exchange_json(stale)
            diagnostic = session.finish()
        validate(initial, rows, stale_reply, expected)
        diagnostics(diagnostic, mode, initial['session'], sha256(args.pq))
        initials.append(initial)
        results[mode] = {'seconds': time.monotonic() - start, 'argv': argv, 'rows': rows,
                         'stale': stale_reply, 'stderr': diagnostic}
    compare(initials[0], initials[1], initials[0]['session'], initials[1]['session'])
    report = {'workerSha256': hashlib.sha256(args.worker.read_bytes()).hexdigest(),
              'requestNames': CASES, 'requests': requests, 'results': results}
    with (args.output / 'acceptance.json').open('xb') as output:
        output.writelines(iter_wire(report))
    print('passed native/local invalid and valid PQ acceptance with post-state')


if __name__ == '__main__':
    main()
