"""Exercise the local verifier in retained branch selection and publication."""
import argparse
from pathlib import Path
import time

import bonsai_programs
from bonsai_session import Session
from nu8_reports import array, captured, iter_wire, logical_file
from bonsai_state import compare, diagnostics, events, frames, integer, require, same, seconds
from observations import sha256
from bonsai_acceptance_qualification import genesis_check, inputs
import nu8_selection_scenarios as cases
from nu8_selection_campaign import request
from v7_digest_json import loads

ROOT = Path(__file__).resolve().parents[1]
FIELDS = {'attempts', 'checked', 'detail', 'height', 'issued', 'notices', 'owner',
          'phase', 'progress', 'rank', 'state', 'status', 'ticket', 'tip', 'work'}


def script_for(evidence):
    # The helper's source fixture is strictly decoded at its data boundary.
    blocks = cases.originals(ROOT, evidence, 'legacy')
    script = cases.Script(blocks)
    script.policy()
    script.admit('h600')
    script.admit('h601', 'h600')
    script.admit('h602', 'h601')
    script.plan('plan-signed')
    script.publish('publish-signed', 'h602', 3)
    return script


def reply_check(reply):
    require(isinstance(reply, dict) and reply.keys() - {'diagnostics', 'monetary'} == FIELDS, 'selection reply fields')
    require(isinstance(reply['owner'], list) and len(reply['owner']) == 3, 'selection owner')
    for value in reply['owner']:
        integer(value, 'selection owner')
    for key in ('height', 'notices', 'progress'):
        integer(reply[key], 'selection ' + key)
    require(array(reply['attempts']), 'selection attempts')
    for _ in events(reply['attempts']):
        pass


def projected_tips(rows):
    # The independent pre-monetary fixture commits to the selection coordinates.
    # Comparing the complete paired worker receipts still covers monetary rows.
    return [{k: v for k, v in row.items() if k != 'monetary'} for row in rows]


def initial_check(reply):
    reply_check(reply)
    for key, value in {'status': 'checked', 'height': 599, 'phase': 'historical',
                       'rank': 0, 'progress': 0, 'notices': 0, 'attempts': [],
                       'issued': [], 'ticket': None, 'detail': None}.items():
        same(reply[key], value, 'selection initial ' + key)
    require(isinstance(reply['state'], dict) and array(reply['checked']),
            'selection initial state and checked')
    # The book starts with a missing anchor. The first request installs the
    # research policy; only subsequent full observations can report a checked tip.
    same(projected_tips(reply['checked']), [dict(cut=599, height=599, phase='historical', rank=0,
                                 status='missingAnchor', tip=reply['tip'], work=reply['work'])],
         'selection initial tips')


def metadata(initial, rows, expected, nonce):
    # Derive the entire plan and publication envelope from the signed inputs
    # and the pinned active state, including the fields common to both modes.
    plan, published = (row['reply'] for row in rows[-2:])
    genesis = plan['state']
    if initial is not None:
        same(initial['state'], genesis, 'selection plan changed active state')
    chain = [genesis] + [expected[i]['observed'] for i in (0, 2, 4)]
    tips = []
    for rank, state in enumerate(chain):
        data = state['historical']['snapshot'][0]['state']
        tips.append(dict(rank=rank, height=599+rank, tip=data['tip'], work=data['chainWork'],
                         phase='modern' if rank else 'historical', cut=599, status='checked'))
    if initial is not None:
        for field in ('tip', 'work'):
            same(initial[field], tips[0][field], 'selection initial ' + field)
    for i, row in enumerate(rows):
        reply = row['reply']
        rank = min(3, (i+1)//2)
        same(reply['rank'], rank or None, 'selection rank')
        same(reply['notices'], rank, 'selection notices')
        tip = tips[-1] if i == 8 else tips[0]
        for field in ('height', 'tip', 'work', 'phase'):
            same(reply[field], tip[field], 'selection ' + field)
        if i != 8:
            same(reply['progress'], 0, 'selection progress')
        if i not in (2, 4, 6, 8):
            same(reply['attempts'], [], 'unexpected selection attempts')
        if i < 7:
            for field in ('state', 'checked', 'issued'):
                same(reply[field], None, 'unexpected selection ' + field)
        if i != 7:
            for field in ('detail', 'ticket'):
                same(reply[field], None, 'unexpected selection ' + field)
    same(projected_tips(plan['checked']), tips[::-1], 'selection planned tips')
    same(plan['ticket'], dict(cut=599, length=0, modern=True, owner=plan['owner'], rank=3),
         'selection planned ticket')
    same(plan['detail'], dict(capacity=3 if 'diagnostics' in plan else 1024, required=3, withinCapacity=True),
         'selection capacity')
    same(plan['issued'], [], 'selection premature issuance')
    same(projected_tips(published['checked']), [dict(t, cut=t['height']) for t in reversed(tips)], 'selection published tips')
    issued = [[i+1, nonce, 602+i, expected[index]['attempts'][0]['receivedAt']]
              for i, index in enumerate((0, 2, 4))]
    same(published['issued'], issued, 'selection issued receipts')


def validate(initial, rows, script, expected, *, legacy=False):
    require(array(rows) and len(rows) == len(script.steps), 'selection row count')
    if initial is not None:
        initial_check(initial)
        previous = initial
    else:
        require(legacy, 'missing selection initial')
        require(isinstance(rows[0], dict) and isinstance(rows[0].get('request'), dict), 'selection first request')
        previous = {'owner': rows[0]['request'].get('owner'), 'ticket': None}
        require(isinstance(previous['owner'], list) and len(previous['owner']) == 3, 'selection initial owner')
        for item in previous['owner']:
            integer(item, 'selection initial owner')
    nonce = previous['owner'][0]
    same(previous['owner'][1:], [599, 0], 'selection initial owner generation')
    owners = ((599, 1), (599, 2), (600, 3), (600, 4), (601, 5),
              (601, 6), (602, 7), (602, 7), (605, 7))
    for step, row, owner in zip(script.steps, rows, owners, strict=True):
        require(isinstance(row, dict) and row.keys() == {'label', 'request', 'reply'}, 'selection row fields')
        same(row['label'], step.label, 'selection label')
        saved = (previous['ticket'] or {}).get('owner')
        same(row['request'], loads(request(step, previous['owner'], saved, {})), 'selection request binding')
        reply = row['reply']
        reply_check(reply)
        same(reply['status'], step.status, 'selection status ' + step.label)
        require(reply['owner'][0] == nonce, 'selection owner nonce')
        same(reply['owner'][1:], list(owner), 'selection owner progression')
        previous = reply
    for index, source, job, tree in ((2, 0, 599, 1), (4, 2, 600, 2), (6, 4, 601, 3)):
        observed = rows[index]['reply']['attempts']
        source_row = expected[source]
        compare(observed, source_row['attempts'], nonce, source_row['session'], jobs=(source, job, source + 1, tree))
    metadata(initial, rows, expected, nonce)
    published = rows[-1]['reply']
    same(published['height'], 602, 'selection published height')
    same(published['progress'], 3, 'selection published progress')
    same(published['state'], expected[4]['observed'], 'selection published state')
    for index, source in enumerate((0, 2, 4)):
        source_row = expected[source]
        require(len(published['attempts']) == 3, 'selection published attempts')
        compare(published['attempts'][index], source_row['attempts'][0], nonce, source_row['session'],
                jobs=(source, 602 + index, source + 1, 4 + index))
    require(any(e['accepted'] is True for e in events(rows[6]['reply']['attempts'])), 'selection signed verifier')
    return nonce


def verify_retained(root: Path, ids: dict, *, legacy: bool):
    try:
        bonsai_programs.check_prefix(root / 'worker/Prefix-complete')
        report = logical_file(root / 'selection.json')
        require(isinstance(report, dict) and report.keys() == {'workerSha256', 'results'}, 'selection report fields')
        same(report['workerSha256'], ids['selection']['sha256'], 'selection worker identity')
        require(isinstance(report['results'], dict) and report['results'].keys() == {'native', 'local'}, 'selection modes')
        script = script_for(root / 'worker')
        _, expected = inputs(root / 'worker/Campaign')
        nonces = []
        initials = []
        for mode in ('native', 'local'):
            r = report['results'][mode]
            keys = {'seconds', 'argv', 'rows', 'stderr'}
            require(isinstance(r, dict) and r.keys() == (keys if legacy else keys | {'initial'}), 'selection result fields')
            seconds(r['seconds'])
            bonsai_programs.check_argv(r['argv'], mode, ids, selection=True)
            require(type(r['stderr']) is str, 'selection stderr type')
            raw_path = root / (mode + '-selection.raw.jsonl')
            stderr_path = root / (mode + '-selection.stderr')
            if legacy:
                require(not raw_path.exists() and not stderr_path.exists(), 'legacy selection capture unexpectedly present')
                initial = None
            else:
                raw = frames(raw_path, len(script.steps) + 1)
                initial = r['initial']
                with (root / (mode + '-acceptance.raw.jsonl')).open('rb') as stream:
                    first = next(captured(stream), None)
                    require(first is not None, 'missing acceptance initial report')
                    acceptance_initial = first.body
                genesis_check(initial['state'], root / 'worker/Prefix-complete')
                same(initial['state'], acceptance_initial['observed'], 'selection genesis state')
                same(raw[0], initial, 'selection initial capture')
                same(raw[1:], [row['reply'] for row in r['rows']], 'selection raw replies')
                same(stderr_path.read_bytes().decode('utf-8'), r['stderr'], 'selection stderr capture')
            genesis_check(r['rows'][-2]['reply']['state'], root / 'worker/Prefix-complete')
            nonces.append(validate(initial, r['rows'], script, expected, legacy=legacy))
            diagnostics(r['stderr'], mode, nonces[-1], ids['pq']['sha256'], selection=True)
            initials.append(initial)
        left, right = (report['results'][mode]['rows'] for mode in ('native', 'local'))
        compare(left, right, nonces[0], nonces[1])
        if not legacy:
            compare(initials[0], initials[1], nonces[0], nonces[1])
    except (KeyError, TypeError, IndexError, OSError, UnicodeError) as exc:
        raise ValueError('invalid retained selection: ' + str(exc)) from exc


def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument('--worker', type=Path, required=True)
    p.add_argument('--evidence', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    bonsai_programs.add_arguments(p)
    a = p.parse_args(argv)
    a.output.mkdir(parents=True, exist_ok=True)
    (a.output / 'selection.json').unlink(missing_ok=True)
    script = script_for(a.evidence)
    _, expected = inputs(a.evidence / 'Campaign')
    base = bonsai_programs.command(a, a.evidence / 'Prefix-complete', selection=True)
    results = {}
    nonces = []
    for mode in ('native', 'local'):
        argv = base.copy()
        if mode == 'local':
            argv.insert(1, '--local-bonsai')
        start = time.monotonic()
        with Session(argv, cwd=ROOT, stdout_path=a.output / (mode + '-selection.raw.jsonl'),
                     stderr_path=a.output / (mode + '-selection.stderr')) as session:
            initial = session.receive()
            initial_check(initial)
            genesis_check(initial['state'], a.evidence / 'Prefix-complete')
            reply = initial
            rows = []
            for step in script.steps:
                saved = (reply['ticket'] or {}).get('owner')
                wire = request(step, reply['owner'], saved, {})
                reply = session.exchange(wire)
                reply_check(reply)
                rows.append({'label': step.label, 'request': loads(wire), 'reply': reply})
            diagnostic = session.finish()
        nonces.append(validate(initial, rows, script, expected))
        diagnostics(diagnostic, mode, nonces[-1], sha256(a.pq), selection=True)
        results[mode] = {'seconds': time.monotonic() - start, 'argv': argv, 'initial': initial,
                         'rows': rows, 'stderr': diagnostic}
    compare(results['native']['rows'], results['local']['rows'], *nonces)
    compare(results['native']['initial'], results['local']['initial'], *nonces)
    with a.output.joinpath('selection.json').open('wb') as output:
        output.writelines(iter_wire({'workerSha256': sha256(a.worker), 'results': results}))
    print('passed signed local/native retained selection and publication')


if __name__ == '__main__':
    main()
