"""Capture and reconsume the fast original history and a signed V1 fork.

Runs actual native primitive providers and the checked straight-line and
retained-branch consumers; no supplied state or synthetic native receipt is
used. Saved replay reconstructs the schedule and reads every exchange again.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path

from historical_capture import records, require
from historical_v5_bytes import _strict_equal
from observations import identity
from script_sigops_exchange import Exchanges, SCHEMA, wire
from script_sigops_jobs import projection
from script_sigops_route import source_counts, source_request
from script_vm_history import Replay
from utxo_provenance_reference import read_original, replay_original
import historical_script_history as expected
import historical_script_history_builder as builder

ROOT = Path(__file__).resolve().parents[1]
LAST = 110

def source_dependencies():
    names = ('historical_script_history.py', 'historical_script_history_builder.py',
             'historical_script_history_runner.py', 'historical_capture.py', 'historical_native_mutation.py',
             'historical_v5_bytes.py', 'mixed_block_reference.py', 'observations.py', 'script_sigops_exchange.py',
             'script_sigops_jobs.py', 'script_sigops_route.py', 'script_sigops_reference.py', 'script_vm_history.py',
             'script_vm_native.py', 'script_vm_reference.py', 'utxo_provenance_reference.py',
             'v3_signature_digest_cases.py', 'v4_signature_digest_cases.py', 'zip229_reference.py',
             'zip244_reference.py')
    return [*(ROOT/'tools'/name for name in names), Path(expected.signing.__file__)]


def _get(item):
    p = Path(item['path'])
    actual = identity(p)
    require((actual['bytes'], actual['sha256']) == (item['bytes'], item['sha256']),
            'changed dependency: ' + str(p))
    return p


def _provider_args(exe, profile, params, env_script):
    # The entire capture runs inside the pinned FHS, so that the Lean workers
    # and all helper executables use the same compatible loader.
    return ['bash', '-c', '. "$1"; shift; exec "$@"', 'historical-era-env', str(env_script),
            str(exe), 'primitives', '--profile', str(profile), '--params', str(params)]


def _project(provider, raw, original):
    reply, _ = provider.call(dict(**SCHEMA, command='project', rawBlock=raw.hex()))
    return projection(reply, original)


def _check_jobs(jobs, block, height, manifest, trace):
    require(isinstance(jobs, list) and jobs and jobs[0]['kind'] == 0, 'missing native jobs')
    scripts = [j for j in jobs if j['kind'] == 1]
    require([j['txIndex'] for j in scripts] == (list(range(len(block['transactions']))) if height else []),
            'missing Script jobs')
    for job in jobs:
        require(job['height'] == height and job['parentHash'] == block['parentHash'] and
                job['blockHash'] == block['hash'] and job['rawSha256'] == block['rawSha256'] and
                job['profileSha256'] == manifest['profileSha256'], 'foreign prepared job')
        if job['kind'] == 1:
            coins = trace.contexts[height, job['txIndex']]
            _strict_equal(job['previousOutputs'], [dict(value=c.output[0], scriptPubKey=c.output[1].hex())
                                                  for c in coins], 'ordered resolved inputs')


def _execute(provider, worker, jobs, block, trace, manifest, *, invalid=False, anchor_provider=None):
    height = jobs[0]['height']
    _check_jobs(jobs, block, height, manifest, trace)
    if anchor_provider is not None and any(job['kind'] == 8 for job in jobs):
        alternate = _project(anchor_provider, trace.blocks[height].raw, trace.blocks[height])
        _strict_equal(alternate, block, 'cross-era original projection')
    receipts = []
    pos = 0
    while pos < len(jobs):
        selected = anchor_provider if anchor_provider is not None and jobs[pos]['kind'] == 8 else provider
        end = pos + 1
        while end < len(jobs) and (anchor_provider if anchor_provider is not None and
                                    jobs[end]['kind'] == 8 else provider) is selected:
            end += 1
        reply, _ = selected.call(dict(**SCHEMA, command='execute', jobs=jobs[pos:end]))
        require(reply.get('outcome') == 'ok' and isinstance(reply.get('receipts'), list), 'native execute failed')
        batch = reply['receipts']
        selected.jobs_submitted += end - pos
        selected.receipts_observed += len(batch)
        receipts.extend(batch)
        if len(batch) != end - pos or any(not item['ok'] for item in batch):
            break
        pos = end
    target = next((i for i, j in enumerate(jobs) if j['kind'] == 1 and j['txIndex'] == 2), None)
    count = target + 1 if invalid else len(jobs)
    require(len(receipts) == count, 'wrong native receipt prefix')
    for i, (receipt, job) in enumerate(zip(receipts, jobs, strict=False)):
        require(receipt['job'] == job and receipt['ok'] is not (invalid and i == target) and
                receipt['code'] == ('script' if invalid and i == target else 'ok'), 'foreign native receipt')
    if height:
        worker.jobs_submitted += len(jobs)
        worker.receipts_observed += len(receipts)
    if not invalid and height:
        source_counts(trace, height, receipts, block)
    return receipts


def _input_expectations(trace, consensus, height, job):
    ordinal = job['txIndex']
    tx = trace.blocks[height].transactions[ordinal]
    epoch = expected.branch(consensus['activations'], height)
    version = 2 if tx.format == 'effective-v2' else tx.version
    result = dict(job=job, version=version, branch=epoch, inputs=[])
    messages = []
    if not tx.coinbase and tx.inputs:
        if tx.format in ('v5', 'v6'):
            case = expected.modern_occurrence(trace, consensus, height, ordinal)
        else:
            case, messages = expected.occurrence(trace, consensus, height, ordinal)
        result['inputs'] = [dict(inputIndex=x['inputIndex'], events=x['events']) for x in case['inputs']]
    return result, messages


def _check_script(row, receipts, trace, consensus, height):
    sources, hashes = [], []
    for receipt in receipts:
        if receipt['job']['kind'] == 1:
            source, messages = _input_expectations(trace, consensus, height, receipt['job'])
            sources.append(source)
            hashes.append(messages)
    actual = row['scriptTrace']
    require(len(actual) == len(sources), 'missing old-format transaction trace')
    for got, want, messages in zip(actual, sources, hashes, strict=True):
        require(set(got) == {'job', 'version', 'branch', 'inputs'}, 'foreign Script trace field')
        _strict_equal({k: got[k] for k in ('job', 'version', 'branch')},
                      {k: want[k] for k in ('job', 'version', 'branch')}, 'old transaction association')
        require(len(got['inputs']) == len(want['inputs']), 'wrong input trace inventory')
        for inp, target in zip(got['inputs'], want['inputs'], strict=True):
            selected = [m for m in messages if m['inputIndex'] == target['inputIndex']]
            if want['version'] <= 2:
                trials = [event for event in target['events'] if event['kind'] == 'verify']
                sha_events = [dict(kind='hash', algorithm='hash256', input=message['preimage'],
                                   output=message['digest'],
                                   **{k: event[k] for k in ('phase', 'program', 'pc', 'ordinal', 'opcode')})
                              for message, event in zip(selected, trials, strict=True)]
                target = dict(target, sha256d=sha_events)
            _strict_equal(inp, target, 'exact input Script and signing-hash trace')
    check = row['scriptCheck']
    require(check['pure'] == check['staged'] == 'ok' and check['consumed'] == len(check['batches']),
            'pure/staged Script consumer did not accept all replies')
    groups, old_replies = [], []
    for batch in check['batches']:
        require(batch, 'empty ZIP signing batch')
        for item in batch:
            request = item['request']
            require(request['job'] == row['request']['job'], 'foreign ZIP job')
            digest = hashlib.blake2b(bytes.fromhex(request['input']), digest_size=32,
                                     person=bytes.fromhex(request['personalization'])).hexdigest()
            require(item['digest'] == digest, 'foreign ZIP primitive result')
            scope = (request['occurrence'], request['index'], request['request'], request.get('version'))
            if not groups or groups[-1][0] != scope:
                groups.append((scope, []))
            groups[-1][1].append(digest)
            if request.get('version') in (3, 4):
                old_replies.append(item)
    trials = [(source['job']['txIndex'], inp['inputIndex'], 4 + (inp['inputIndex'] + k) ** 2 + inp['inputIndex'],
               None if source['version'] == 5 else source['version'], event['digest'])
              for source in sources if source['version'] in (3, 4, 5, 6)
              for inp in source['inputs'] for k, event in enumerate(inp['events']) if event['kind'] == 'verify']
    require([(*scope, replies[-1]) for scope, replies in groups] == trials,
            'ZIP signing demands differ from actual VM trials')
    expected_replies = []
    for source in sources:
        version = source['version']
        if version not in (3, 4):
            continue
        tx = trace.blocks[height].transactions[source['job']['txIndex']]
        raw = trace.blocks[height].raw[slice(*tx.interval)]
        ref = expected.signing.zip143 if version == 3 else expected.signing.zip243
        for inp in source['inputs']:
            index = inp['inputIndex']
            amount = source['job']['previousOutputs'][index]['value']
            for k, event in enumerate(inp['events']):
                if event['kind'] != 'verify':
                    continue
                context = ref.transparent(source['branch'], event['tag'], index,
                                          bytes.fromhex(event['program']), amount)
                plan = ref.reference(raw, context)
                ordinal = 4 + (index + k) ** 2 + index
                for item in [*plan['components'], plan['final']]:
                    request = {key: item[key] for key in ('stage', 'index', 'personalization', 'input')}
                    request.update(job=row['request']['job'], occurrence=source['job']['txIndex'],
                                   request=ordinal, version=version)
                    expected_replies.append(dict(request=request, digest=item['digest']))
    _strict_equal(old_replies, expected_replies, 'exact ZIP143/243 component and final requests')


def _retirement_oracle(report, original, raw, version, height, reason):
    files = report['retirement'][str(version)]
    inp = records(_get(files['input']).read_bytes())
    out = records(_get(files['output']).read_bytes())
    require(len(inp) == len(out) == height + 2, 'incomplete retirement source oracle')
    for h in range(1, height):
        _strict_equal(inp[h-1], dict(**SCHEMA, command='validate', rawBlock=original[h].hex(), commit=True),
                      'retirement oracle prefix')
        require(out[h-1].get('outcome') == 'accepted' and out[h-1].get('height') == h,
                'retirement source prefix rejected')
    _strict_equal(inp[height-1], dict(**SCHEMA, command='validate', rawBlock=raw.hex(), commit=False),
                  'retirement oracle candidate')
    require(out[height-1].get('outcome') == 'rejected' and out[height-1].get('stage') == 'TestBlockValidity' and
            out[height-1].get('code') == reason, 'wrong source retirement refusal')
    _strict_equal(inp[height], dict(**SCHEMA, command='validate', rawBlock=original[height].hex(), commit=True),
                  'retirement oracle retry')
    require(out[height].get('outcome') == 'accepted' and out[height].get('height') == height,
            'source retirement retry failed')
    _strict_equal(inp[-1], dict(**SCHEMA, command='close'), 'retirement oracle close')
    require(out[-1].get('outcome') == 'closed', 'retirement oracle did not close')
    _get(files['command']); _get(files['stderr'])


def _oracle(report, original, valid, invalid):
    inp = records(_get(report['oracle']['input']).read_bytes())
    out = records(_get(report['oracle']['output']).read_bytes())
    require(len(inp) == len(out) == builder.HEIGHT + 2, 'incomplete pinned source oracle')
    for h in range(1, builder.HEIGHT):
        _strict_equal(inp[h-1], dict(**SCHEMA, command='validate', rawBlock=original[h].hex(), commit=True), 'oracle prefix')
        require(out[h-1].get('outcome') == 'accepted' and out[h-1].get('height') == h, 'source prefix rejected')
    for n, raw, commit in ((builder.HEIGHT-1, invalid, False), (builder.HEIGHT, valid, True)):
        _strict_equal(inp[n], dict(**SCHEMA, command='validate', rawBlock=raw.hex(), commit=commit), 'oracle sibling')
    require(out[builder.HEIGHT-1].get('outcome') == 'rejected' and
            out[builder.HEIGHT-1].get('stage') == 'TestBlockValidity' and
            'mandatory-script-verify-flag-failed' in out[builder.HEIGHT-1].get('code', ''), 'source invalid rejection')
    require(out[builder.HEIGHT].get('outcome') == 'accepted' and
            out[builder.HEIGHT].get('blockHash') == read_original(valid).block_hash, 'source valid acceptance')
    _strict_equal(inp[-1], dict(**SCHEMA, command='close'), 'source oracle close')
    require(out[-1].get('outcome') == 'closed', 'source oracle did not close')
    _get(report['oracle']['command']); _get(report['oracle']['stderr'])


def schedule(report, io):
    for entry in report['dependencies']:
        _get(entry)
    corpus, profile = Path(report['corpus']), Path(report['profile'])
    manifest, index, blocks, consensus, trace = expected.load(corpus, profile, 'fast', LAST)
    valid, _ = builder.build(corpus, profile)
    invalid, _ = builder.build(corpus, profile, wrong_key=True)
    _strict_equal(_get(report['valid']).read_bytes(), valid, 'signed V1 candidate')
    _strict_equal(_get(report['invalid']).read_bytes(), invalid, 'invalid V1 candidate')
    _oracle(report, blocks, valid, invalid)
    retired = {}
    for version, height, reason in ((1, 105, 'tx-overwinter-active'),
                                    (2, 105, 'tx-overwinter-active'),
                                    (3, 110, 'bad-sapling-tx-version-group-id')):
        raw, _ = builder.build_retired(corpus, profile, version)
        _strict_equal(_get(report['retirement'][str(version)]['candidate']).read_bytes(), raw,
                      'retirement candidate bytes')
        _retirement_oracle(report, blocks, raw, version, height, reason)
        retired.setdefault(height, []).append((version, raw))
    def sibling(raw):
        return replay_original([*blocks[:builder.HEIGHT], raw], genesis=blocks[0],
                               maturity=consensus['subsidy']['coinbaseMaturity'], max_money=consensus['subsidy']['maxMoney'])
    valid_trace, invalid_trace = sibling(valid), sibling(invalid)
    ex = report['executables']
    for entry in ex.values(): _get(entry)
    path = lambda key: ex[key]['path']
    env = {**os.environ, 'ZPOON_HISTORY_BLAKE2B': path('blake')}
    received = manifest['receivedAt']
    frames, finals, projected_prefix = [], {}, []
    with (io.session('worker', [path('worker')], env=env) as worker,
          io.session('legacy', _provider_args(path('legacy'), profile, report['params'], path('env'))) as legacy,
          io.session('modern', _provider_args(path('modern'), profile, report['params'], path('env'))) as modern):
        for provider in (legacy, modern):
            hello, _ = provider.call(dict(**SCHEMA, command='hello'))
            require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == manifest['profileSha256'],
                    'foreign era provider')
        genesis = _project(legacy, blocks[0], trace.blocks[0])
        job = dict(kind=0, height=0, parentHash=genesis['parentHash'], blockHash=index[0]['blockHash'],
                   rawSha256=index[0]['rawSha256'], profileSha256=manifest['profileSha256'], txIndex=0,
                   joinSplitIndex=0, previousOutputs=[], sproutFrontier='', saplingFrontier='',
                   sproutAnchorTrees=[], history=None)
        receipts = _execute(legacy, worker, [job], genesis, trace, manifest)
        init = dict(**SCHEMA, command='initialize', profileId=manifest['profileId'],
                    profileSha256=manifest['profileSha256'], consensus=consensus,
                    zebraCompatible=json.loads(profile.read_bytes())['network']['zebraCompatible'],
                    block=genesis, receipt=receipts[0])
        initial, _ = worker.call(init)
        require(initial.get('outcome') == 'initialized' and initial.get('height') == 0, 'genesis initialization failed')
        for height in range(1, LAST+1):
            provider = legacy if height < consensus['activations']['sapling'] else modern
            for version, raw in retired.get(height, []):
                retired_projection = _project(provider, raw, read_original(raw))
                refused, _ = worker.call(dict(**SCHEMA, command='prepare', block=retired_projection, receivedAt=received))
                require(refused.get('outcome') == 'rejected' and refused.get('stage') == 'prepare' and
                        refused.get('reasonCode') == 'transaction_version',
                        f'H{height}: retired V{version} format prepared or failed at the wrong stage')
            block = _project(provider, blocks[height], trace.blocks[height])
            planned, _ = worker.call(dict(**SCHEMA, command='prepare', block=block, receivedAt=received))
            require(planned.get('outcome') == 'prepared', f'H{height}: prepare refused')
            receipts = _execute(provider, worker, planned['jobs'], block, trace, manifest,
                                anchor_provider=modern if provider is legacy else None)
            final = dict(**SCHEMA, command='finalize', receipts=receipts)
            answer, _ = worker.call(final)
            require(answer.get('outcome') == 'accepted' and answer.get('blockHash') == index[height]['blockHash'],
                    f'H{height}: native/worker history rejected')
            finals[height] = final
            if height < builder.HEIGHT:
                projected_prefix.append((block, final))
            frames.append(dict(request=source_request(f'original-{height}', len(frames)+1, blocks[height]),
                               receivedAt=received, finalize=final))
        with io.session('fork-worker', [path('worker')], env=env) as fork:
            _strict_equal(fork.call(init)[0], initial, 'fork initialization')
            for h, (block, final) in enumerate(projected_prefix, 1):
                plan, _ = fork.call(dict(**SCHEMA, command='prepare', block=block, receivedAt=received))
                require(plan.get('outcome') == 'prepared' and plan['jobs'] == [x['job'] for x in final['receipts']],
                        'fork prefix jobs differ')
                fork.jobs_submitted += len(plan['jobs']); fork.receipts_observed += len(final['receipts'])
                result, _ = fork.call(final)
                require(result.get('outcome') == 'accepted' and result.get('height') == h, 'fork prefix rejected')
            siblings = []
            for label, raw, ancestry, bad in (('invalid', invalid, invalid_trace, True),
                                              ('valid', valid, valid_trace, False)):
                block = _project(legacy, raw, ancestry.blocks[-1])
                plan, _ = fork.call(dict(**SCHEMA, command='prepare', block=block, receivedAt=received))
                require(plan.get('outcome') == 'prepared', label + ': sibling not prepared')
                receipts = _execute(legacy, fork, plan['jobs'], block, ancestry, manifest, invalid=bad,
                                    anchor_provider=modern)
                final = dict(**SCHEMA, command='finalize', receipts=receipts)
                result, _ = fork.call(final)
                if bad:
                    require(result.get('outcome') == 'rejected' and result.get('reasonCode') == 'native_invalid',
                            'invalid sibling not rejected')
                else:
                    require(result.get('outcome') == 'accepted' and result.get('blockHash') == ancestry.blocks[-1].block_hash,
                            'valid sibling not accepted after rejection')
                siblings.append(dict(request=source_request('sibling-'+label, builder.HEIGHT+len(siblings), raw),
                                     receivedAt=received, finalize=final))
    init_path = io.artifact('initialize.jsonl', wire(init))
    command = [path('probe'), path('sha'), path('blake'), '--script-history', str(init_path), '--note-tree', path('native')]
    rows = io.probe('original-history', command, frames, [init_path])
    require(len(rows) == len(frames)+1 and rows[0]['initialization'] == initial, 'incomplete original checked history')
    state = rows[0]['installed']
    for height, (frame, row) in enumerate(zip(frames, rows[1:], strict=True), 1):
        _strict_equal([row['request'], row['before']], [frame['request'], state], 'original checked parent')
        require(row.get('status') == 'ok' and row['installed']['tip'] == trace.blocks[height].block_hash,
                f'H{height}: actual checked route refused')
        _strict_equal(row['preparedJobs'], [r['job'] for r in finals[height]['receipts']], 'checked prepared jobs')
        _check_script(row, finals[height]['receipts'], trace, consensus, height)
        state = row['installed']
    retirement_frames = []
    for height, frame in enumerate(frames, 1):
        for version, raw in retired.get(height, []):
            retirement_frames.append(dict(request=source_request(f'retired-v{version}', len(retirement_frames)+1, raw),
                                          receivedAt=received, finalize=dict(**SCHEMA, command='finalize', receipts=[])))
        copied = deepcopy(frame)
        copied['request']['job'] = len(retirement_frames)+1
        retirement_frames.append(copied)
    retirement_rows = io.probe('retirement-history', command, retirement_frames, [init_path])
    require(len(retirement_rows) == len(retirement_frames)+1, 'incomplete retirement replay')
    retained = retirement_rows[0]['installed']
    for frame, row in zip(retirement_frames, retirement_rows[1:], strict=True):
        _strict_equal(row['before'], retained, 'retirement replay parent')
        if frame['request']['id'].startswith('retired-'):
            require(row.get('status') == 'refused' and row.get('kind') == 'prepare' and
                    row.get('code') == 'transaction-version' and row.get('retained') is True and
                    row['installed'] == retained, 'retired format was admitted or failed at the wrong stage')
        else:
            require(row.get('status') == 'ok', 'healthy retirement continuation refused')
            retained = row['installed']

    fork_frames = frames[:builder.HEIGHT-1] + siblings
    fork_rows = io.probe('sibling-history', command, fork_frames, [init_path])
    require(len(fork_rows) == len(fork_frames)+1 and fork_rows[:builder.HEIGHT] == rows[:builder.HEIGHT],
            'sibling did not replay the exact checked prefix')
    rejected, accepted = fork_rows[-2:]
    require(rejected.get('status') == 'refused' and rejected.get('retained') is True and
            rejected['installed'] == rejected['before'] and rejected['scriptCheck'] is None,
            'invalid sibling published or bypassed native failure')
    require(accepted.get('status') == 'ok' and accepted['before'] == rejected['installed'] and
            accepted['installed']['tip'] == valid_trace.blocks[-1].block_hash, 'valid sibling retry failed')
    _check_script(accepted, siblings[1]['finalize']['receipts'], valid_trace, consensus, builder.HEIGHT)
    branch_commands = [dict(op='advance', generation=h-1, blocks=[frames[h-1]], observe=False)
                       for h in range(1, builder.HEIGHT+1)]
    branch_commands += [dict(op='switch', generation=builder.HEIGHT, blocks=[siblings[1]], undo=[builder.HEIGHT], observe=True),
                        dict(op='switch', generation=builder.HEIGHT+1, blocks=[siblings[0]], undo=[builder.HEIGHT+1], observe=True),
                        dict(op='switch', generation=builder.HEIGHT+2, blocks=[frames[builder.HEIGHT-1]], undo=[builder.HEIGHT+1], observe=True)]
    branch_command = [path('branch'), path('sha'), path('blake'), path('native'), str(init_path), 'native']
    branch_rows = io.probe('retained-branch', branch_command, branch_commands, [init_path])
    require(len(branch_rows) == len(branch_commands)+1 and branch_rows[0].get('status') == 'initialized',
            'retained branch initialization failed')
    for h, row in enumerate(branch_rows[1:builder.HEIGHT+1], 1):
        require(row.get('status') == 'ok' and row.get('height') == h, 'retained original failed')
    a, b, c = branch_rows[-3:]
    require(a.get('status') == 'ok' and a.get('tip') == valid_trace.blocks[-1].block_hash and
            b.get('status') == 'refused' and b.get('tip') == a['tip'] and
            c.get('status') == 'ok' and c.get('tip') == trace.blocks[builder.HEIGHT].block_hash,
            'retained switch/rejection/retry failed')
    return {'originalThrough': LAST, 'selected': [101, 105, 110], 'v1Height': builder.HEIGHT,
            'sameBlockOrigin': [builder.HEIGHT, 1, 1, 0], 'validBlock': valid_trace.blocks[-1].block_hash,
            'retired': [1, 2, 3]}


def run(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    corpus, profile = args.corpus.resolve(strict=True), args.profile.resolve(strict=True)
    index = [json.loads(x) for x in (corpus / 'prefix.index.jsonl').read_bytes().splitlines()]
    deps = [corpus/'manifest.json', corpus/'prefix.index.jsonl', profile,
            *[corpus/x['path'] for x in index[:LAST+1]],
            *[args.params/p['name'] for p in json.loads(profile.read_bytes())['parameters']],
            *source_dependencies()]
    ex = {key: identity(getattr(args, key).resolve(strict=True), executable=key != 'env')
          for key in ('worker', 'probe', 'branch', 'legacy', 'modern', 'native', 'sha', 'blake', 'env', 'fhs')}
    report = dict(corpus=str(corpus), profile=str(profile), params=str(args.params.resolve(strict=True)),
                  dependencies=[identity(x.resolve(strict=True)) for x in deps], executables=ex,
                  valid=identity(args.valid.resolve(strict=True)), invalid=identity(args.invalid.resolve(strict=True)),
                  oracle={key: identity((args.oracle / name).resolve(strict=True)) for key, name in
                          (('input', 'source-oracle-input.jsonl'), ('output', 'source-oracle-output.jsonl'),
                           ('command', 'source-oracle-command.log'), ('stderr', 'source-oracle-stderr.log'))},
                  retirement={str(v): {key: identity((args.oracle / f'retired-v{v}{suffix}').resolve(strict=True))
                                       for key, suffix in (('candidate', '.raw'), ('input', '-oracle-input.jsonl'),
                                                           ('output', '-oracle-output.jsonl'),
                                                           ('command', '-oracle-command.log'),
                                                           ('stderr', '-oracle-stderr.log'))} for v in (1, 2, 3)})
    io = Exchanges(ROOT, output, probe_timeout=3600)
    report['result'] = schedule(report, io)
    report.update(sessions=io.sessions, probes=io.probes)
    (output/'report.json').write_bytes(wire(report))
    return report['result']


def check(output):
    output = output.resolve(strict=True)
    report, = records((output/'report.json').read_bytes())
    io = Replay(ROOT, output, report, lambda p: Path(p))
    result = schedule(report, io)
    _strict_equal(result, report['result'], 'history replay result')
    require(len(io.sessions) == len(report['sessions']) and len(io.probes) == len(report['probes']),
            'unused saved exchange')
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=('run', 'check'))
    p.add_argument('--output', type=Path, required=True)
    for name in ('corpus', 'profile', 'params', 'valid', 'invalid', 'oracle', 'worker', 'probe', 'branch',
                 'legacy', 'modern', 'native', 'sha', 'blake', 'env', 'fhs'):
        p.add_argument('--' + name, type=Path)
    args = p.parse_args()
    if args.mode == 'run':
        for key in ('corpus', 'profile', 'params', 'valid', 'invalid', 'oracle', 'worker', 'probe', 'branch',
                    'legacy', 'modern', 'native', 'sha', 'blake', 'env', 'fhs'):
            if getattr(args, key) is None:
                p.error('--' + key + ' is required for run')
        result = run(args)
    else:
        result = check(args.output)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
