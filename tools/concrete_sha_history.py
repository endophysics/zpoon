#!/usr/bin/env python3
"""Run and reconsume a paired genuine mixed-history SHA/BLAKE campaign.

The detached check reconsumes retained inputs, outputs and wire observations; it
never executes a provider or claims to reconstruct the original executable.
"""
from __future__ import annotations

import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import concrete_blake_sessions as base
from concrete_blake_reference import check_frame
from historical_v5_bytes import _strict_equal as equal
from observations import identity, sha256, source_closure
from qualification import require

ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / 'profiles/configured-regtest-nu7.json'
CHALLENGES = ('sha-event', 'sha-batch-digest', 'sha-batch-echo', 'sha-batch-extra')
HEIGHTS = tuple(range(1, 479))
MODES = {'native': '--script-history', 'local': '--concrete-sha-history'}


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n')


def rows(path):
    return base.lines(path)


def planned(frames, mode):
    result = []
    for frame in frames:
        name = frame['request']['id']
        names = (*CHALLENGES, name) if mode == 'local' and name == 'original-300' else (name,)
        for label in names:
            request = dict(frame['request'], id=label, job=len(result) + 1)
            result.append(dict(frame, request=request, **({'challenge': label} if label in CHALLENGES else {})))
    return result


def monitor():
    """The executable interposer distinguishes one-shot SHA from BLAKE/Script."""
    channel = os.environ['ZPOON_SHA_MONITOR_CHANNEL']
    wire = os.environ['ZPOON_SHA_MONITOR_WIRE']
    native = os.environ['ZPOON_SHA_MONITOR_NATIVE']
    args = sys.argv[1:]
    if channel == 'sha':
        require(not args, 'unexpected SHA provider arguments')
        request = sys.stdin.buffer.read()
        entry = {'channel': 'sha', 'requests': json.loads(request)}
        if os.environ.get('ZPOON_SHA_MONITOR_TRAP') == '1':
            with open(wire, 'ab') as log:
                log.write((json.dumps(entry, separators=(',', ':')) + '\n').encode())
            return 78
        child = subprocess.run([native], input=request, stdout=subprocess.PIPE, stderr=sys.stderr.buffer)
        entry['replies'] = json.loads(child.stdout) if child.returncode == 0 else None
        with open(wire, 'ab') as log:
            log.write((json.dumps(entry, separators=(',', ':')) + '\n').encode())
        sys.stdout.buffer.write(child.stdout)
        return child.returncode
    if args in (['--note-tree-lines'], ['--sapling-tree-lines']):
        os.execv(native, [native, *args])
    kind = {(): 'batch', ('--history-lines',): 'history',
            ('--script-primitive-lines',): 'script'}[tuple(args)]
    trap = os.environ.get('ZPOON_SHA_MONITOR_TRAP') == '1'
    with open(wire, 'ab', buffering=0) as log:
        if kind == 'batch':
            log.write(b'{"channel":"batch"}\n')
            if trap:
                return 78
            os.execv(os.environ['ZPOON_SHA_MONITOR_BLAKE'], [os.environ['ZPOON_SHA_MONITOR_BLAKE']])
        child = None
        try:
            for line in sys.stdin.buffer:
                requests = json.loads(line)
                entry = dict(channel=kind, requests=requests)
                prohibited = kind == 'history' or any(
                    r['kind'] == 'blake' or (r['kind'] == 'event' and r['event']['kind'] == 'hash'
                    and r['event']['algorithm'] in ('sha256', 'hash256', 'hash160')) for r in requests)
                if trap and prohibited:
                    log.write((json.dumps(entry, separators=(',', ':')) + '\n').encode())
                    return 78
                if child is None:
                    provider = native if kind == 'script' else os.environ['ZPOON_SHA_MONITOR_BLAKE']
                    child = subprocess.Popen([provider, *args], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
                child.stdin.write(line)
                child.stdin.flush()
                answer = child.stdout.readline()
                entry['replies'] = json.loads(answer)
                log.write((json.dumps(entry, separators=(',', ':')) + '\n').encode())
                sys.stdout.buffer.write(answer)
                sys.stdout.buffer.flush()
        finally:
            if child is not None:
                child.stdin.close()
                child.wait()
    return 0


def unjob(value):
    if isinstance(value, dict):
        return {k: (0 if k == 'job' and type(v) is int else unjob(v)) for k, v in value.items()}
    if isinstance(value, list):
        return [unjob(v) for v in value]
    return value


def script_stage(pending):
    context = pending['context']
    if 'trial' in context:
        require(pending['event']['algorithm'] == 'hash256' and context['version'] in (1, 2),
                'invalid legacy signing demand')
        return 'script:signing-v' + str(context['version'])
    return 'script:' + pending['event']['algorithm']


def event_wire(pending, result, mode):
    event = pending['event']
    if mode == 'local' and event['kind'] == 'hash':
        if event['algorithm'] in ('sha256', 'hash256'):
            return None
        if event['algorithm'] == 'hash160':
            pending = deepcopy(pending)
            pending['event']['algorithm'] = 'ripemd160'
            pending['event']['input'] = hashlib.sha256(bytes.fromhex(event['input'])).hexdigest()
    return dict(channel='script', requests=[pending], replies=[dict(request=pending, result=result)])


def wire(row, mode, stream, sha_stream, counts):
    job = row['request']['job']
    general = [b for b in row['trace'] if b['requests'] and 'personalization' in b['requests'][0]]
    sha = [b for b in row['trace'] if b['requests'] and 'personalization' not in b['requests'][0]]
    for batch in sha:
        for request, reply in zip(batch['requests'], batch['replies'], strict=True):
            equal(reply, dict(request, digest=hashlib.sha256(bytes.fromhex(request['input'])).hexdigest()),
                  'SHA input/digest association')
            counts[(request['stage'], len(bytes.fromhex(request['input'])))] += 1
        if mode == 'native':
            equal(next(sha_stream, None), dict(channel='sha', **batch), f'SHA wire job {job}')
    def consume(expected):
        equal(next(stream, None), expected, f'{mode} wire job {job}')
    if mode == 'native':
        for batch in general:
            if batch['requests'][0]['stage'] != 'blockCommitment':
                consume(dict(channel='batch'))
    check = row['scriptCheck']
    if check:
        batches = iter(check['batches'])
        for pending, result in base._events(check['checked'], job):
            event = pending['event']
            if event['kind'] == 'hash':
                raw = bytes.fromhex(event['input'])
                counts[(script_stage(pending), len(raw))] += 1
                if event['algorithm'] in ('sha256', 'hash256', 'hash160'):
                    digest = hashlib.sha256(raw).digest()
                    if event['algorithm'] == 'hash256':
                        digest = hashlib.sha256(digest).digest()
                    elif event['algorithm'] == 'hash160':
                        digest = hashlib.new('ripemd160', digest).digest()
                    equal(result, digest.hex(), 'script exact digest chain')
            if event['kind'] == 'verify':
                counts[('ecdsa', 32)] += 1
                if mode == 'native' and pending['context']['version'] >= 3:
                    while True:
                        batch = next(batches, None)
                        require(batch, 'missing Script signing batch')
                        requests, replies = base._external(batch)
                        consume(dict(channel='script', requests=requests,
                                     replies=[dict(request=r, result=v) for r, v in zip(requests, replies, strict=True)]))
                        if batch[-1]['request']['stage'] in ('final', 'v5Signature', 'v6Signature'):
                            equal(batch[-1]['digest'], event['digest'], 'ECDSA digest association')
                            break
            call = event_wire(pending, result, mode)
            if call is not None:
                consume(call)
        if mode == 'native':
            require(next(batches, None) is None, 'surplus Script signing batches')
    if mode == 'native':
        for batch in general:
            if batch['requests'][0]['stage'] == 'blockCommitment':
                consume(dict(channel='batch'))
        for _ in row['saplingTrace']:
            consume(dict(channel='batch'))
        for step in row['historyTrace']:
            consume(dict(channel='history', requests=[step['request']], replies=step['replies']))


def check_challenge(row, frame, healthy):
    name = frame['challenge']
    equal((row['status'], row['retained'], row['kind'], row['code']),
          ('refused', True, 'association', 'script-local-sha' if name == 'sha-event' else 'sha-local-replay'),
          name + ' classification')
    equal(row['installed'], row['before'], name + ' retained state')
    if name == 'sha-event':
        detail = row['detail']
        if isinstance(detail, str):
            detail = json.loads(detail)
        original, retained = detail['original'], detail['retained']
        expected = deepcopy(original)
        changed = False
        for receipt in expected:
            for current in receipt['inputs']:
                for event in current['events']:
                    if not changed and event['kind'] == 'hash' and event['algorithm'] in ('sha256', 'hash256', 'hash160'):
                        digest = bytes.fromhex(event['output'])
                        require(bool(digest), 'empty SHA event output')
                        event['output'] = (bytes([digest[0] ^ 1]) + digest[1:]).hex()
                        changed = True
        require(changed, 'SHA event challenge did not reach a hash')
        equal(retained, expected, 'SHA event exact retained mutation')
        equal(unjob(original), unjob(healthy['scriptCheck']['checked']), 'original Script capture')
        require(not row['historyTrace'] and not row['noteTreeTrace'], 'SHA event reached later work')
    else:
        altered = next((b for b in row['trace'] if b['requests'] and 'personalization' not in b['requests'][0]), None)
        correct = next((b for b in healthy['trace'] if b['requests'] and 'personalization' not in b['requests'][0]), None)
        require(altered is not None and correct is not None, 'missing SHA replay batch')
        expected = deepcopy(correct)
        for request in expected['requests']:
            request['job'] = row['request']['job']
        for reply in expected['replies']:
            reply['job'] = row['request']['job']
        if name == 'sha-batch-digest':
            raw = bytes.fromhex(expected['replies'][0]['digest'])
            expected['replies'][0]['digest'] = (bytes([raw[0] ^ 1]) + raw[1:]).hex()
        elif name == 'sha-batch-echo':
            expected['replies'][0]['index'] += 1
        else:
            expected['replies'].append(deepcopy(expected['replies'][0]))
        equal(altered, expected, name + ' exact tampering')
        require(row['preparedJobs'] is None and not row['historyTrace'] and not row['noteTreeTrace'],
                name + ' reached post-preparation work')


def operation_records(output):
    """Expose the exact call coordinates and raw SHA chain behind each observation."""
    for mode in MODES:
        for row in rows(output / f'{mode}.stdout.log'):
            if 'request' not in row:
                continue
            name, job = row['request']['id'], row['request']['job']
            for batch in row['trace']:
                if not batch['requests'] or 'personalization' in batch['requests'][0]:
                    continue
                for index, request in enumerate(batch['requests']):
                    replies = batch['replies']
                    yield dict(mode=mode, case=name, provider='sha-executable' if mode == 'native' else 'local-sha',
                               job=job, stage=request['stage'], index=request['index'],
                               input=request['input'], inputBytes=len(bytes.fromhex(request['input'])),
                               reply=replies[index] if index < len(replies) else None)
                for reply in batch['replies'][len(batch['requests']):]:
                    yield dict(mode=mode, case=name, provider='extra-reply', job=job, reply=reply)
            check = row.get('scriptCheck')
            if name == 'sha-event':
                detail = row['detail']
                if isinstance(detail, str):
                    detail = json.loads(detail)
                checked = detail['original']
            else:
                checked = check['checked'] if check else []
            for pending, result in base._events(checked, job):
                event = pending['event']
                if event['kind'] != 'hash':
                    continue
                raw = bytes.fromhex(event['input'])
                algorithm = event['algorithm']
                first = hashlib.sha256(raw).digest() if algorithm in ('sha256', 'hash256', 'hash160') else None
                dispatch = ('script-provider' if mode == 'native' or algorithm not in ('sha256', 'hash256', 'hash160')
                            else 'local-sha+provider-ripemd160' if algorithm == 'hash160' else 'local-sha')
                yield dict(mode=mode, case=name, provider=dispatch, context=pending['context'],
                           stage=script_stage(pending), input=event['input'], inputBytes=len(raw),
                           shaFirst=first.hex() if first is not None else None, result=result)


def coverage(counts):
    """Account for installed-state observations, not standalone campaigns."""
    stages = {
        'blockFingerprint': ('blockFingerprint',),
        'headerFirst': ('blockHeader:first',),
        'headerSecond': ('blockHeader:second',),
        'transactionFirst': ('transactions:first',),
        'transactionSecond': ('transactions:second',),
        'merkleFirst': tuple(stage for stage, _ in counts if stage.startswith('merkle:') and stage.endswith(':first')),
        'merkleSecond': tuple(stage for stage, _ in counts if stage.startswith('merkle:') and stage.endswith(':second')),
        'scriptHash160': ('script:hash160',),
        'ecdsa': ('ecdsa',),
        'scriptSha256': ('script:sha256',),
        'scriptHash256': ('script:hash256',),
        'legacySigning': ('script:signing-v1', 'script:signing-v2'),
        'scriptSha1': ('script:sha1',),
        'scriptRipemd160': ('script:ripemd160',),
    }
    promised = {'blockFingerprint', 'headerFirst', 'headerSecond', 'transactionFirst', 'transactionSecond',
                'merkleFirst', 'merkleSecond', 'scriptHash160', 'ecdsa'}
    families = {name: dict(promised=name in promised,
                           count=sum(value for (stage, _), value in counts.items() if stage in names))
                for name, names in stages.items()}
    for name in promised:
        require(families[name]['count'] > 0, 'missing installed-state family ' + name)
    return {'installedState': families,
            'standalone': 'not inferred from installed-state history'}


def check_timing(row):
    total = row.get('totalValidationNanos')
    staged = row['stepNanos']
    require(type(total) is int and total >= staged, 'invalid total validation interval')
    expected = ('accepted-replayed-published' if row['status'] == 'ok'
                else 'staged-refused-retained')
    equal(row.get('timingClassification'), expected, 'timing classification')


def inspect(output, frames):
    results = {}
    for mode in MODES:
        actor, transport, sha_transport = (iter(rows(output / f'{mode}.{suffix}'))
                                           for suffix in ('stdout.log', 'wire.jsonl', 'sha-wire.jsonl'))
        genesis = next(actor)
        equal(genesis['blakeMode'], 'native' if mode == 'native' else 'local', 'BLAKE selection')
        equal(genesis['auditHeights'], list(HEIGHTS), 'audit selection')
        require(('shaMode' not in genesis) if mode == 'native' else genesis.get('shaMode') == 'local', 'SHA selection')
        state, modern = genesis['installed'], genesis['modern']
        init, = rows(output / 'initialize.jsonl')
        equal(init['profileSha256'], sha256(PROFILE), 'profile identity')
        equal((state['height'], state['tip'], state['profileSha256']),
              (0, init['block']['hash'], init['profileSha256']), 'genesis state')
        keys = {'saplingAnchors': {state['saplingTree']['root']}, 'saplingNullifiers': set()}
        prior_full, observed, controls = None, {}, []
        note_job = 0
        counts = Counter()
        for frame, recorded, row in zip(planned(frames, mode), rows(output / f'{mode}.input.jsonl'), actor, strict=True):
            equal(recorded, frame, 'original input binding')
            name = frame['request']['id']
            equal(row['request'], frame['request'], name + ' request')
            equal(row['receivedAt'], frame['receivedAt'], name + ' time')
            equal(row['before'], state, name + ' parent state')
            equal(row['blakeMode'], 'native' if mode == 'native' else 'local', name + ' BLAKE selection')
            equal(row['auditHeights'], list(HEIGHTS), name + ' audit selection')
            require(('shaMode' not in row) if mode == 'native' else row.get('shaMode') == 'local', name + ' SHA selection')
            require(row['provider'] == 'lean-staged' and type(row['stepNanos']) is int and row['stepNanos'] > 0,
                    name + ' missing live step')
            height = state['height'] + 1
            # Every attempt takes a validation job. Only finish allocates a
            # note job; retained Script corruption is after that allocation.
            if name not in CHALLENGES or name == 'sha-event':
                note_job += 1
            for step in row['noteTreeTrace']:
                equal(step['request']['job'], note_job, name + ' modern note job')
                reply, = step['replies']
                equal(reply['request'], step['request'], name + ' modern note echo')
            if mode == 'local':
                check_timing(row)
                expected_replay = (dict(status='ok', completionEqual=True, stateEqual=True, headerEqual=True)
                                   if row['status'] == 'ok' else dict(status='staged-refused'))
                equal(row['pureFinish'], expected_replay, name + ' pure replay')
            if name in CHALLENGES:
                require(not row['saplingTreeTrace'] and not row['saplingTrace'], name + ' reached Sapling work')
                controls.append((row, frame))
                require(row['installed'] == state and row['modern'] == modern, name + ' state changed')
                if name == 'sha-event':
                    detail = row['detail']
                    if isinstance(detail, str):
                        detail = json.loads(detail)
                    capture = dict(row, scriptCheck=dict(checked=detail['original'], batches=[]))
                    wire(capture, mode, transport, sha_transport, Counter())
            else:
                stats = check_frame(frame, row, height, note_job=note_job)
                if name == 'original-300' and mode == 'local':
                    equal([f['challenge'] for _, f in controls], list(CHALLENGES), 'challenge inventory')
                    for altered, source in controls:
                        check_challenge(altered, source, row)
                    controls.clear()
                wire(row, mode, transport, sha_transport, counts)
                observed[name] = dict(stats=stats, status=row['status'])
            if height in HEIGHTS:
                before = base._snapshot(row, 'before', paired_keys=keys)
                if prior_full is not None:
                    equal(before, prior_full, name + ' full parent continuity')
            if row['status'] == 'ok':
                keys['saplingAnchors'].add(row['installed']['saplingTree']['root'])
                keys['saplingNullifiers'].update(spend['nullifier'] for tx in row['block']['transactions']
                                                for spend in tx['saplingSpends'])
            else:
                equal(row['installed'], state, name + ' refused state')
                equal(row['modern'], modern, name + ' refused modern state')
            if height in HEIGHTS:
                after = base._snapshot(row, 'installed', paired_keys=keys)
                if row['status'] != 'ok':
                    equal(after, before, name + ' full-state retention')
                prior_full = after
            else:
                require('fullBefore' not in row and 'fullInstalled' not in row, name + ' unexpected full snapshot')
                prior_full = None
            state, modern = row['installed'], row['modern']
        require(not controls and next(transport, None) is None and next(sha_transport, None) is None,
                mode + ' surplus or missing provider calls')
        require(state['height'] == 478 and sum(v['status'] == 'ok' for v in observed.values()) == 478,
                mode + ' incomplete history')
        results[mode] = (observed, counts)
    native, local = results['native'][0], results['local'][0]
    equal(native.keys(), local.keys(), 'paired case inventory')
    fields = ('before', 'installed', 'modern', 'preparedJobs', 'trace', 'scriptTrace', 'historyTrace',
              'saplingTrace', 'saplingTreeTrace', 'noteTreeTrace', 'status', 'kind', 'code',
              'block', 'span', 'headerSpan', 'countSpan', 'occurrences', 'transactionRoot',
              'authorizationRoot', 'legacyTailMutated', 'duplicateTxids', 'combined', 'fullBefore', 'fullInstalled')
    native_rows = (r for r in rows(output / 'native.stdout.log') if 'request' in r)
    local_rows = (r for r in rows(output / 'local.stdout.log')
                  if 'request' in r and r['request']['id'] not in CHALLENGES)
    for a, b in zip(native_rows, local_rows, strict=True):
        name = a['request']['id']
        equal(name, b['request']['id'], 'paired row order')
        equal(native[name]['stats'], local[name]['stats'], name + ' source checks')
        for field in fields:
            left, right = a.get(field), b.get(field)
            if field in ('preparedJobs', 'trace', 'historyTrace', 'saplingTrace', 'saplingTreeTrace', 'noteTreeTrace'):
                left, right = unjob(left), unjob(right)
            equal(left, right, name + ' paired ' + field)
        equal(unjob(a['scriptCheck']['checked']), unjob(b['scriptCheck']['checked']),
              name + ' exact Script capture')
    equal(results['native'][1], results['local'][1], 'SHA operation inventory')
    return {'cases': len(native), 'accepted': 478, 'challenges': list(CHALLENGES),
            'coverage': coverage(results['native'][1]),
            'operations': [dict(stage=k[0], inputBytes=k[1], count=v) for k, v in sorted(results['native'][1].items())]}


def run(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    source = source_closure(ROOT)
    providers = {name: identity(getattr(args, name), executable=True)
                 for name in ('probe', 'sha_backend', 'blake_backend', 'note_tree_backend')}
    providers['python'] = identity(Path(sys.executable), executable=True)
    architectures = {name: subprocess.run(['file', '-b', item['path']], capture_output=True, text=True,
                                          check=True).stdout.strip() for name, item in providers.items()}
    for name in ('initialize.jsonl', 'script-fork.input.jsonl'):
        shutil.copyfile(args.script_capsule / 'output/history' / name, output / name)
    shutil.copyfile(args.script_capsule / 'script-vm-capsule.json', output / 'script-capsule.raw')
    frames = base.originals(output)
    wrapper = output / 'monitor'
    wrapper.write_text('#!' + sys.executable + '\nimport sys\nsys.path.insert(0, ' + repr(str(ROOT / 'tools')) +
                       ')\nfrom concrete_sha_history import monitor\nraise SystemExit(monitor())\n')
    wrapper.chmod(0o700)
    # Separate wrappers set the channel explicitly, so both program positions can be trapped.
    sha_wrapper = output / 'sha-monitor'
    sha_wrapper.write_text('#!' + sys.executable + '\nimport os,sys\nos.environ["ZPOON_SHA_MONITOR_CHANNEL"]="sha"\n'
                           'os.environ["ZPOON_SHA_MONITOR_NATIVE"]=os.environ["ZPOON_SHA_PROVIDER"]\n'
                           'os.environ["ZPOON_SHA_MONITOR_WIRE"]=os.environ["ZPOON_SHA_WIRE"]\n'
                           'sys.path.insert(0, ' + repr(str(ROOT / 'tools')) + ')\n'
                           'from concrete_sha_history import monitor\nraise SystemExit(monitor())\n')
    sha_wrapper.chmod(0o700)
    launches = []
    for mode, flag in MODES.items():
        input_path = output / f'{mode}.input.jsonl'
        with input_path.open('x') as stream:
            for frame in planned(frames, mode):
                stream.write(json.dumps(frame, separators=(',', ':')) + '\n')
        for suffix in ('wire.jsonl', 'sha-wire.jsonl'):
            (output / f'{mode}.{suffix}').touch()
        env = dict(ZPOON_SHA_MONITOR_CHANNEL='mixed', ZPOON_SHA_MONITOR_NATIVE=providers['note_tree_backend']['path'],
                   ZPOON_SHA_MONITOR_BLAKE=providers['blake_backend']['path'],
                   ZPOON_SHA_MONITOR_WIRE=str(output / f'{mode}.wire.jsonl'),
                   ZPOON_SHA_PROVIDER=providers['sha_backend']['path'], ZPOON_SHA_WIRE=str(output / f'{mode}.sha-wire.jsonl'),
                   ZPOON_SHA_MONITOR_TRAP='1' if mode == 'local' else '0')
        command = [providers['probe']['path'], str(sha_wrapper), str(wrapper), flag, str(output / 'initialize.jsonl'),
                   '--note-tree', str(wrapper), '--blake-audit', ','.join(map(str, HEIGHTS))]
        with input_path.open('rb') as stdin, (output / f'{mode}.stdout.log').open('xb') as stdout, \
             (output / f'{mode}.stderr.log').open('xb') as stderr:
            completed = subprocess.run(command, stdin=stdin, stdout=stdout, stderr=stderr,
                                       env={**os.environ, **env}, cwd=ROOT, timeout=args.timeout, check=False)
        launches.append(dict(mode=mode, argv=command, env=env, cwd=str(ROOT), exitCode=completed.returncode,
                             timeoutSeconds=args.timeout))
        require(completed.returncode == 0, mode + ' failed: see retained stderr')
    observations = inspect(output, frames)
    with (output / 'operations.jsonl').open('x') as stream:
        for record in operation_records(output):
            stream.write(json.dumps(record, sort_keys=True, separators=(',', ':')) + '\n')
    equal(source_closure(ROOT), source, 'source changed during campaign')
    for item in providers.values():
        equal(identity(Path(item['path']), executable=True), item, 'provider changed during run')
    files = [identity(p) for p in sorted(output.iterdir()) if p.is_file()]
    save(output / 'manifest.json', dict(schema=1, sourceRoot=str(ROOT), sourceSha256=source, providers=providers,
                                        architectures=architectures,
                                        scriptCapsule=identity(args.script_capsule / 'script-vm-capsule.json'),
                                        commands=launches, artifacts=files, observations=observations,
                                        detachedScope='retained inputs, outputs, wire and source checks; no executable rerun'))
    print(json.dumps(observations, sort_keys=True))


def verify(args):
    output = args.output.resolve(strict=True)
    manifest = json.loads((output / 'manifest.json').read_bytes())
    equal(manifest['schema'], 1, 'manifest schema')
    equal(source_closure(ROOT), manifest['sourceSha256'], 'reader source identity')
    names = set()
    for item in manifest['artifacts']:
        name = Path(item['path']).name
        require(name not in names and name != 'manifest.json', 'duplicate artifact')
        names.add(name)
        equal(identity(output / name) | {'path': item['path']}, item, 'retained artifact ' + name)
    equal({p.name for p in output.iterdir() if p.is_file()}, names | {'manifest.json'}, 'artifact inventory')
    providers = manifest['providers']
    equal(set(providers), {'probe', 'sha_backend', 'blake_backend', 'note_tree_backend', 'python'},
          'provider inventory')
    equal(set(manifest['architectures']), set(providers), 'provider architecture inventory')
    original = Path(manifest['artifacts'][0]['path']).parent
    for call, (mode, flag) in zip(manifest['commands'], MODES.items(), strict=True):
        expected_env = dict(ZPOON_SHA_MONITOR_CHANNEL='mixed',
                            ZPOON_SHA_MONITOR_NATIVE=providers['note_tree_backend']['path'],
                            ZPOON_SHA_MONITOR_BLAKE=providers['blake_backend']['path'],
                            ZPOON_SHA_MONITOR_WIRE=str(original / f'{mode}.wire.jsonl'),
                            ZPOON_SHA_PROVIDER=providers['sha_backend']['path'],
                            ZPOON_SHA_WIRE=str(original / f'{mode}.sha-wire.jsonl'),
                            ZPOON_SHA_MONITOR_TRAP='1' if mode == 'local' else '0')
        expected_command = [providers['probe']['path'], str(original / 'sha-monitor'), str(original / 'monitor'),
                            flag, str(original / 'initialize.jsonl'), '--note-tree', str(original / 'monitor'),
                            '--blake-audit', ','.join(map(str, HEIGHTS))]
        equal(call, dict(mode=mode, argv=expected_command, env=expected_env, cwd=manifest['sourceRoot'], exitCode=0,
                         timeoutSeconds=call['timeoutSeconds']), mode + ' original command')
        require(type(call['timeoutSeconds']) is int and call['timeoutSeconds'] > 0, 'invalid timeout')
    equal(identity(output / 'script-capsule.raw') | {'path': manifest['scriptCapsule']['path']},
          manifest['scriptCapsule'], 'original Script capsule identity')
    for expected, actual in zip(operation_records(output), rows(output / 'operations.jsonl'), strict=True):
        equal(actual, expected, 'operation record')
    equal(inspect(output, base.originals(output)), manifest['observations'], 'detached observations')
    print(json.dumps({'status': 'passed', 'scope': manifest['detachedScope'],
                      'observations': manifest['observations']}, sort_keys=True))


def main():
    if os.environ.get('ZPOON_SHA_MONITOR_CHANNEL'):
        return monitor()
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    campaign = sub.add_parser('run')
    campaign.add_argument('--output', type=Path, required=True)
    campaign.add_argument('--script-capsule', type=Path, required=True)
    for name in ('probe', 'sha-backend', 'blake-backend', 'note-tree-backend'):
        campaign.add_argument('--' + name, type=Path, required=True)
    campaign.add_argument('--timeout', type=int, default=7200)
    check = sub.add_parser('verify')
    check.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    (run if args.operation == 'run' else verify)(args)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
