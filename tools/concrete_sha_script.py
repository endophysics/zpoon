#!/usr/bin/env python3
"""Paired early Script SHA executions, with an independently checked provider trace."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import copy
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys
import tempfile

import historical_script_qualification as historical
import historical_script_reference as ref
import script_vm_reference as vm
from historical_capture import records, require
from historical_v5_bytes import _strict_equal as equal
from observations import identity
from review_transport import unique
from script_sigops_exchange import wire

HERE = Path(__file__).resolve()
ALGORITHMS = {'ripemd160', 'sha1', 'sha256', 'hash160', 'hash256'}


def schedule():
    # Use the maintained schedule and its source-bound reference expectations;
    # recompute job coordinates after selecting the early-format occurrences.
    cases, _, _, _ = historical.schedule()
    inputs, expected, calls, families = [], [], [], []
    for row in cases:
        if row['family'] != 'execution' or row['format'] not in ('v1', 'v2', 'alias-5', 'alias-2147483647'):
            continue
        for entry in row['inputs']:
            request = dict(historical.original(row, entry['inputIndex']), historical=True)
            result, invoked = historical.expectation(row, entry, request, len(inputs) + 1)
            inputs.append(request)
            expected.append(result)
            calls.extend(invoked)
            families.append(row['format'])
    # These are actual VM hash operations, not synthetic backend requests.
    for row in vm.cases():
        if row['id'] not in {f'hash-{op:02x}' for op in range(0xa6, 0xab)}:
            continue
        result = vm.expected(row)
        inputs.append(row)
        expected.append(result)
        families.append('component-' + row['id'])
        for ordinal, event in enumerate(result['events']):
            if event['kind'] == 'hash':
                pending = dict(event, output='')
                request = dict(kind='event', context=dict(id=row['id'], ordinal=ordinal), event=pending)
                calls.append([dict(request=request, result=event['output'])])
    require(set(families) >= {'v1', 'v2', 'alias-5', 'alias-2147483647'}, 'missing early family')
    return inputs, expected, calls, families


def local_calls(calls):
    result = []
    for frame in calls:
        transformed = []
        for reply in frame:
            request = reply['request']
            if request['kind'] == 'event' and request['event']['kind'] == 'hash':
                event = request['event']
                algorithm = event['algorithm']
                if algorithm in ('sha256', 'hash256'):
                    continue
                if algorithm == 'hash160':
                    request = copy.deepcopy(request)
                    request['event']['algorithm'] = 'ripemd160'
                    request['event']['input'] = hashlib.sha256(bytes.fromhex(event['input'])).hexdigest()
            transformed.append(dict(request=request, result=reply['result']))
        if transformed:
            result.append(transformed)
    return result


def checked_frames(data, expected, label):
    require(not data or data.endswith(b'\n'), label + ': truncated frame')
    observed = [json.loads(line, object_pairs_hook=unique) for line in data.splitlines()]
    require(len(observed) == 2 * len(expected), label + ': frame count')
    for n, frame in enumerate(expected):
        equal(observed[2*n], [x['request'] for x in frame], f'{label}: request {n}')
        equal(observed[2*n+1], frame, f'{label}: reply {n}')


def validate(inputs, expected, calls, families, native, local, native_log, local_log):
    equal(native, expected, 'native outputs')
    equal(local, expected, 'local outputs')
    checked_frames(native_log, calls, 'native provider')
    checked_frames(local_log, local_calls(calls), 'local provider')
    lengths = defaultdict(Counter)
    signing = Counter()
    for family, result in zip(families, expected, strict=True):
        execution = result.get('execution', result)
        hashes = result.get('sha256d', [])
        verify = [e for e in execution['events'] if e['kind'] == 'verify']
        require(len(hashes) == len(verify) if family in ('v1', 'v2', 'alias-5', 'alias-2147483647') else True,
                'signing/verification cardinality')
        for h, e in zip(hashes, verify, strict=True):
            require(h['output'] == e['digest'], 'signing digest not consumed by ECDSA')
            require(ref.verify(bytes.fromhex(e['digest']), bytes.fromhex(e['der']), bytes.fromhex(e['key'])) == e['result'],
                    'ECDSA result does not match exact input')
            signing[family] += 1
            lengths[family + ':signing-hash256'][len(bytes.fromhex(h['input']))] += 1
        for e in execution['events']:
            if e['kind'] == 'hash':
                raw = bytes.fromhex(e['input'])
                require(vm.digest(e['algorithm'], raw).hex() == e['output'], 'hash result mismatch')
                lengths[family + ':' + e['algorithm']][len(raw)] += 1
    algorithms = {e['algorithm'] for result in expected for e in result.get('execution', result)['events'] if e['kind'] == 'hash'}
    require(algorithms == ALGORITHMS, 'not all Script hash algorithms reached')
    require(all(signing[x] for x in ('v1', 'v2', 'alias-5', 'alias-2147483647')), 'missing signing family')
    return dict(requests=len(inputs), families=dict(Counter(families)), signing=dict(signing),
                nativeFrames=len(calls), localFrames=len(local_calls(calls)),
                inputLengths={k: dict(sorted(v.items())) for k, v in sorted(lengths.items())})


def controls(inputs, expected, calls, families, native, local, native_log, local_log):
    def must_reject(name, args):
        try:
            validate(*args)
        except (AssertionError, ValueError, KeyError, TypeError, IndexError, RuntimeError):
            return name
        raise RuntimeError('negative control accepted: ' + name)
    args = [inputs, expected, calls, families, native, local, native_log, local_log]
    killed = []
    altered = copy.deepcopy(local)
    index = next(i for i, x in enumerate(altered) if x.get('sha256d'))
    altered[index]['sha256d'][0]['output'] = '00' * 32
    a = args.copy(); a[5] = altered; killed.append(must_reject('wrong-signing-digest', a))
    for name, mutate in (
        ('missing', lambda rows: rows[:-2]),
        ('surplus', lambda rows: rows + rows[:2]),
        ('reordered', lambda rows: rows[2:4] + rows[:2] + rows[4:]),
        ('wrong-digest-correct-echo', lambda rows: wrong_reply(rows)),
        ('backend-silently-selected', lambda rows: [json.loads(x) for x in native_log.splitlines()]),
    ):
        rows = [json.loads(x) for x in local_log.splitlines()]
        a = args.copy(); a[7] = b''.join(wire(x) for x in mutate(rows))
        killed.append(must_reject(name, a))
    return killed


def wrong_reply(rows):
    rows = copy.deepcopy(rows)
    for i in range(1, len(rows), 2):
        for reply in rows[i]:
            if isinstance(reply['result'], str):
                value = reply['result']
                reply['result'] = ('00' if value[:2] != '00' else '01') + value[2:]
                return rows
    raise RuntimeError('no digest reply to challenge')


def record():
    with subprocess.Popen([os.environ['SCRIPT_PROVIDER'], '--script-primitive-lines'],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child, \
            open(os.environ['SCRIPT_LOG'], 'ab', buffering=0) as log:
        for line in sys.stdin.buffer:
            child.stdin.write(line); child.stdin.flush()
            reply = child.stdout.readline()
            if not reply:
                raise RuntimeError('primitive provider closed')
            log.write(line + reply)
            sys.stdout.buffer.write(reply); sys.stdout.buffer.flush()
        child.stdin.close()


def verify(out):
    inputs, expected, calls, families = schedule()
    equal(records((out/'input.jsonl').read_bytes()), inputs, 'input schedule')
    equal(records((out/'expected.jsonl').read_bytes()), expected, 'reference schedule')
    native = records((out/'native.stdout.jsonl').read_bytes())
    local = records((out/'local.stdout.jsonl').read_bytes())
    native_log = (out/'native.provider.jsonl').read_bytes()
    local_log = (out/'local.provider.jsonl').read_bytes()
    summary = validate(inputs, expected, calls, families, native, local, native_log, local_log)
    summary['negativeControls'] = controls(inputs, expected, calls, families, native, local, native_log, local_log)
    manifest = json.loads((out/'producer.json').read_bytes(), object_pairs_hook=unique)
    require(manifest['commands']['native'] == [manifest['probe']['path'], manifest['proxy']], 'native command binding')
    require(manifest['commands']['local'] == [manifest['probe']['path'], manifest['proxy'], '--concrete-sha'], 'local command binding')
    require(manifest['exitCodes'] == {'native': 0, 'local': 0}, 'probe exit status')
    require(manifest['environment'] == {'SCRIPT_PROVIDER': manifest['provider']['path'],
            'SCRIPT_LOG': {mode: str(Path(manifest['output'])/(mode+'.provider.jsonl')) for mode in ('native', 'local')}},
            'provider environment binding')
    for label in ('probe', 'provider', 'recorder'):
        require(len(manifest[label]['sha256']) == 64 and manifest[label]['bytes'] > 0,
                'missing executable identity')
    require(manifest['providerCommand'] == [manifest['provider']['path'], '--script-primitive-lines'],
            'provider command binding')
    require(manifest['proxyScript'] == '#!/bin/sh\nexec ' +
            shlex.join(manifest['recorderCommand']) + '\n', 'recorder command binding')
    require(manifest['recorderCommand'][1:] == ['-B', manifest['recorder']['path'], 'record'],
            'recorder identity binding')
    require(set(manifest['logs']) == {'input.jsonl', 'expected.jsonl', 'native.stdout.jsonl',
            'native.stderr.log', 'native.provider.jsonl', 'local.stdout.jsonl',
            'local.stderr.log', 'local.provider.jsonl'}, 'incomplete log manifest')
    for name, digest in manifest['logs'].items():
        require(hashlib.sha256((out/name).read_bytes()).hexdigest() == digest, 'log digest: '+name)
    return summary


def run(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    inputs, expected, _, _ = schedule()
    (out/'input.jsonl').write_bytes(b''.join(map(wire, inputs)))
    (out/'expected.jsonl').write_bytes(b''.join(map(wire, expected)))
    probe, provider = args.probe.resolve(), args.provider.resolve()
    with tempfile.TemporaryDirectory(prefix='concrete-sha-script-') as tmp:
        proxy = Path(tmp)/'provider'
        proxy.write_text('#!/bin/sh\nexec ' + shlex.join([sys.executable, '-B', str(HERE), 'record']) + '\n')
        proxy.chmod(0o700)
        commands, exit_codes = {}, {}
        for mode in ('native', 'local'):
            log = out/(mode+'.provider.jsonl'); log.write_bytes(b'')
            env = dict(os.environ, SCRIPT_PROVIDER=str(provider), SCRIPT_LOG=str(log))
            command = [str(probe), str(proxy)] + (['--concrete-sha'] if mode == 'local' else [])
            commands[mode] = command
            with (out/'input.jsonl').open('rb') as src, (out/(mode+'.stdout.jsonl')).open('wb') as stdout, \
                    (out/(mode+'.stderr.log')).open('wb') as stderr:
                result = subprocess.run(command, stdin=src, stdout=stdout, stderr=stderr, env=env, check=True, timeout=600)
                exit_codes[mode] = result.returncode
        logs = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in out.iterdir() if p.is_file()}
        manifest = dict(probe=identity(probe), provider=identity(provider), recorder=identity(HERE),
                        architecture=platform.machine(), output=str(out), commands=commands, proxy=str(proxy),
                        proxyScript=proxy.read_text(), recorderCommand=[sys.executable, '-B', str(HERE), 'record'],
                        providerCommand=[str(provider), '--script-primitive-lines'], exitCodes=exit_codes,
                        environment={'SCRIPT_PROVIDER': str(provider),
                                     'SCRIPT_LOG': {mode: str(out/(mode+'.provider.jsonl')) for mode in ('native', 'local')}},
                        logs=logs)
        (out/'producer.json').write_bytes(wire(manifest))
    summary = verify(out)
    (out/'summary.json').write_bytes(wire(summary))
    return summary


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest='action', required=True)
    run_parser = sub.add_parser('run')
    run_parser.add_argument('--probe', type=Path, required=True)
    run_parser.add_argument('--provider', type=Path, required=True)
    run_parser.add_argument('--output', type=Path, required=True)
    verify_parser = sub.add_parser('verify')
    verify_parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    print(json.dumps(run(args) if args.action == 'run' else verify(args.output.resolve()), sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:] == ['record']:
        record()
    else:
        main()
