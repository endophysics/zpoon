"""Compare original-wire Lean execution, pre-ECDSA IO and the old signing reference.

Only the production primitive process does the observed hashing and ECDSA. The
recording subprocess copies lines, not digests computed by the reference.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess
import sys
import tempfile

from historical_capture import records, require
from historical_v5_bytes import _strict_equal as equal
from observations import identity
from review_transport import unique
from script_sigops_exchange import wire
import historical_script_history as history
import historical_script_reference as ref
import script_vm_native as native

ROOT = Path(__file__).resolve().parents[1]
EPOCH = {0: 'sprout', **{b: name for name, b in history.BRANCHES}}
LAYOUT = dict(zip(ref.FORMATS, (1, 2, 2, 2, 3, 4), strict=True))


def components(version, raw, branch, coin, index, at, event, job, ordinal):
    owner = {3: ref.zip143, 4: ref.zip243}[version]
    ctx = owner.transparent(branch, event['tag'], index, bytes.fromhex(event['program']), coin['value'])
    expected = owner.reference(raw, ctx)
    equal(event['digest'], expected['digest'], 'executed Script ZIP digest')
    def reply(row):
        request = {k: v for k, v in row.items() if k != 'digest'}
        request.update(job=job, occurrence=ordinal, request=4+(index+at)**2+index, version=version)
        return dict(request=request, digest=row['digest'])
    return [[reply(row) for row in group] for group in (expected['components'], [expected['final']]) if group]


def signing_hash(raw, fmt, coin, index, event):
    preimage, digest, error = ref.raw_digest(fmt, raw, index, bytes.fromhex(event['program']),
                                             coin['value'], event['tag'], 0)
    require(error is None and digest == event['digest'], 'unbound SHA256d request')
    site = {k: event[k] for k in ('phase', 'program', 'pc', 'ordinal', 'opcode')}
    return dict(site, kind='hash', algorithm='hash256', input=preimage, output=digest)


def original(row, i):
    return dict(id=f"{row['id']}-input-{i}", sourceHex=row['raw'], start=0, limit=len(row['raw'])//2,
                inputIndex=i, occurrence=1, upgrade=EPOCH[row['branch']], previousOutputs=row['previousOutputs'])


def expectation(row, entry, request, job):
    version, raw, i = LAYOUT[row['format']], bytes.fromhex(row['raw']), entry['inputIndex']
    coin, events = row['previousOutputs'][i], entry['events']
    hashes, batches, calls = [], [], []
    def primitive(context, event):
        key = 'result' if event['kind'] == 'verify' else 'output'
        pending = dict(event, **{key: False if key == 'result' else ''})
        calls.append([dict(request=dict(kind='event', context=context, event=pending), result=event[key])])
    for k, e in enumerate(events):
        if e['kind'] == 'attempt':
            continue
        context = dict(source=request['id'], job=job, transaction=1, version=version, branch=row['branch'],
                       input=i, ordinal=k)
        if e['kind'] == 'verify':
            require(k and events[k-1]['kind'] == 'attempt', 'verification without reached attempt')
            if version <= 2:
                hashes.append(signing_hash(raw, row['format'], coin, i, e))
                primitive(dict(context, trial=events[k-1]), hashes[-1])
            else:
                for batch in components(version, raw, row['branch'], coin, i, k, e, job, 1):
                    batches.append(batch)
                    requests = []
                    for reply in batch:
                        r = reply['request']
                        scope = {x:r[x] for x in ('job', 'occurrence', 'stage', 'index', 'version')}
                        scope['signingRequest'] = r['request']
                        message = dict(kind='blake', identity=scope, personalization=r['personalization'], input=r['input'])
                        requests.append(dict(request=message, result=reply['digest']))
                    calls.append(requests)
        primitive(context, e)
    return dict(execution=dict(id=request['id'], status=entry['status'], events=events), version=version,
                branch=row['branch'], sha256d=hashes, batches=batches), calls


def schedule():
    return _schedule(ref.cases())


def _schedule(cases):
    inputs, outputs, calls = [], [], []
    require(len({x['id'] for x in cases}) == len(cases), 'duplicate historical case')
    frozen = json.loads((ROOT/'tests/historical_script_cases.json').read_bytes())
    equal(list(ref.FORMATS), frozen['formats'], 'frozen layouts')
    equal(list(ref.MODES), frozen['modesPerFormat'], 'frozen modes')
    for family in ('raw', 'execution'):
        require(set(frozen[family]) <= {r['case'] for r in cases if r['family'] == family}, 'incomplete '+family)
    for row in cases:
        if row['family'] == 'raw':
            inputs.append({k: v for k, v in row.items() if k not in ('preimage', 'error', 'digest')})
            result = dict(id=row['id'], error=row['error'])
            if not row['error']:
                # The raw Sprout API exposes the preimage. Its hashes are
                # independently compared in the zcashd and trial runs.
                result.update(preimage=row['preimage'], digest=row['digest'] if LAYOUT[row['format']] > 2 else None)
            outputs.append(result)
            continue
        for entry in row['inputs']:
            request = dict(original(row, entry['inputIndex']), historical=True)
            inputs.append(request)
            result, invoked = expectation(row, entry, request, len(inputs))
            outputs.append(result)
            calls.extend(invoked)
        if row['case'] == 'p2pkh' and row['family'] == 'execution':
            upgrade = {1:'overwinter', 2:'overwinter', 3:'sapling', 4:'nu7'}[LAYOUT[row['format']]]
            invalid = dict(original(row, 0), id=row['id']+'-retired', upgrade=upgrade)
            inputs.append(invalid)
            outputs.append(dict(id=invalid['id'], status='source', events=[]))
    return cases, inputs, outputs, calls


def zebra_cases():
    result = []
    for upgrade, branch in history.BRANCHES:
        if upgrade not in ('nu5','nu6','nu6_1','nu6_2','nu6_3'):
            continue
        for name, tag in [('p2pkh', t) for t in ref.MODES] + [
                ('redeem', 1), ('multisig-retry', 1), ('missing-single-zip-verify', 3), ('wrong-outer', 1)]:
            row = ref.execution_case('v4', name, tag, branch=branch)
            row['id'] += f'-{upgrade}-{tag}'
            for entry in row['inputs']:
                result.append(dict(request=original(row, entry['inputIndex']), valid=entry['status'] == 'ok',
                                   events=entry['events'], family='v4-overlap'))
    return result


def record():
    with subprocess.Popen([os.environ['SCRIPT_PROVIDER'], '--script-primitive-lines'],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child, \
            open(os.environ['SCRIPT_LOG'], 'ab', buffering=0) as log:
        for line in sys.stdin.buffer:
            child.stdin.write(line)
            child.stdin.flush()
            reply = child.stdout.readline()
            if not reply:
                raise RuntimeError('primitive provider closed')
            log.write(line + reply)
            sys.stdout.buffer.write(reply)
            sys.stdout.buffer.flush()
        child.stdin.close()


def check(output):
    return _check(output, schedule())


def _check(output, planned):
    cases, inputs, expected, calls = planned
    for filename, rows in [('reference', cases), ('input', inputs), ('expected', expected), ('output', expected)]:
        actual = records((output/(filename+'.jsonl')).read_bytes())
        require(len(actual) == len(rows), 'historical '+filename+' count')
        for request, got, want in zip(inputs if filename != 'reference' else cases, actual, rows, strict=True):
            equal(got, want, filename+': '+request['id'])
    frames = (output/'provider.jsonl').read_bytes()
    require(frames.endswith(b'\n'), 'truncated primitive frame')
    observed = [json.loads(line, object_pairs_hook=unique) for line in frames.splitlines()]
    require(len(observed) == 2*len(calls), 'primitive call count')
    for n, replies in enumerate(calls):
        equal(observed[2*n], [x['request'] for x in replies], f'primitive request {n}')
        equal(observed[2*n+1], replies, f'primitive reply {n}')
    producer = json.loads((output/'producer.json').read_bytes())
    plain, instrumented = [json.loads((output/(k+'.json')).read_bytes()) for k in ('plain','instrumented')]
    native.compare(zebra_cases(), plain, instrumented, producer['instrumentation'])
    equal(plain['binarySha256'], producer['observer']['sha256'], 'Zebra observation producer')
    return dict(cases=len(cases), requests=len(inputs), primitiveExchanges=len(calls), zebra=len(plain['observations']))


def run(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    cases, inputs, outputs, _ = schedule()
    for label, rows in [('input',inputs), ('reference',cases), ('expected',outputs)]:
        (out/(label+'.jsonl')).write_bytes(b''.join(map(wire, rows)))
    producer = json.loads(args.instrumentation.read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        proxy = Path(tmp)/'record'
        proxy.write_text('#!/bin/sh\nexec '+shlex.join([sys.executable,'-B',str(Path(__file__).resolve()),'record'])+'\n')
        proxy.chmod(0o700)
        log = out/'provider.jsonl'
        log.write_bytes(b'')
        env = dict(os.environ, SCRIPT_PROVIDER=str(args.provider.resolve()), SCRIPT_LOG=str(log))
        command = [str(args.probe.resolve()), str(proxy)]
        info = dict(instrumentation=producer, architecture=platform.machine(), command=command, proxy=proxy.read_text(),
                    provider=identity(args.provider), probe=identity(args.probe), observer=identity(args.observer),
                    recorder=identity(Path(__file__)))
        (out/'producer.json').write_bytes(wire(info))
        with (out/'input.jsonl').open('rb') as src, (out/'output.jsonl').open('wb') as stdout, \
                (out/'stderr.log').open('wb') as stderr:
            subprocess.run(command, stdin=src, stdout=stdout, stderr=stderr, env=env, check=True, timeout=120)
    requests = [r['request'] for r in zebra_cases()]
    for name, binary in [('plain',args.observer), ('instrumented',producer['binary'])]:
        observed = native.run_observations(binary, requests, trace=name=='instrumented')
        (out/(name+'.json')).write_bytes(wire(observed))


if __name__ == '__main__':
    if sys.argv[1:] == ['record']:
        record()
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument('action', choices=('run','check'))
        parser.add_argument('output', type=Path)
        for name in ('probe','provider','observer','instrumentation'):
            parser.add_argument('--'+name, type=Path, required=sys.argv[1:2] == ['run'])
        args = parser.parse_args()
        if args.action == 'run':
            run(args)
        print(json.dumps(check(args.output), sort_keys=True))
