"""Compiled V7 primitive-wire fault and process recovery evidence.

The proxy forwards each request to the selected native provider before modifying
its reply. Protocol faults terminate the probe; recovery uses a fresh process.
A genuine Script rejection, in contrast, is followed by success in one probe.
Verification only reads retained evidence and the selected executable bytes.
"""
from observations import identity as file_identity
import json
import os
from pathlib import Path
import subprocess

from v7_digest_json import equal, load, loads


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encode(value):
    return (json.dumps(value, separators=(',', ':'), sort_keys=True) + '\n').encode()


def digest(path):
    entry = file_identity(path)
    return {key: entry[key] for key in ('sha256', 'bytes')}


# Kept as a self-contained executable: the runner's sole argument remains the
# provider path and it supplies the native provider's ordinary command line.
PROXY = r'''import copy, json, os, subprocess, sys
p = subprocess.Popen([os.environ['NATIVE'], *sys.argv[1:]], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
with open(os.environ['EXCHANGES'], 'ab', buffering=0) as log:
    for line in sys.stdin.buffer:
        request = json.loads(line)
        p.stdin.write(line); p.stdin.flush()
        raw = p.stdout.readline()
        if not raw:
            sys.exit(p.wait() or 1)
        genuine = json.loads(raw)
        reply = copy.deepcopy(genuine)
        fault = os.environ['FAULT']
        if fault in ('occurrence', 'index', 'event', 'message'):
            context = reply[0]['request']['context']
            context[fault] = ('00' * 32 if fault == 'message' else context[fault] + 1)
        elif fault == 'event-body':
            reply[0]['request']['event']['pc'] += 1
        elif fault == 'omit': reply.clear()
        elif fault == 'surplus': reply.append(copy.deepcopy(reply[0]))
        elif fault == 'type': reply[0]['result'] = 'not-a-boolean'
        elif fault == 'width': reply[0]['result'] = '00'
        elif fault not in ('healthy', 'outage'): raise ValueError(fault)
        log.write((json.dumps({'request': request, 'genuine': genuine, 'sent': None if fault == 'outage' else reply}, sort_keys=True, separators=(',', ':')) + '\n').encode())
        if fault == 'outage':
            p.stdin.close(); p.wait(); sys.exit(2)
        sys.stdout.write(json.dumps(reply, separators=(',', ':')) + '\n'); sys.stdout.flush()
p.stdin.close()
p.wait()
'''

# Each fault is applied to the first primitive of its independently selected
# witness, so neither an earlier rejection nor another event can count as a kill.
FAULTS = {
    'occurrence': ('legacy-checksig', 'request association'),
    'index': ('legacy-checksig', 'request association'),
    'event': ('legacy-checksig', 'request association'),
    'message': ('legacy-checksig', 'request association'),
    'event-body': ('legacy-checksig', 'request association'),
    'omit': ('legacy-checksig', 'cardinality'),
    'surplus': ('legacy-checksig', 'cardinality'),
    'type': ('legacy-checksig', 'verify result type'),
    'width': ('legacy-hash-op', 'digest encoding'),
    'outage': ('legacy-checksig', 'worker refused request'),
}


def cases(rows, expected):
    require(len(rows) == len(expected), 'response inventory')
    result = {}
    for row, response in zip(rows, expected, strict=True):
        ident, _, request = row
        require(ident == request['id'] == response['id'] and ident not in result, 'case identity')
        result[ident] = (row, response)
    for name in ('legacy-checksig', 'legacy-hash-op', 'legacy-late-failure', 'legacy-retry'):
        require(name in result, 'missing witness ' + name)
    rejected = result['legacy-late-failure'][1]
    require(rejected.get('error') == 'script' and
            rejected['parent'] == result['legacy-retry'][1]['parent'] and
            any(event.get('kind') == 'verify' and event.get('result') is False
                for attempt in rejected['attempts'] for event in attempt['events']),
            'missing genuine rejection against retry parent')
    require(result['legacy-checksig'][1].get('scope') == 'conditional-legacy' and
            result['legacy-retry'][1].get('scope') == 'conditional-legacy', 'missing healthy success')
    return result


def plan(selected):
    runs = []
    for fault, (ident, detail) in FAULTS.items():
        # A queued healthy request demonstrates that a failed process does not
        # publish either the faulted proposal or a later response.
        runs.append((fault, [ident, 'legacy-checksig'], fault, detail))
        runs.append((fault + '-recovery', ['legacy-checksig'], 'healthy', None))
    runs.append(('rejection-recovery', ['legacy-late-failure', 'legacy-retry'], 'healthy', None))
    return runs


def mutation(fault, genuine):
    import copy
    reply = copy.deepcopy(genuine)
    if fault in ('occurrence', 'index', 'event', 'message'):
        context = reply[0]['request']['context']
        context[fault] = '00' * 32 if fault == 'message' else context[fault] + 1
    elif fault == 'event-body':
        reply[0]['request']['event']['pc'] += 1
    elif fault == 'omit': reply.clear()
    elif fault == 'surplus': reply.append(copy.deepcopy(reply[0]))
    elif fault == 'type': reply[0]['result'] = 'not-a-boolean'
    elif fault == 'width': reply[0]['result'] = '00'
    elif fault == 'outage': return None
    else: require(fault == 'healthy', 'unknown fault')
    return reply


def read_jsonl(path):
    return [loads(line) for line in path.read_bytes().splitlines()]


def inspect(output, selected, runs):
    from v7_legacy_qualification import primitive_records

    for name, ids, fault, detail in runs:
        folder = output / name
        require({p.name for p in folder.iterdir()} == {'stdin.jsonl', 'stdout', 'stderr', 'exchanges.jsonl', 'command.json'}, name + ': files')
        subset = [selected[i] for i in ids]
        require((folder / 'stdin.jsonl').read_bytes() == b''.join(encode(row[2]) for row, _ in subset), name + ': input')
        exchanges = read_jsonl(folder / 'exchanges.jsonl')
        targets = primitive_records([x[0] for x in subset], [x[1] for x in subset])
        if fault != 'healthy':
            targets = targets[:1]
        require(targets and len(exchanges) == len(targets), name + ': exchange inventory')
        for exchange, (request, genuine) in zip(exchanges, targets, strict=True):
            require(set(exchange) == {'request', 'genuine', 'sent'} and
                    equal(exchange['request'], request) and equal(exchange['genuine'], genuine) and
                    equal(exchange['sent'], mutation(fault, genuine)), name + ': exchange mismatch')
        command = load(folder / 'command.json')
        require(equal(command, command_record(ids, fault, 0 if detail is None else 1)), name + ': command')
        if detail is None:
            require(not (folder / 'stderr').read_bytes() and
                    equal(read_jsonl(folder / 'stdout'), [x[1] for x in subset]), name + ': recovery response')
        else:
            kind = 'provider' if fault == 'outage' else 'protocol'
            require(not (folder / 'stdout').read_bytes() and
                    (folder / 'stderr').read_text() == f'uncaught exception: script-backend {kind}: {detail}\n',
                    name + ': wrong failure stage')


def inventory(output):
    files = sorted(p for p in output.rglob('*') if p.is_file() and p.name not in ('report.json', 'manifest.json'))
    return {str(p.relative_to(output)): digest(p) for p in files}


def report(output, probe, native, runs):
    return {'schema': 'v7-legacy-provider-v1', 'family': 'legacy-provider',
            'probe': digest(probe), 'native': digest(native),
            'cases': [name for name, _, _, _ in runs],
            'manifest': digest(output / 'manifest.json')}


def command_record(ids, fault, exit_code):
    return {'argv': ['.lake/build/bin/v7_legacy_probe', '<case>/proxy.py'], 'cwd': 'lean',
            'providerArgv': ['<native>', '--script-primitive-lines'],
            'fault': fault, 'cases': ids, 'exit': exit_code}


def verify(root, output, probe, native, rows, expected):
    root, output, probe, native = map(Path, (root, output, probe, native))
    selected = cases(rows, expected)
    runs = plan(selected)
    require({p.name for p in output.iterdir()} == {'proxy.py', 'manifest.json', 'report.json', *(r[0] for r in runs)}, 'provider inventory')
    require((output / 'proxy.py').read_bytes() == ('#!/usr/bin/env python3\n' + PROXY).encode(), 'proxy changed')
    inspect(output, selected, runs)
    require(equal(load(output / 'manifest.json'), inventory(output)), 'provider artifacts')
    result = report(output, probe, native, runs)
    require(equal(load(output / 'report.json'), result), 'provider report')
    return result


def run(root, output, probe, native, rows, expected):
    root, output, probe, native = (Path(p).resolve() for p in (root, output, probe, native))
    require(not output.exists() and not output.is_relative_to(root), 'provider output must be new and external')
    selected = cases(rows, expected)
    runs = plan(selected)
    output.mkdir(parents=True)
    proxy = output / 'proxy.py'
    proxy.write_text('#!/usr/bin/env python3\n' + PROXY)
    proxy.chmod(0o755)
    for name, ids, fault, _ in runs:
        folder = output / name
        folder.mkdir()
        data = b''.join(encode(selected[i][0][2]) for i in ids)
        (folder / 'stdin.jsonl').write_bytes(data)
        exchanges = folder / 'exchanges.jsonl'
        exchanges.touch()
        argv = [str(probe), str(proxy)]
        env = dict(os.environ, NATIVE=str(native), EXCHANGES=str(exchanges), FAULT=fault)
        completed = subprocess.run(argv, cwd=root / 'lean', env=env, input=data, capture_output=True, timeout=60)
        (folder / 'stdout').write_bytes(completed.stdout)
        (folder / 'stderr').write_bytes(completed.stderr)
        (folder / 'command.json').write_bytes(encode(command_record(ids, fault, completed.returncode)))
    inspect(output, selected, runs)
    (output / 'manifest.json').write_bytes(encode(inventory(output)))
    result = report(output, probe, native, runs)
    (output / 'report.json').write_bytes(encode(result))
    return result
