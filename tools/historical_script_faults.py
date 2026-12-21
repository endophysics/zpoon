"""Exercise the Script worker's actual primitive boundary on signed originals."""
from copy import deepcopy
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

import historical_script_qualification as q
from historical_capture import records, require
from historical_v5_bytes import _strict_equal as equal
from observations import identity
from script_sigops_exchange import wire


# A successful reply in a protocol-negative case must not become Script false.
# A dishonest but well-typed reply, by contrast, must be observed and compared.
FAULTS = {'foreign-input': 'protocol: request association',
          'foreign-trial': 'protocol: request association',
          'extra': 'protocol: cardinality', 'missing': 'protocol: cardinality',
          'wrong-type': 'protocol: verify result type', 'eof': 'transport:',
          'false': None, 'dishonest-sha': None, 'dishonest-zip': 'pure signing disagreement'}


def changed(fault, items):
    first = items[0]['request']
    kind = first.get('event', {}).get('kind')
    if fault == 'dishonest-zip':
        if first['kind'] == 'blake' and first['identity']['stage'] == 'final':
            items[0]['result'] = '00'*32
    elif fault in ('foreign-trial', 'dishonest-sha'):
        if 'trial' in first['context']:
            if fault == 'foreign-trial':
                first['context']['trial']['keyIndex'] += 1
            else:
                items[0]['result'] = '00'*32
    elif kind == 'verify':
        if fault == 'foreign-input': first['context']['input'] += 1
        elif fault == 'extra': items.append(items[0])
        elif fault == 'missing': items.clear()
        elif fault == 'wrong-type': items[0]['result'] = 1
        elif fault == 'eof': return None
        elif fault == 'false': items[0]['result'] = False
    return items


def interpose():
    with subprocess.Popen([os.environ['SCRIPT_PROVIDER'], '--script-primitive-lines'],
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as child, \
            open(os.environ['SCRIPT_LOG'], 'wb', buffering=0) as log:
        for line in sys.stdin.buffer:
            child.stdin.write(line)
            child.stdin.flush()
            actual = json.loads(child.stdout.readline())
            injected = changed(os.environ['FAULT'], deepcopy(actual))
            log.write(wire(dict(request=json.loads(line), actual=actual, injected=injected)))
            if injected is None:
                break
            sys.stdout.buffer.write(wire(injected))
            sys.stdout.buffer.flush()
        child.stdin.close()


def check(folder):
    meta = json.loads((folder/'producer.json').read_bytes())
    equal(list(meta['executions']), list(FAULTS), 'fault identities')
    for fault, error in FAULTS.items():
        out = folder/fault
        row = q.ref.execution_case('v4' if fault == 'dishonest-zip' else 'v1', 'p2pkh')
        req = dict(q.original(row, 0), historical=True)
        equal(records((out/'input.jsonl').read_bytes()), [req], 'fault original')
        want, calls = q.expectation(row, row['inputs'][0], req, 1)
        observed = records((out/'exchanges.jsonl').read_bytes())
        require(len(observed) == len(calls)-int(fault == 'foreign-trial'), fault+': prefix length')
        if fault in ('dishonest-sha', 'dishonest-zip'):
            last = calls[-1][0]
            last['request']['event']['digest'] = '00'*32
            last['result'] = False
        altered = 0
        for i, record in enumerate(observed):
            original = calls[i]
            equal(record['actual'], original, fault+': actual reply')
            equal(record['request'], [x['request'] for x in original], fault+': live request')
            equal(record['injected'], changed(fault, deepcopy(original)), fault+': injection')
            altered += json.dumps(record['injected'], sort_keys=True) != json.dumps(original, sort_keys=True)
        require(altered == 1, fault+': not a single fault')
        rc = meta['executions'][fault]
        stdout = (out/'output.jsonl').read_bytes()
        stderr = (out/'stderr.log').read_text()
        if error:
            require(rc != 0 and not stdout and error in stderr, fault+': unexpected verdict '+stderr)
        else:
            require(rc == 0 and not stderr, fault+': unexpected backend exception')
            result, = records(stdout)
            require(result != want, fault+': unobserved callback substitution')
            want['execution']['status'] = 'falseTop'
            verify = want['execution']['events'][-1]
            verify['result'] = False
            if fault == 'dishonest-sha':
                want['sha256d'][0]['output'] = verify['digest'] = '00'*32
            equal(result, want, fault+': exact failed continuation')
    return list(FAULTS)


def run(folder, probe, provider):
    folder.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory() as tmp:
        proxy = Path(tmp)/'interpose'
        proxy.write_text('#!/bin/sh\nexec '+shlex.join([sys.executable,'-B',str(Path(__file__).resolve()),'interpose'])+'\n')
        proxy.chmod(0o700)
        cmd = [str(probe),str(proxy)]
        info = dict(probe=identity(probe), provider=identity(provider), command=cmd, proxy=proxy.read_text(), executions={})
        for fault in FAULTS:
            out = folder/fault
            out.mkdir(exist_ok=True)
            fixture = q.ref.execution_case('v4' if fault == 'dishonest-zip' else 'v1', 'p2pkh')
            stdin = wire(dict(q.original(fixture, 0), historical=True))
            (out/'input.jsonl').write_bytes(stdin)
            env = dict(os.environ, SCRIPT_PROVIDER=str(provider), SCRIPT_LOG=str(out/'exchanges.jsonl'), FAULT=fault)
            result = subprocess.run(cmd, input=stdin, env=env, capture_output=True, timeout=30)
            (out/'output.jsonl').write_bytes(result.stdout)
            (out/'stderr.log').write_bytes(result.stderr)
            info['executions'][fault] = result.returncode
        (folder/'producer.json').write_bytes(wire(info))
    return check(folder)


if __name__ == '__main__':
    if sys.argv[1:] == ['interpose']:
        interpose()
    else:
        print(run(*(Path(p).resolve() for p in sys.argv[1:])))
