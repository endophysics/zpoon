"""Exercise the real PQ driver with individually identified, failing providers."""
from copy import deepcopy
from pathlib import Path
import subprocess
import sys
import tempfile

from review_transport import digest, require
from v7_digest_json import encoded, equal, load, loads

# Never linked to the worker or used for the genuine-positive observations.
# Each probe sees a real, reached, nonempty transaction check. A cryptographic
# false is the only control whose reply is consumed by the VM.
WORKER = '''import json,os,signal,sys,time
r=json.loads(sys.stdin.buffer.readline())
kind=r['binding']['id']
if kind=='exit': sys.exit(4)
if kind=='stderr': print('failed',file=sys.stderr)
if kind=='cancel': os.kill(os.getpid(),signal.SIGTERM)
if kind=='timeout': time.sleep(10)
if kind=='limit': print('a'*(33554432+1)); sys.exit()
if kind=='partial': sys.stdout.write('{'); sys.exit()
if kind=='duplicate': print('{"accepted":false,"accepted":true,"request":'+json.dumps(r)+'}'); sys.exit()
reply={'request':r,'accepted':kind!='false'}
if kind=='contradictory': reply['error']='rejected'
if kind=='wrong-type': reply['accepted']=1
if kind=='revision': r['binding']['revision']='00'*20
if kind=='binary': r['binding']['binarySha256']='00'*32
if kind=='ordinal': r['binding']['ordinal']+=1
if kind=='occurrence': r['binding']['occurrence']+=1
if kind=='source': r['binding']['source']['limit']='0'
if kind=='coin': r['binding']['coin']['value']='0'
if kind=='context': r['context']=''
if kind=='message': r['message']='00'*32
if kind=='body': r['binding']['body']=''
if kind=='extra': print(json.dumps(reply))
print(json.dumps(reply))
'''

ERRORS = {
    'missing': 'capability', 'binary-mismatch': 'identity', 'lock-mismatch': 'identity',
    'exit': 'provider', 'stderr': 'provider', 'cancel': 'cancelled', 'timeout': 'timeout',
    'limit': 'limit', 'partial': 'malformed', 'duplicate': 'malformed', 'extra': 'malformed',
    'wrong-type': 'malformed', 'false': 'script',
    **dict.fromkeys(('contradictory', 'revision', 'binary', 'ordinal', 'occurrence', 'source',
                     'coin', 'context', 'message', 'body'), 'association')}


def expected(request, success):
    for tag, error in ERRORS.items():
        q = dict(request, id=tag)
        result = dict(id=tag, parent=success['parent'], error=error)
        if tag == 'false':
            record = deepcopy(success['coverage'][0])
            record['outcome'] = 'rejected'
            record['events'][0]['accepted'] = False
            record['failure'] = dict(phase='instruction', reason='verify', pc=record['events'][0]['pc'])
            result['attempts'] = [record]
        yield q, result


def run(root, output, probe, lock, request, success):
    with tempfile.TemporaryDirectory() as name:
        worker = Path(name) / 'provider'
        worker.write_text('#!' + sys.executable + '\n' + WORKER)
        worker.chmod(0o700)
        binary = digest(worker)
        observations = []
        for q, target in expected(request, success):
            tag = q['id']
            path = worker.with_name('absent') if tag == 'missing' else worker
            result = subprocess.run([probe, path, '0'*64 if tag == 'binary-mismatch' else binary,
                                     '0'*64 if tag == 'lock-mismatch' else lock], cwd=root / 'lean',
                                    input=encoded(q), capture_output=True, timeout=20, check=True)
            require(not result.stderr and result.stdout.count(b'\n') == 1, tag + ': bad driver frame')
            observed = loads(result.stdout)
            require(equal(target, observed), f'{tag}: wrong classification: {observed.get("error")}')
            observations.append([q, observed])
        (output / 'faults.json').write_bytes(encoded(observations))
    return verify(output, request, success)


def verify(output, request, success):
    require(equal(load(output / 'faults.json'), list(expected(request, success))), 'provider classifications')
    return [('provider-' + tag, 'pq-provider', error) for tag, error in ERRORS.items()]
