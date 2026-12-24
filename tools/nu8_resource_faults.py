#!/usr/bin/env python3
"""Reached NU8 Script failure controls using genuine signed old-format siblings.

The two-byte old transcript limit and provider wrappers are test controls, not
production limits or consensus inputs. Run only with freshly linked workers.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import nu8_resource_campaign as campaign
from nu8_acceptance_campaign import wire
from nu8_transport_integration import continued, unpublished

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('inputs', 'signed', 'providers', 'worker', 'out'):
        p.add_argument('--' + name, required=True, type=Path)
    a = p.parse_args()
    for name in ('inputs', 'signed', 'providers', 'worker', 'out'):
        setattr(a, name, getattr(a, name).resolve())
    a.out.mkdir(parents=True, exist_ok=False)
    cases = json.loads((a.inputs / 'cases.json').read_text())
    mined = json.loads((a.signed / 'mined.json').read_text())
    for name in ('h601-old-good', 'h601-old-bad'):
        path = a.signed / (name + '.raw')
        if digest(path) != mined[name]['block']['sha256']:
            raise ValueError('signed case identity: ' + name)
        cases[name] = {'sourceHex': path.read_bytes().hex(), 'receivedAt': mined[name]['receivedAt']}
    paths = campaign.workers(a.providers, True)
    header = a.out / 'header'
    header.write_text('#!' + sys.executable + '\nimport os\nos.execvp("python3", ["python3", "-I", "-S", "-B", "tools/nu8_header_provider.py"])\n')
    header.chmod(0o700)
    mode = a.out / 'mode'
    mode.write_text('healthy')
    calls = a.out / 'old-calls.jsonl'
    calls.write_bytes(b'')
    native = a.out / 'native'
    native.write_text('#!' + sys.executable + '\n' + f'''import json, os, subprocess, sys
real = {paths['native']['path']!r}
if sys.argv[1:] != ["--script-primitive-lines"]:
    os.execv(real, [real, *sys.argv[1:]])
p = subprocess.Popen([real, *sys.argv[1:]], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
for line in sys.stdin.buffer:
    p.stdin.write(line); p.stdin.flush()
    reply = p.stdout.readline()
    if not reply: sys.exit(7)
    requests = json.loads(line)
    if any("source" in r.get("context", {{}}) for r in requests):
        with open({str(calls)!r}, "ab") as audit: audit.write(line)
    if open({str(mode)!r}).read().strip() == "malformed" and any("source" in r.get("context", {{}}) for r in requests):
        reply = b"not-json\\n"
    sys.stdout.buffer.write(reply); sys.stdout.buffer.flush()
p.stdin.close(); p.wait()
''')
    native.chmod(0o700)
    paths['native'] = dict(paths['native'], path=str(native), sha256=digest(native))
    pqmode = a.out / 'pq-mode'
    pqmode.write_text('healthy')
    pq = a.out / 'pq'
    pq.write_text('#!' + sys.executable + '\n' + f'''import os, time
if open({str(pqmode)!r}).read().strip() == "timeout": time.sleep(120)
real = {paths['pq']['path']!r}
os.execv(real, [real])
''')
    pq.chmod(0o700)
    paths['pq'] = dict(paths['pq'], path=str(pq), sha256=digest(pq))
    base, _ = campaign.launch(a.worker, paths, a.inputs, 'current', 'native')
    (a.out / 'identity.json').write_text(json.dumps({'base': base, 'cases': {k: mined[k] for k in mined},
        'workerSha256': digest(a.worker), 'nativeWrapperSha256': digest(native),
        'pqWrapperSha256': digest(pq), 'headerSha256': digest(header)}, indent=2) + '\n')

    def run(label, testmode, action):
        cmd = [base[0], str(header), testmode, *base[1:]]
        (a.out / (label + '.command.json')).write_text(json.dumps(cmd) + '\n')
        with (a.out / (label + '.stderr')).open('wb') as err, subprocess.Popen(
                cmd, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
            def receive(name):
                line = child.stdout.readline()
                if not line.endswith(b'\n'):
                    raise RuntimeError(label + ': worker stopped at ' + name)
                (a.out / (label + '-' + name + '.json')).write_bytes(line)
                return json.loads(line)
            current = receive('initial')
            def step(name, case, detach=0):
                nonlocal current
                request = {'session': current['session'], 'generation': current['generation'],
                           'op': 'switch', 'detach': current['issued'][:detach], 'blocks': [cases[case]]}
                data = wire(request)
                (a.out / (label + '-' + name + '.request.json')).write_bytes(data)
                child.stdin.write(data); child.stdin.flush()
                current = receive(name)
                return current
            result = action(step, current)
            child.stdin.close()
            if child.stdout.read() or child.wait() != 0:
                raise RuntimeError(label + ': worker exit')
            return result

    def setup(step):
        result = step('h600', 'h600')
        if result['status'] != 'ok':
            raise AssertionError('H600 setup: ' + str((result['status'], result['reason'])))
        return result

    def baseline(step, initial):
        setup(step)
        result = step('good', 'h601-old-good')
        if result['status'] != 'ok':
            raise AssertionError('signed baseline: ' + str((result['status'], result['reason'])))
        old = result['attempts'][0]['old']
        trials = [[e for e in row['events'] if e['kind'] == 'verify'] for row in old]
        if sum(any(e['result'] is False for e in row) and any(e['result'] is True for e in row) for row in trials) < 2:
            raise AssertionError('both old multisignature failed/successful trials not reached')
        return result
    reference = run('baseline', 'normal', baseline)

    def old_limit(step, initial):
        before = setup(step)
        offset = calls.stat().st_size
        failed = step('limit', 'h601-old-good')
        reached = [r for line in calls.read_bytes()[offset:].splitlines() for r in json.loads(line)]
        if not any(r['event']['kind'] == 'verify' and r['context']['transaction'] == 3 for r in reached):
            raise AssertionError('old limit did not reach the V6 signature provider')
        unpublished('old limit', before, failed)
        if (failed['status'], failed['reason']) != ('operational', 'script resource: old-script transcript limit'):
            raise AssertionError('old transcript classification: ' + str((failed['status'], failed['reason'])))
        good = step('continuation', 'h601-old-good')
        continued('old limit', failed, good, reference)
        bad = step('bad-signature', 'h601-old-bad', 1)
        unpublished('bad signature', good, bad)
        if bad['status'] != 'rejected' or not bad['reason'].startswith('legacy script '):
            raise AssertionError('bad signature classification: ' + str((bad['status'], bad['reason'])))
        if not any(row['transaction'] == 4 and any(e['kind'] == 'verify' and not e['result']
                   for e in row['events']) for row in bad['attempts'][0]['old']):
            raise AssertionError('bad V5 signature was not reached')
        healed = step('after-bad', 'h601-old-good', 1)
        continued('bad signature', bad, healed, reference)
    run('old-limit', 'old-transcript', old_limit)

    def malformed(step, initial):
        before = setup(step)
        mode.write_text('malformed')
        offset = calls.stat().st_size
        failed = step('malformed', 'h601-old-good')
        mode.write_text('healthy')
        if not calls.read_bytes()[offset:]:
            raise AssertionError('malformed reply did not reach old Script')
        unpublished('malformed', before, failed)
        if failed['status'] != 'provider' or 'script provider:' not in failed['reason']:
            raise AssertionError('malformed script classification: ' + str((failed['status'], failed['reason'])))
        good = step('continuation', 'h601-old-good')
        continued('malformed', failed, good, reference)
    run('script-provider', 'normal', malformed)

    def script_capability(step, initial):
        before = setup(step)
        native.chmod(0o600)
        try:
            failed = step('capability', 'h601-old-good')
        finally:
            native.chmod(0o700)
        unpublished('script capability', before, failed)
        if failed['status'] != 'operational' or not failed['reason'].startswith('script capability: '):
            raise AssertionError('script capability: ' + str((failed['status'], failed['reason'])))
        good = step('continuation', 'h601-old-good')
        continued('script capability', failed, good, reference)
    run('script-capability', 'normal', script_capability)

    def pq_control(kind):
        def action(step, initial):
            setup(step)
            h601 = step('h601', 'h601')
            if h601['status'] != 'ok':
                raise AssertionError('PQ setup: ' + str((h601['status'], h601['reason'])))
            if kind == 'capability': pq.chmod(0o600)
            else: pqmode.write_text('timeout')
            try:
                failed = step(kind, 'h602')
            finally:
                pq.chmod(0o700); pqmode.write_text('healthy')
            unpublished('PQ ' + kind, h601, failed)
            if (failed['status'], failed['reason']) != ('operational', 'script ' + kind + ': PQ provider'):
                raise AssertionError('PQ ' + kind + ': ' + str((failed['status'], failed['reason'])))
            healthy = step('continuation', 'h602')
            if healthy['status'] != 'ok' or healthy['session'] != failed['session'] or healthy['generation'] != failed['generation'] + 1:
                raise AssertionError('PQ continuation ownership')
            return healthy
        return action
    first = run('pq-capability', 'normal', pq_control('capability'))
    second = run('pq-timeout', 'normal', pq_control('timeout'))
    if first['observed'] != second['observed']:
        raise AssertionError('PQ continuations differ')
    print(a.out)


if __name__ == '__main__':
    main()
