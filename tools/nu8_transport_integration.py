#!/usr/bin/env python3
"""Exercise the production acceptance caller with local, disposable providers.

All generated providers and observations go in a new output directory.  The
healthy provider execs the supplied production binary; fault modes are test
fixtures, not production controls. Run from any directory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import nu8_acceptance_campaign as campaign
from nu8_acceptance_exact import exact
from nu8_deployment_regressions import originals

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def unpublished(name, before, result):
    for key in ('session', 'phase', 'height', 'issued', 'observed'):
        exact(result[key], before[key], name + ': changed ' + key)
    exact(result['generation'], before['generation'] + 1, name + ': generation not retired')
    attempt, = result['attempts']
    exact(attempt['generation'], before['generation'], name + ': stale attempt')


def continued(name, failed, healthy, control):
    exact([healthy['status'], healthy['session'], healthy['generation'], healthy['issued']],
          ['ok', failed['session'], failed['generation'] + 1, [failed['generation'], 0]],
          name + ': healthy continuation did not issue a fresh ticket')
    attempt, = healthy['attempts']
    exact(attempt['generation'], failed['generation'], name + ': stale continuation')
    if control is not None:
        exact(healthy['observed'], control['observed'], name + ': continuation state differs')


def main():
    parser = argparse.ArgumentParser()
    for arg in ('evidence', 'out', 'worker', 'test-worker', 'sha', 'blake', 'native', 'pq', 'shielded'):
        parser.add_argument('--' + arg, required=True, type=Path)
    a = parser.parse_args()
    for key in ('evidence', 'out', 'worker', 'test_worker', 'sha', 'blake', 'native', 'pq', 'shielded'):
        setattr(a, key, getattr(a, key).resolve())
    a.out.mkdir(parents=True, exist_ok=False)
    mode = a.out / 'mode'
    provider = a.out / 'provider'
    provider.write_text('#!' + sys.executable + '\n' + f'''import json, os, subprocess, sys, time
mode = open({str(mode)!r}).read().strip()
if mode == "healthy":
    os.execv({str(a.shielded)!r}, [{str(a.shielded)!r}])
if mode == "false-receipt":
    result = subprocess.run([{str(a.shielded)!r}], input=sys.stdin.buffer.read(), stdout=subprocess.PIPE)
    if result.returncode: sys.exit(result.returncode)
    rows = [json.loads(line) for line in result.stdout.splitlines()]
    calls = next(row["calls"] for row in rows if row.get("calls"))
    calls[0]["accepted"] = False
    for row in rows:
        print(json.dumps(row, separators=(",", ":"), sort_keys=True))
    sys.exit(0)
for line in sys.stdin:
    request = json.loads(line)
    if mode == "process": sys.exit(7)
    if mode == "timeout": time.sleep(120)
    if mode == "cardinality": continue
    if mode == "malformed": print("not-json", flush=True); continue
    if mode == "foreign": request["scope"]["job"] = "999999"
    failure = dict(kind="invalid",code="field-encoding",site="actions.nf",index=0,
                   detail="operational: untrusted text, not a category")
    if mode in ("unsupported", "operational", "provider", "unknown"):
        code = {{"operational":"unavailable","provider":"malformed",
                "unsupported":"capability","unknown":"other"}}[mode]
        failure.update(kind=mode,code=code,site=None,index=None)
    if mode == "unknown-code": failure["code"] = "unknown"
    if mode == "outside": failure["index"] = len(request["bundle"]["actions"])
    if mode == "wrong-site": failure["site"] = "outputs.cmu"
    if mode == "empty": failure = {{}}
    if mode == "extra": failure["extra"] = 1
    reply = dict(request=request,failure=failure)
    if mode == "legacy": reply = dict(request=request,rejected="source-invalid")
    if mode == "contradictory": reply.update(derived="00"*32,calls=[])
    data = json.dumps(reply, separators=(",", ":"), sort_keys=True)
    if mode == "duplicate": data = data.replace('"kind":','"kind":"invalid","kind":',1)
    if mode == "truncated": data = data[:-1]
    print(data, flush=True)
    if mode == "surplus": print(data, flush=True)
''')
    provider.chmod(0o700)
    blocks = originals(a.evidence)
    command = [str(a.worker), '--legacy-h600', str(ROOT / 'profiles/configured-regtest-nu7.json'),
               str(a.evidence / 'Prefix-complete/initialize.jsonl'),
               str(a.evidence / 'Prefix-complete/advance.jsonl'), str(a.sha), str(a.blake),
               str(a.native), str(a.pq), digest(a.pq),
               digest(ROOT / 'crates/bonsai-native/Cargo.lock'), str(provider)]
    identity = {str(p): digest(p) for p in (a.worker, a.test_worker, a.sha, a.blake, a.native, a.pq,
                 a.shielded, provider, a.evidence / 'Prefix-complete/initialize.jsonl',
                 a.evidence / 'Prefix-complete/advance.jsonl', ROOT / 'fixtures/nu8-acceptance/suffix.json')}
    (a.out / 'identity.json').write_text(json.dumps({'command': command, 'sha256': identity}, indent=2) + '\n')
    mode.write_text('healthy')
    with (a.out / 'stderr').open('xb') as err, subprocess.Popen(
            command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
        def receive(name):
            line = child.stdout.readline()
            if not line.endswith(b'\n'):
                raise RuntimeError('worker stopped: ' + name)
            (a.out / (name + '.json')).write_bytes(line)
            return json.loads(line)

        previous = receive('initial')

        def step(name, block, detach=0):
            nonlocal previous
            request = {'session': previous['session'], 'generation': previous['generation'],
                       'op': 'switch', 'detach': previous['issued'][:detach], 'blocks': [blocks[block]]}
            data = campaign.wire(request)
            (a.out / (name + '.request.json')).write_bytes(data)
            child.stdin.write(data)
            child.stdin.flush()
            previous = receive(name)
            return previous

        a600 = step('h600', 'h600')
        if a600['status'] != 'ok':
            raise AssertionError('h600: ' + str((a600['status'], a600['reason'])))
        control = None
        malformed = ('process', 'malformed', 'cardinality', 'unknown', 'unknown-code', 'provider',
                     'outside', 'wrong-site', 'empty', 'extra', 'legacy', 'contradictory',
                     'duplicate', 'truncated', 'surplus')
        for fault, status, reason in [
                *((name, 'provider', 'shielded: provider') for name in malformed),
                ('capability', 'operational', 'shielded capability'),
                ('foreign', 'stale', 'shielded association'),
                ('operational', 'operational', 'shielded provider'),
                ('unsupported', 'unsupported', 'shielded request'),
                ('rejected', 'rejected', 'shielded input'),
                ('false-receipt', 'rejected', 'shielded authorization')]:
            mode.write_text(fault)
            before = previous
            parked = a.out / 'provider-parked'
            if fault == 'capability':
                provider.rename(parked)
            try:
                result = step(fault, 'h601', detach=1 if before['height'] == 601 else 0)
            finally:
                if fault == 'capability':
                    parked.rename(provider)
            exact([result['status'], result['reason']], [status, reason], fault + ': classification')
            unpublished(fault, before, result)
            if fault in ('foreign', 'malformed', 'rejected', 'false-receipt') and not result['attempts'][0].get('shielded'):
                raise AssertionError(fault + ': missing shielded response trace')
            if fault == 'false-receipt':
                rows = result['attempts'][0]['shielded']
                if not any(call.get('accepted') is False for row in rows
                           for call in row['response'].get('calls', [])):
                    raise AssertionError('missing mutated false receipt')
            mode.write_text('healthy')
            healed = step('healthy-' + fault, 'h601', detach=1 if result['height'] == 601 else 0)
            continued(fault, result, healed, control)
            if control is None:
                control = healed
        # The adapter injections above are not native truth. Submit a separate
        # malformed field to the real producer, without relabelling its echo.
        request = control['attempts'][0]['shielded'][0]['request']
        request['bundle']['actions'][0]['nf'] = 'ff' * 32
        response = json.loads(subprocess.check_output([a.shielded], input=campaign.wire(request)))
        (a.out / 'native-invalid.json').write_bytes(campaign.wire(dict(request=request, response=response)))
        failure = response['failure']
        exact(response['request'], request, 'native refusal request')
        exact([failure[k] for k in ('kind', 'code', 'site', 'index')],
              ['invalid', 'field-encoding', 'actions.nf', 0], 'native refusal source')
        before = previous
        bad = step('bad-legacy-auth', 'h601-bad-legacy-auth', detach=1)
        unpublished('bad-legacy-auth', before, bad)
        if bad['status'] != 'rejected' or any('shielded' in x or 'recovery' in x for x in bad['attempts']):
            raise AssertionError('transparent prerequisite ordering')
        good = step('healthy-after-legacy', 'h601', detach=1 if bad['height'] == 601 else 0)
        continued('bad-legacy-auth', bad, good, control)
        child.stdin.close()
        if child.stdout.read() or child.wait() != 0:
            raise RuntimeError('worker exit')
    header_mode = a.out / 'header-mode'
    counter = a.out / 'header-calls'
    header = a.out / 'header-provider'
    header.write_text('#!' + sys.executable + '\n' + f'''import os, sys, time
with open({str(counter)!r}, "a") as f: f.write("call\\n")
if open({str(header_mode)!r}).read().strip() == "timeout": time.sleep(120)
os.execvp("python3", ["python3", "-I", "-S", "-B", "tools/nu8_header_provider.py"])
''')
    header.chmod(0o700)
    header_mode.write_text('healthy')
    mode.write_text('healthy')
    test_command = [str(a.test_worker), str(header), 'header-timeout', *command[1:]]
    (a.out / 'header-identity.json').write_text(json.dumps({
        'command': test_command, 'sha256': {str(header): digest(header)}}, indent=2) + '\n')
    with (a.out / 'header-stderr').open('xb') as err, subprocess.Popen(
            test_command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
        def receive_header(name):
            line = child.stdout.readline()
            if not line.endswith(b'\n'):
                raise RuntimeError('header worker stopped: ' + name)
            (a.out / (name + '.json')).write_bytes(line)
            return json.loads(line)

        current = receive_header('header-initial')

        def header_step(name, block):
            nonlocal current
            request = {'session': current['session'], 'generation': current['generation'],
                       'op': 'switch', 'detach': [], 'blocks': [block]}
            data = campaign.wire(request)
            (a.out / (name + '.request.json')).write_bytes(data)
            child.stdin.write(data)
            child.stdin.flush()
            current = receive_header(name)
            return current

        raw = bytearray.fromhex(blocks['h600']['sourceHex'])
        raw[100:104] = bytes(4)
        cheap = dict(blocks['h600'], sourceHex=raw.hex())
        initial = current
        result = header_step('header-cheap', cheap)
        if (result['status'], result['reason']) != ('rejected', 'header context') or counter.exists() or result['observed'] != initial['observed']:
            raise AssertionError('cheap header dispatched or published')
        unpublished('header-cheap', initial, result)
        before = result
        header_mode.write_text('timeout')
        result = header_step('header-timeout', blocks['h600'])
        unpublished('header-timeout', before, result)
        if (result['status'], result['reason']) != ('operational', 'Equihash timeout'):
            raise AssertionError('header timeout classification')
        if result['observed'] != initial['observed']:
            raise AssertionError('header timeout published state')
        header_mode.write_text('healthy')
        result = header_step('header-healthy', blocks['h600'])
        if result['status'] != 'ok' or counter.read_text().splitlines() != ['call', 'call']:
            raise AssertionError('header healthy continuation or dispatch count')
        child.stdin.close()
        if child.stdout.read() or child.wait() != 0:
            raise RuntimeError('header worker exit')
    for bounded, expected in [('request', ('operational', 'shielded representation')),
                              ('output', ('operational', 'shielded representation')),
                              ('timeout', ('operational', 'shielded timeout')),
                              ('unsupported', ('unsupported', 'shielded request'))]:
        # A reduced item bound is a representation-capability test, not a consensus rule.
        mode.write_text('healthy')
        bounded_command = [str(a.test_worker), str(header), bounded, *command[1:]]
        (a.out / ('bounded-' + bounded + '.command.json')).write_text(json.dumps(bounded_command) + '\n')
        with (a.out / ('bounded-' + bounded + '.stderr')).open('xb') as err, subprocess.Popen(
                bounded_command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
            def read_bounded(label):
                line = child.stdout.readline()
                if not line.endswith(b'\n'):
                    raise RuntimeError('bounded worker stopped: ' + label)
                (a.out / (label + '.json')).write_bytes(line)
                return json.loads(line)

            previous = read_bounded('bounded-' + bounded + '-initial')

            def send_bounded(label, block):
                nonlocal previous
                request = {'session': previous['session'], 'generation': previous['generation'],
                           'op': 'switch', 'detach': [], 'blocks': [blocks[block]]}
                data = campaign.wire(request)
                (a.out / (label + '.request.json')).write_bytes(data)
                child.stdin.write(data)
                child.stdin.flush()
                previous = read_bounded(label)
                return previous

            before = send_bounded('bounded-' + bounded + '-h600', 'h600')
            if before['status'] != 'ok':
                raise AssertionError('bounded setup: ' + bounded)
            if bounded == 'timeout':
                mode.write_text('timeout')
            failed = send_bounded('bounded-' + bounded + '-failure', 'h601')
            unpublished('bounded-' + bounded, before, failed)
            if (failed['status'], failed['reason']) != expected or failed['observed'] != before['observed']:
                raise AssertionError('bounded classification or state: ' + bounded)
            mode.write_text('healthy')
            healed = send_bounded('bounded-' + bounded + '-healthy', 'h601')
            continued('bounded-' + bounded, failed, healed, control)
            child.stdin.close()
            if child.stdout.read() or child.wait() != 0:
                raise RuntimeError('bounded worker exit: ' + bounded)
    print(a.out)


if __name__ == '__main__':
    main()
