#!/usr/bin/env python3
"""Run and reconsume source-bound deployment experiments.

The caller supplies a replayable genesis-to-A-1 prefix and independently mined
candidate files. A successful process observation is not a proof of native
provider correctness or independently authenticated public ancestry.
"""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess

import nu8_deployment_reference as reference
import nu8_acceptance_projection as projection
import nu8_header_provider as headers
from nu8_funded_prefix_mine import decode
from nu8_acceptance_exact import exact
import nu8_suffix as suffix
import v7_transparent_cases as transparent

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ('tools/nu8_deployment_driver.py', 'tools/nu8_deployment_reference.py',
           'tools/nu8_deployment_lineage.py', 'tools/nu8_suffix.py',
           'tools/nu8_header_provider.py', 'tools/nu8_acceptance_projection.py',
           'tools/nu8_funded_prefix_mine.py', 'tools/nu8_acceptance_exact.py',
           'lean/Zcash/Experimental/NU8/Acceptance/Domain.lean',
           'lean/Zcash/Experimental/NU8/Acceptance/Header.lean',
           'lean/Zcash/Runtime/NU8Prefix.lean', 'lean/Zcash/Runtime/NU8Acceptance.lean',
           'lean/Zcash/Runtime/NU8AcceptanceProbe.lean')


def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def state(response):
    return response['observed']['historical']['snapshot'][0]['state']


def check_coinbase(raw, height, plan):
    # This oracle intentionally qualifies only the generated, no-fee family.
    # It must not be used to assign coinbase-only economics to mixed blocks.
    if len(raw) < 1492 or raw[1487] != 1:
        raise ValueError('not a single-transaction 200/9 block')
    version = int.from_bytes(raw[1488:1492], 'little') & 0x7fffffff
    outputs = [transparent.legacy(plan['claim'], b'\x51')]
    if version == 7:
        tx = suffix.v7_coinbase(0x42e13092, height, plan['subsidy'], plan['deposits'], outputs)
    elif version in (5, 6):
        tx = suffix.old_coinbase(version, 0x42e13092, height, outputs)
    else:
        raise ValueError('unsupported coinbase version')
    if raw[1488:] != tx:
        raise ValueError('not the independently planned coinbase-only candidate')


def check(profile, steps, initial, records):
    activation = profile['consensus']['activations']['nu8']
    if initial['status'] != 'initialized' or initial['height'] != activation - 1:
        raise ValueError('worker did not replay the activation predecessor')
    if initial['observed']['nu8Activation'] != activation:
        raise ValueError('activation mismatch')
    exact([initial['generation'], initial['issued'], initial['observed']['fdldf']], [0, [], 0],
          'foreign activation controller or nonzero opening FDLDF')
    before = initial
    deferred = {}
    positives = [bytes.fromhex(record['request']['blocks'][0]['sourceHex'])
                 for spec, record in zip(steps, records) if spec['kind'] == 'eligible']
    if len(steps) != len(records):
        raise ValueError('missing transcript steps')
    for spec, record in zip(steps, records):
        req, after = record['request'], record['response']
        raw = bytes.fromhex(req['blocks'][0]['sourceHex'])
        if sha(raw) != spec['sha256'] or req['blocks'][0]['receivedAt'] != spec['receivedAt']:
            raise ValueError('candidate bytes or check time changed')
        generation = before['generation']
        exact(req, {'op': 'switch', 'session': initial['session'], 'generation': generation, 'detach': [],
                    'blocks': [{'sourceHex': raw.hex(), 'receivedAt': spec['receivedAt']}]}, 'request scope')
        exact([after['session'], after['generation']], [initial['session'], generation + 1],
              'failure or success reused an attempt generation')
        kind = spec['kind']
        expected = {'accept': ('ok', ''), 'eligible': ('ok', ''),
                    'deferred': ('timeDeferred', 'local-future'),
                    'permanent': ('rejected', 'header context')}[kind]
        if (after['status'], after['reason']) != expected:
            raise ValueError('unexpected outcome: ' + str((after['status'], after['reason'])))
        if kind in ('deferred', 'permanent'):
            if kind == 'permanent' and spec.get('challenge'):
                if len(positives) != 1:
                    raise ValueError('negative controls require one eligible reference candidate')
                original = positives[0]
                challenge = spec['challenge']
                if challenge not in ('difficulty', 'median') or raw[:100] != original[:100] or raw[1487:] != original[1487:]:
                    raise ValueError('negative differs beyond its intended header field')
                if challenge == 'difficulty':
                    if raw[100:104] != original[100:104] or raw[104:108] == original[104:108]:
                        raise ValueError('difficulty control did not alter only nBits')
                else:
                    times = projection._page_contents(before['observed']['historical']['snapshot'])['headers']
                    median = sorted(row['time'] for row in times[-11:])[5]
                    if raw[104:108] != original[104:108] or int.from_bytes(raw[100:104], 'little') > median:
                        raise ValueError('median control is not at or before parent median')
                target = decode(int.from_bytes(raw[104:108], 'little'))
                digest = hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()
                if not headers.verify(raw[:1487], 200, 9) or int.from_bytes(digest, 'little') > target:
                    raise ValueError('negative header lacks valid Equihash or proof of work')
            exact([after['height'], after['observed'], after['issued']],
                  [before['height'], before['observed'], before['issued']], 'failure published state')
            if kind == 'deferred':
                deferred[spec['pair']] = (raw, spec['receivedAt'], before['height'])
        else:
            exact([after['height'], after['issued']], [before['height'] + 1, [generation, *before['issued']]],
                  'wrong published height or retained generation')
            if kind == 'eligible':
                original, earlier, height = deferred.pop(spec['pair'])
                if raw != original or spec['receivedAt'] <= earlier or before['height'] != height:
                    raise ValueError('not an unchanged deferred candidate on the same parent')
            previous, child = state(before), state(after)
            plan = reference.rewards(profile['consensus'], after['height'], previous['nsmValueBalance'])
            check_coinbase(raw, after['height'], plan)
            if child['nsmValueBalance'] != plan['reserve']:
                raise ValueError('reserve differs from independent integer oracle')
            deposits = dict(plan['deposits'])
            if child['deferredValueBalance'] != previous['deferredValueBalance'] + deposits.get(0, 0):
                raise ValueError('deferred lockbox differs from independent oracle')
            if after['observed']['fdldf'] != before['observed']['fdldf'] + deposits.get(1, 0):
                raise ValueError('future lockbox differs from independent oracle')
        before = after
    if deferred:
        raise ValueError('deferred candidate lacks eligible recheck')


def check_trace(profile_data, steps, initial, records):
    """Bind the abstract retry checks to the actual worker log, tip and work."""
    profile = json.loads(profile_data)
    check(profile, steps, initial, records)
    digest = sha(profile_data)
    activation = profile['consensus']['activations']['nu8']
    exact([initial['observed']['historical']['profile']['profileSha256'], state(initial)['profileSha256'],
           initial['observed']['historical']['profile']['consensus'], initial['phase'], initial['attempts']],
          [digest, digest, profile['consensus'], 'historical', []], 'foreign deployment replay')
    before = initial
    for i, record in enumerate(records):
        after, request = record['response'], record['request']
        raw = bytes.fromhex(request['blocks'][0]['sourceHex'])
        parent, child = state(before), state(after)
        if len(after['attempts']) != 1:
            raise ValueError('missing or duplicated worker attempt')
        attempt = after['attempts'][0]
        installed = after['status'] == 'ok'
        exact([attempt['generation'], attempt['treeJob'], attempt['status'], attempt['parent'], attempt['profile'],
               attempt['height'], attempt['receivedAt'], raw[4:36][::-1].hex(), after['progress'], after['basis']],
              [i, i + 1, after['status'], parent['tip'], digest, before['height'] + 1,
               request['blocks'][0]['receivedAt'], parent['tip'], int(installed), initial['basis']],
              'foreign attempt or unretired retry')
        if installed:
            tip = hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()[::-1].hex()
            work = (1 << 256) // (decode(int.from_bytes(raw[104:108], 'little')) + 1)
            exact(attempt['scope'], {'block': tip, 'fingerprint': sha(raw), 'session': initial['session'],
                                     'generation': i}, 'foreign successful response')
            exact([after['phase'], child['tip'], child['height'], int(child['chainWork']), child['profileSha256'],
                   child['history']['branchId'], child['history']['leafCount'], attempt['stages']],
                  ['modern', tip, after['height'], int(parent['chainWork']) + work, digest, 0x42e13092,
                   after['height'] + 1 - activation,
                   ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed']],
                  'wrong installed child or activation epoch')
        else:
            exact([attempt['earlySource'], attempt['stages'], attempt['reason'], after['phase']],
                  [sha(raw), ['admitted', 'prepared'], after['reason'], before['phase']], 'early failure scope')
        before = after


def run(a):
    profile_data = a.profile.read_bytes()
    profile = json.loads(profile_data)
    init = json.loads(a.initialize.read_bytes())
    if (init['profileSha256'], init['profileId'], init['consensus'], init['zebraCompatible']) != (
            sha(profile_data), profile['profileId'], profile['consensus'], profile['network']['zebraCompatible']):
        raise ValueError('genesis does not bind the exact profile')
    spec = json.loads(a.cases.read_bytes())
    steps = spec['steps']
    inputs = []
    for row in steps:
        raw = (a.cases.parent / row['file']).read_bytes()
        if sha(raw) != row['sha256']:
            raise ValueError('candidate digest mismatch')
        inputs.append({'sourceHex': raw.hex(), 'receivedAt': row['receivedAt']})
    programs = {name: getattr(a, name) for name in ('worker', 'sha', 'blake', 'native', 'pq', 'shielded')}
    sources = {name: sha((ROOT / name).read_bytes()) for name in SOURCES}
    program_hashes = {k: sha(v.read_bytes()) for k, v in programs.items()}
    lock = ROOT / 'crates/bonsai-native/Cargo.lock'
    lock_sha = sha(lock.read_bytes())
    command = [str(programs['worker']), str(a.profile), str(a.initialize), str(a.advance),
               str(a.sha), str(a.blake), str(a.native), str(a.pq), program_hashes['pq'],
               lock_sha, str(a.shielded)]
    a.output.mkdir(parents=True, exist_ok=False)
    with (a.output / 'stderr').open('wb') as err, subprocess.Popen(command, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as proc:
        def receive():
            line = proc.stdout.readline()
            if not line.endswith(b'\n'):
                raise RuntimeError('worker closed; see stderr')
            return json.loads(line)
        initial = receive()
        previous = initial
        records = []
        for block in inputs:
            req = {'op': 'switch', 'session': previous['session'], 'generation': previous['generation'],
                   'detach': [], 'blocks': [block]}
            proc.stdin.write(encoded(req)); proc.stdin.flush()
            previous = receive()
            records.append({'request': req, 'response': previous})
        proc.stdin.close()
        if proc.stdout.read() or proc.wait() != 0:
            raise RuntimeError('worker failed after transcript')
    check_trace(profile_data, steps, initial, records)
    if sources != {name: sha((ROOT / name).read_bytes()) for name in SOURCES} or program_hashes != {
            k: sha(v.read_bytes()) for k, v in programs.items()} or lock_sha != sha(lock.read_bytes()):
        raise ValueError('source, provider or lock changed during execution')
    result = {'profileSha256': sha(profile_data), 'initializeSha256': sha(a.initialize.read_bytes()),
              'advanceSha256': sha(a.advance.read_bytes()), 'casesSha256': sha(a.cases.read_bytes()),
              'programs': program_hashes, 'sources': sources, 'lockSha256': lock_sha,
              'host': platform.platform(), 'initial': initial, 'records': records}
    (a.output / 'transcript.json').write_bytes(encoded(result))


def verify(a):
    result = json.loads((a.output / 'transcript.json').read_bytes())
    for name in ('profile', 'initialize', 'advance', 'cases'):
        if sha(getattr(a, name).read_bytes()) != result[name + 'Sha256']:
            raise ValueError(name + ' input changed')
    if result['sources'] != {name: sha((ROOT / name).read_bytes()) for name in SOURCES}:
        raise ValueError('qualification source changed')
    if result['lockSha256'] != sha((ROOT / 'crates/bonsai-native/Cargo.lock').read_bytes()):
        raise ValueError('qualification lock changed')
    steps = json.loads(a.cases.read_bytes())['steps']
    for row in steps:
        if sha((a.cases.parent / row['file']).read_bytes()) != row['sha256']:
            raise ValueError('candidate file changed')
    check_trace(a.profile.read_bytes(), steps, result['initial'], result['records'])
    print('Transcript checks passed; verifier did not execute worker or authenticate provenance.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=('run', 'verify'))
    for key in ('profile', 'initialize', 'advance', 'cases', 'output'):
        p.add_argument('--' + key, required=True, type=Path)
    for key in ('worker', 'sha', 'blake', 'native', 'pq', 'shielded'):
        p.add_argument('--' + key, type=Path)
    a = p.parse_args()
    if a.mode == 'run':
        if any(getattr(a, key) is None for key in ('worker', 'sha', 'blake', 'native', 'pq', 'shielded')):
            p.error('run requires all six provider paths')
        run(a)
    else:
        verify(a)


if __name__ == '__main__':
    main()
