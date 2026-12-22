#!/usr/bin/env python3
"""Run and reconsume source-bound deployment experiments.

The caller supplies a replayable genesis-to-A-1 prefix and independently mined
candidate files. A successful process observation is not a proof of native
provider correctness or independently authenticated public ancestry.
"""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import platform
import subprocess

import nu8_deployment_reference as reference
import nu8_acceptance_projection as projection
import nu8_deployment_projection as deployment_projection
import nu8_header_provider as headers
from nu8_funded_prefix_mine import decode
from nu8_acceptance_exact import exact
import nu8_suffix as suffix
import v7_transparent_cases as transparent

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ('tools/nu8_deployment_driver.py', 'tools/nu8_deployment_reference.py',
           'tools/nu8_deployment_lineage.py', 'tools/nu8_suffix.py',
           'tools/nu8_header_provider.py', 'tools/nu8_acceptance_projection.py',
           'tools/nu8_deployment_projection.py', 'tools/historical_nu63_evidence.py',
           'tools/nu8_deployment_resolution.py', 'tools/nu8_deployment_trees.py',
           'tools/nu8_acceptance_scripts.py', 'tools/nu8_acceptance_trees.py',
           'tools/v7_digest_reference.py', 'tools/v7_legacy_reference.py',
           'fixtures/nu8-acceptance/deployment-tree-primitives.json',
           'tools/typed_coin_reference.py', 'tools/fees_reference.py', 'tools/v7_block_reference.py',
           'tools/v7_shielded_reference.py', 'tools/v7_state_tree_reference.py',
           'tools/v5_cases.py', 'tools/v6_reference.py', 'tools/v7_transparent_cases.py',
           'tools/nu8_funded_prefix_mine.py', 'tools/nu8_acceptance_exact.py',
           'lean/Zcash/Experimental/NU8/Acceptance/Domain.lean',
           'lean/Zcash/Experimental/NU8/Acceptance/Header.lean',
           'lean/Zcash/Runtime/NU8Prefix.lean', 'lean/Zcash/Runtime/NU8Acceptance.lean',
           'lean/Zcash/Runtime/NU8AcceptanceProbe.lean')

# SHA-256 of encoded([sources, programs]) for the five fc729b5b observations.
# Neither the historical producer nor the binary identities are the new reader.
RETAINED_PRODUCER = '9aa5b71fc946c61153ad39f2a2a4e0f81e19eea64d2bb3c4da2e7fc434675173'

# Producer identity recorded in the reviewed 338ad48f A500/A600/A642 evidence.
# This is intentionally distinct from the current reader identity.
REVIEWED_SOURCES = {
    'lean/Zcash/Experimental/NU8/Acceptance/Domain.lean': '815555e08bac14accfd238a66f136a64a4334230be0d261c3c6a8273c1b7d8b5',
    'lean/Zcash/Experimental/NU8/Acceptance/Header.lean': 'd99fdbcbc05809aa856bbb8b64f95af82498e5ac79b478c5419e5d915f2e8558',
    'lean/Zcash/Runtime/NU8Acceptance.lean': '72d596af00bf61ae3ff4f3c1a66c3f4c105c7317483ef4f5e2f60528cdbc7003',
    'lean/Zcash/Runtime/NU8AcceptanceProbe.lean': 'fa281ff109faafcc4413cc610ab4146cbba956013c0209b63925bd743e041480',
    'lean/Zcash/Runtime/NU8Prefix.lean': '9b8daa7bdb2c188d00ed96fa6ef9f13efbecb893b96a85ad8cfa3e2e599cb68f',
    'tools/nu8_acceptance_exact.py': '7da6c5cb23f9dfa7e157668d9abc4c4ceee0d1c9edce7750249cf39eca15ff46',
    'tools/nu8_acceptance_projection.py': '85d8ec028a772be5821577f5774fda1baa423451d69577589255bd5c5515af3d',
    'tools/nu8_deployment_driver.py': '6d44f3cfdc712459a8364220bdcead0887d971815f003a777b060db104ae0fa9',
    'tools/nu8_deployment_lineage.py': '9ce12babfb44d932daa83895da9604aa5a0412e23771746c89fa24bb0427f5dd',
    'tools/nu8_deployment_reference.py': 'fded4ffafcb4ea34ab63ece58ae456c92b3dd343a5f559c9b9e6a7948a92290f',
    'tools/nu8_funded_prefix_mine.py': '5c8b39e8b7398274c70725f72703f1c34901d941aee69182feb2094651af3a1a',
    'tools/nu8_header_provider.py': 'bc2a87ef7ed93bb6cf37dd9c88e486db69b372ce559ba843049b9c3c40056685',
    'tools/nu8_suffix.py': 'e371ce7add8ea76987f480c2f0dea971f5c7638dd85bdf293a27f698ef9fbd94',
}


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


def check(profile, steps, initial, records, *, _complete_projection=False):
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
            if raw[1487] == 1:
                check_coinbase(raw, after['height'], plan)
            elif raw[1487] != 2 or not _complete_projection:
                raise ValueError('mixed transactions require complete projection')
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
    check(profile, steps, initial, records, _complete_projection=True)
    digest = sha(profile_data)
    activation = profile['consensus']['activations']['nu8']
    projector = deployment_projection.Projection(profile, digest, initial['observed'])
    exact([initial['observed']['historical']['profile']['profileSha256'], state(initial)['profileSha256'],
           initial['observed']['historical']['profile']['consensus'], initial['phase'], initial['attempts']],
          [digest, digest, profile['consensus'], 'historical', []], 'foreign deployment replay')
    response_fields = {'announced', 'attempts', 'basis', 'generation', 'height', 'issued', 'observed',
                       'phase', 'progress', 'reason', 'session', 'status'}
    exact(set(initial), response_fields, 'initial response schema')
    exact(initial['announced'], None, 'initial announcement')
    before = initial
    for i, record in enumerate(records):
        exact(set(record), {'request', 'response'}, 'transcript record schema')
        after, request = record['response'], record['request']
        exact(set(after), response_fields, 'response schema')
        exact(after['announced'], None, 'unexpected announcement')
        raw = bytes.fromhex(request['blocks'][0]['sourceHex'])
        parent, child = state(before), state(after)
        if len(after['attempts']) != 1:
            raise ValueError('missing or duplicated worker attempt')
        attempt = after['attempts'][0]
        installed = after['status'] == 'ok'
        common = {'action', 'generation', 'height', 'parent', 'profile', 'receivedAt', 'sapling',
                  'stages', 'status', 'treeJob'}
        successful = {'charges', 'deferred', 'equihash', 'fdldf', 'history', 'old', 'recovery',
                      'resolution', 'revision', 'scope', 'shielded', 'transparent'}
        exact(set(attempt), common | (successful if installed else {'earlySource', 'reason'}), 'attempt schema')
        exact([attempt['generation'], attempt['treeJob'], attempt['status'], attempt['parent'], attempt['profile'],
               attempt['height'], attempt['receivedAt'], raw[4:36][::-1].hex(), after['progress'], after['basis']],
              [i, i + 1, after['status'], parent['tip'], digest, before['height'] + 1,
               request['blocks'][0]['receivedAt'], parent['tip'], int(installed), initial['basis']],
              'foreign attempt or unretired retry')
        if installed:
            projector.accept(before['observed'], after['observed'], raw, attempt=attempt,
                             session=initial['session'], generation=i)
            tip = hashlib.sha256(hashlib.sha256(raw[:1487]).digest()).digest()[::-1].hex()
            work = (1 << 256) // (decode(int.from_bytes(raw[104:108], 'little')) + 1)
            exact([after['phase'], child['tip'], child['height'], int(child['chainWork']), child['profileSha256'],
                   child['history']['branchId'], child['history']['leafCount'], attempt['stages']],
                  ['modern', tip, after['height'], int(parent['chainWork']) + work, digest, 0x42e13092,
                   after['height'] + 1 - activation,
                   ['admitted', 'prepared', 'planned', 'collected', 'authorized', 'built', 'constructed']],
                  'wrong installed child or activation epoch')
        else:
            exact([attempt['earlySource'], attempt['stages'], attempt['reason'], after['phase'],
                   attempt['action'], attempt['sapling']],
                  [sha(raw), ['admitted', 'prepared'], after['reason'], before['phase'], [], []],
                  'early failure scope')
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


def controls(profile_data, steps, initial, records):
    """Challenge loaded observations in memory, after a successful baseline."""
    check_trace(profile_data, steps, initial, records)
    labels = []
    def set_state(o, key, value):
        o['historical']['snapshot'][0]['state'][key] = value
    def headers(o):
        return next(x['entries'] for x in o['historical']['snapshot'] if x.get('component') == 'headers')
    def coin_duplicate(o):
        o['entries'].append(deepcopy(o['entries'][0]))
    def coin_reorder(o):
        o['entries'][0], o['entries'][1] = o['entries'][1], o['entries'][0]
    def missing_headers(o):
        o['historical']['snapshot'] = [x for x in o['historical']['snapshot'] if x.get('component') != 'headers']
    mutations = {
        'empty-inventory': lambda o: o.update(entries=[]),
        'duplicate-inventory': coin_duplicate,
        'reordered-inventory': coin_reorder,
        'transparent-balance': lambda o: set_state(o, 'transparentValueBalance', o['historical']['snapshot'][0]['state']['transparentValueBalance'] + 1),
        'sapling-balance': lambda o: set_state(o, 'saplingValueBalance', o['historical']['snapshot'][0]['state']['saplingValueBalance'] + 1),
        'sapling-root': lambda o: set_state(o, 'saplingRoot', '00' * 32),
        'mmr-root': lambda o: o['historical']['snapshot'][0]['state']['history'].update(root='00' * 32),
        'missing-headers': missing_headers,
        'reordered-headers': lambda o: headers(o).reverse(),
        'child-profile': lambda o: set_state(o, 'profileId', 'foreign'),
        'activation': lambda o: o.update(nu8Activation=o['nu8Activation'] + 1),
        'missing-maps': lambda o: o['historical'].update(maps={}),
        'reserve': lambda o: set_state(o, 'nsmValueBalance', o['historical']['snapshot'][0]['state']['nsmValueBalance'] + 1),
        'wrong-type': lambda o: o.update(fdldf=str(o['fdldf'])),
        'extra-field': lambda o: o.update(unexpected=True),
        'redundant-reserve': lambda o: o['historical'].update(nsmRaw=o['historical']['nsmRaw'] + 1),
        'reordered-map': lambda o: o['historical']['maps']['prefix'].reverse(),
        'wrong-page-type': lambda o: o['historical']['snapshot'][1].update(schemaVersion=True),
        'duplicate-page': lambda o: o['historical']['snapshot'].insert(2, deepcopy(o['historical']['snapshot'][1])),
        'modern-redundant-root': lambda o: o['historical']['modern']['pools']['orchard'].update(root='00' * 32),
    }
    for i, record in enumerate(records):
        if record['response']['status'] != 'ok':
            continue
        for label, mutate in mutations.items():
            altered = list(records)
            changed = dict(record)
            changed['response'] = deepcopy(record['response'])
            mutate(changed['response']['observed'])
            altered[i] = changed
            try:
                check_trace(profile_data, steps[:i + 1], initial, altered[:i + 1])
            except ValueError:
                labels.append(f'{i}:{label}')
            else:
                raise AssertionError(f'accepted state mutation survived: {i}:{label}')
    if not labels:
        raise ValueError('no accepted state to challenge')
    for i, record in enumerate(records):
        if record['response']['status'] == 'ok':
            continue
        altered = list(records)
        changed = dict(record)
        changed['response'] = deepcopy(record['response'])
        changed['response']['observed']['historical']['snapshot'][0]['state']['tip'] = '00' * 32
        altered[i] = changed
        try:
            check_trace(profile_data, steps, initial, altered)
        except ValueError as error:
            if str(error) != 'failure published state':
                raise AssertionError(f'wrong failure-publication control boundary: {i}: {error}') from error
            labels.append(f'{i}:failure-publication')
        else:
            raise AssertionError(f'failure publication mutation survived: {i}')
    return labels


def qualify(output, *, profile, initialize, advance, cases, reviewed=False):
    result = json.loads((output / 'transcript.json').read_bytes())
    for name, path in [('profile', profile), ('initialize', initialize), ('advance', advance), ('cases', cases)]:
        if sha(path.read_bytes()) != result[name + 'Sha256']:
            raise ValueError(name + ' input changed')
    producer = sha(encoded([result['sources'], result['programs']]))
    if reviewed:
        exact(result['sources'], REVIEWED_SOURCES, 'reviewed producer source identity changed')
    elif producer != RETAINED_PRODUCER:
        exact(result['sources'], {name: sha((ROOT / name).read_bytes()) for name in SOURCES},
              'qualification producer source identity changed')
    if result['lockSha256'] != sha((ROOT / 'crates/bonsai-native/Cargo.lock').read_bytes()):
        raise ValueError('qualification lock changed')
    steps = json.loads(cases.read_bytes())['steps']
    for row in steps:
        if sha((cases.parent / row['file']).read_bytes()) != row['sha256']:
            raise ValueError('candidate file changed')
    check_trace(profile.read_bytes(), steps, result['initial'], result['records'])
    return result, steps


def verify(a):
    result, steps = qualify(a.output, profile=a.profile, initialize=a.initialize, advance=a.advance,
                            cases=a.cases, reviewed=a.mode.endswith('-reviewed'))
    if a.mode in ('controls', 'controls-reviewed'):
        labels = controls(a.profile.read_bytes(), steps, result['initial'], result['records'])
        print('Rejected semantic controls:', ', '.join(labels))
    print('Transcript checks passed; verifier did not execute worker or authenticate provenance.')
    print('Producer sources and programs SHA256:', sha(encoded([result['sources'], result['programs']])))
    reader_sources = {name: sha((ROOT / name).read_bytes()) for name in SOURCES if not name.startswith('lean/')}
    print('Current reader sources SHA256:', json.dumps(reader_sources, sort_keys=True))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=('run', 'verify', 'verify-reviewed', 'controls', 'controls-reviewed'))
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
