#!/usr/bin/env python3
"""Run the configured NU8 worker, or reconsume its original JSONL observations.

Only `run` starts executables. `verify` cannot attach a new executable identity
or upgrade the native-meaning, supplied-parent or modern comparison boundary.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess

import nu8_acceptance_projection as projection
import nu8_header_provider as headers

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'Prefix-complete/'
PINS = {
    PREFIX + 'initialize.jsonl': '1f5cbda8e0e0e43d425578c078ba265feb8056af09dfa33e4c578c3300b1ec76',
    PREFIX + 'advance.jsonl': 'f976bcaccde6d97deffa52a78332d7df5e831378db104052fa174f833f9de268',
    PREFIX + 'h599.json': 'e982fadeba7629b7b13a4d9025eef8d95adec9b29b27ea683e573b5ecd82fe7c',
    'MixedFixtures/funded-h600.raw': 'e371a2eec10dba64317c5b369a35b13dc63f1a4ad3e628336947c7afdbea85b0',
    'ShieldedFixtures/h602-ironwood.json': '2d9508fa2cb4e99d64191be7db2976aa657580f91b982b7576f72cf4647a7a36',
    'MixedFixtures/h603.raw': '79bc43f3cffdf8f39abe7361bab7c51c5665cd79511cbaefb2c679bbac647098',
    'ShieldedFixtures/h603-sapling.json': '400dc0c4f392fb2f077e543147a52cc8229f6ad29bfbbb4cbc49c0052266efef',
    'ShieldedFixtures/h603-orchard.json': 'e30a3e209b805ec61d5751a9f5f0b103a18834808369779375f77532c9fb3905',
}
SOURCES = {
    'fixtures/nu8-acceptance/suffix.json': '425f88d53b1a1d3a6603080d79aee11191fc5204d989b8bad5dd5913d5f43536',
    'fixtures/nu8-acceptance/suffix-spends.json': '877185576d5818bacda8da83c1e0e3e369a5a492c2c0caf64d80337b39e8a55f',
    'decisions/modern-conformance.json': '43811e7e1f1f7e15e06109b7dae1daf7ae3f24e5ee573a75b26ef5c8873310c7',
    'profiles/configured-regtest-nu7.json': 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
    'fixtures/nu8-economics/configured-regtest-nu8-funded.json': 'e2f9817806dd36f96be3f99a92aa5f1f93095b1febe6c8124a92af78d3453421',
}
COMPONENTS = ('worker', 'controls', 'sha', 'blake', 'native', 'pq', 'shielded')
A, B, C, D = 'h600', 'h601', 'h602', 'h603'
ALT, FUNDED = 'h600-competing', 'funded-h600'
ANCHOR = 'Zcash.Experimental.NU8.ShieldedState.Inventory.Error.'
IRON = ' (Zcash.Experimental.NU8.ShieldedState.Pool.ironwood)'
REJECT = {'h601-bad-legacy-auth': 'legacyScript', 'h601-foreign-anchor': ANCHOR + 'anchor' + IRON,
          'h602-wrong-subsidy': 'funding', 'h602-wrong-deposit': 'funding',
          'h602-reused-input': 'missing', 'h602-reused-nullifier': ANCHOR + 'duplicate' + IRON}
DAMAGE = {'parent': 'transparent association', 'old': 'old script association',
          'omitted': 'shielded association', 'messages': 'shielded association',
          'pq-cost': 'transparent association', 'revision': 'recovery association',
          'summary': 'summary', 'root': 'history comparison disagreement',
          'reset': 'history comparison disagreement'}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(path):
    with path.open('rb') as f:
        h = sha256()
        for chunk in iter(lambda: f.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def wire(obj):
    return (json.dumps(obj, separators=(',', ':'), sort_keys=True) + '\n').encode()


def inputs(root):
    for folder, pins in [(root, PINS), (ROOT, SOURCES)]:
        for name, value in pins.items():
            require(digest(folder / name) == value, 'pinned input: ' + name)
    cases = json.loads((ROOT / 'fixtures/nu8-acceptance/suffix.json').read_bytes())['cases']
    result = {}
    for case in cases:
        name = case['id']
        data = bytes.fromhex(case['rawHex'])
        require(name not in result and sha256(data).hexdigest() == case['sha256'], name)
        require(sha256(sha256(data[:1487]).digest()).digest()[::-1].hex() == case['headerHash'], name)
        if name not in REJECT:
            require((root / 'MixedFixtures' / (name + '.raw')).read_bytes() == data, name + ' original')
        result[name] = {'sourceHex': data.hex(), 'receivedAt': case['receivedAt']}
    require(set(result) == {A, B, C, ALT, *REJECT}, 'case inventory')
    for name in (FUNDED, D):
        raw = (root / 'MixedFixtures' / (name + '.raw')).read_bytes()
        result[name] = {'sourceHex': raw.hex(), 'receivedAt': int.from_bytes(raw[100:104], 'little')}
    spends = json.loads((ROOT / 'fixtures/nu8-acceptance/suffix-spends.json').read_bytes())
    require(result[D] == {'sourceHex': spends['rawHex'], 'receivedAt': spends['receivedAt']}, 'historical notes')
    for name, row in result.items():
        require(headers.verify(bytes.fromhex(row['sourceHex'])[:1487], 200, 9), name + ' Equihash')
    return result


@dataclass(frozen=True)
class Step:
    name: str
    blocks: tuple = ()
    detach: int = 0
    status: str = 'ok'
    reason: str = ''
    op: str = 'switch'
    fault: str = ''

    def issued(self):
        if self.op in ('prepare', 'foreign', 'expired'):
            return 0
        return max(1, len(self.blocks))

    def request(self, blocks, prev):
        g, session = prev['generation'], prev['session']
        if self.op == 'expired':
            g -= 1
        if self.op == 'foreign':
            session += 1
        base = {'session': session, 'generation': g}
        if self.op in ('prepare', 'resume'):
            return {**base, 'op': self.op, 'block': blocks[self.blocks[0]]}
        return {**base, 'op': 'switch', 'detach': prev['issued'][:self.detach],
                'blocks': [blocks[k] for k in self.blocks]}


def sessions():
    real = [Step(A, (A,)), Step(B, (B,)), Step(C, (C,)), Step(D, (D,)), Step('detach-spends', (), 1),
            Step('detach-one', (), 1),
            Step('prepare-reapply', (C,), op='prepare'), Step('reapply', (C,), op='resume'),
            Step('rollback-activation', (), 3), Step('prepare-activation', (A,), op='prepare'),
            Step(ALT, (ALT,)), Step('abandon-competitor', (), 1),
            Step('same-tip-retired', (A,), status='stale', reason='pending owner', op='resume'),
            Step('rebuild', (A, B, C)), Step('wrong-session', (), 0, 'stale', 'session/generation', 'foreign'),
            Step('expired-generation', (), 0, 'stale', 'session/generation', 'expired'),
            Step('alternate', (ALT,), 3), Step('restore-primary', (A, B, C, D), 1)]
    cold = [Step('cold-' + k, (k,)) for k in (A, B, C, D)]
    cold.append(Step('cold-detach-spends', (), 1))
    for k, reason in REJECT.items():
        height = int(k[1:4])
        cold.extend([Step(k, (k,), 603 - height, 'rejected', reason),
                     Step('healthy-' + k, (B, C) if height == 601 else (C,), 603 - height)])
    controls = [Step('challenge-' + k, (k,)) for k in (A, B, C)]
    for k, reason in DAMAGE.items():
        old = k in ('old', 'parent', 'omitted')
        controls.extend([Step('damage-' + k, (B,) if old else (C,), 2 if old else 1,
                              'provider', reason, fault=k),
                         Step('heal-' + k, (B, C) if old else (C,), 2 if old else 1)])
    # Prepare the real next child. Rebuild a suffix from the retained cut and
    # fail *after* H601, H602 authorization, checked trees and history.
    controls.extend([Step('leave-coin-live', (), 1), Step('pending-before-failure', (C,), op='prepare'),
                     Step('late', (A, B, C), 2, 'operational', 'late comparison unavailable', fault='late'),
                     Step('response-after-failed-switch', (C,), status='stale', reason='pending owner', op='resume'),
                     Step('retired', (C,), status='stale', reason='recovery', fault='retired'),
                     Step('healed-late', (C,))])
    funded = [Step(FUNDED, (FUNDED,)), Step('funded-foreign-revision', (FUNDED,), 1,
                                             'provider', DAMAGE['revision'], fault='revision'),
              Step('funded-rollback', (), 1), Step('funded-reapply', (FUNDED,))]
    return {'h599': real, 'cold-h599': cold, 'challenge-h599': controls, 'funded-h599': funded}


def plan(root, steps):
    g = 0
    controls = []
    for step in steps:
        g += step.issued()
        if step.fault:
            fault = step.fault
            if fault in ('root', 'reset'):
                wrong = projection._history(root, C, challenge=fault)['root']
                fault += '=' + str(int(wrong, 16))
            controls.append(f'{g - 1}:{fault}')
    return ','.join(controls)


def execute(root, blocks, paths, name, steps):
    directory = root / 'Campaign'
    cmd = [paths['worker']]
    controls = plan(root, steps)
    if controls:
        basis = 'supplied-funded' if name == 'funded-h599' else 'historical'
        cmd = [paths['controls'], basis, controls]
    cmd += [ROOT / 'profiles/configured-regtest-nu7.json', root / PREFIX / 'initialize.jsonl',
            root / PREFIX / 'advance.jsonl', paths['sha'], paths['blake'], paths['native'], paths['pq'],
            digest(paths['pq']), digest(ROOT / 'crates/bonsai-native/Cargo.lock'), paths['shielded']]
    with (directory / (name + '.stderr')).open('xb') as err, subprocess.Popen(
            cmd, cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err) as child:
        def receive(key):
            line = child.stdout.readline()
            require(line.endswith(b'\n'), 'worker stopped: ' + key)
            (directory / (key + '.json')).write_bytes(line)
            return json.loads(line)
        previous = receive(name)
        for step in steps:
            request = wire(step.request(blocks, previous))
            (directory / (step.name + '.request.json')).write_bytes(request)
            child.stdin.write(request)
            child.stdin.flush()
            previous = receive(step.name)
            require((previous['status'], previous['reason']) == (step.status, step.reason),
                    f"{step.name}: {previous['status']}/{previous['reason']}")
        child.stdin.close()
        require(not child.stdout.read() and child.wait() == 0, 'worker exit ' + name)


def run(root, paths, revision):
    blocks = inputs(root)
    directory = root / 'Campaign'
    directory.mkdir()
    workers = sessions()
    def describe(path):
        return {'bytes': path.stat().st_size, 'sha256': digest(path), 'file': subprocess.check_output(
            ['file', '-b', path], text=True).strip(), 'name': path.name}
    identity = {'basis': 'configured-regtest-nu7, overridden at genesis; funded is supplied only',
                'revision': revision, 'host': platform.system() + '-' + platform.machine(),
                'lean': (ROOT / 'lean/lean-toolchain').read_text().strip(),
                'programs': {k: describe(p) for k, p in paths.items()},
                'lockSha': digest(ROOT / 'crates/bonsai-native/Cargo.lock'),
                'source': {k: digest(ROOT / k) for k in ['tools/nu8_acceptance_campaign.py',
                    'tools/nu8_header_provider.py', 'tools/nu8_acceptance_projection.py',
                    'lean/lakefile.toml', 'lean/Tests/NU8AcceptanceControls.lean',
                    'lean/Zcash/Runtime/NU8Acceptance.lean', 'lean/Zcash/Runtime/NU8AcceptanceProbe.lean']},
                'controls': {k: plan(root, steps) for k, steps in workers.items()}}
    (directory / 'identity.json').write_bytes(wire(identity))
    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = [pool.submit(execute, root, blocks, paths, key, steps) for key, steps in workers.items()]
        for future in futures:
            future.result()
    inventory = {p.name: digest(p) for p in directory.iterdir()}
    (directory / 'files.json').write_bytes(wire(inventory))
    verify(root)


def operation_check(name, a, original, session, generation, success):
    raw = bytes.fromhex(original['sourceHex'])
    fingerprint = sha256(raw).hexdigest()
    header = sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()
    require(a['generation'] == generation and a['parent'] == raw[4:36][::-1].hex(), name + ' ownership')
    if 'equihash' in a:
        require(a['equihash'] == {'request': {'job': generation, 'n': 200, 'k': 9, 'raw': raw[:1487].hex()},
                                   'valid': True}, name + ' header exchange')
    if 'scope' in a:
        require(a['scope'] == {'block': header, 'fingerprint': fingerprint, 'generation': generation,
                               'session': session}, name + ' input scope')
    if not success:
        require('charges' not in a, name + ' published charges on failure')
        return
    require(a['status'] == 'ok' and 'equihash' in a and 'scope' in a, name + ' missing stage')
    require(a['revision'] == 'a2273ec795575a5d2e509fedec37b771c610b598', name + ' revision')
    require(a['history']['leaves'] == a['height'] - 599 and a['history']['branch'] == projection.BRANCH,
            name + ' epoch reset')
    for pool in ('sapling', 'action'):
        require(a[pool] and all(x['replies'] and x['request']['job'] == a['treeJob'] and
                                x['request']['rawSha256'] == fingerprint for x in a[pool]), name + ' ' + pool)
    rows = a['resolution']['rows']
    versions = {A: [6], ALT: [6], B: [6, 7, 5, 7], C: [7, 7], D: [6, 5], FUNDED: [7]}
    require([int(r['version']) for r in rows] == versions[name], name + ' complete formats')
    require([int(r['ordinal']) for r in rows] == list(range(len(rows))), name + ' ordinals')
    require([(r['transaction'], r['input']) for r in a['old']] == ([(2, 0)] if name == B else []), name + ' old')
    require([(r['occurrence'], r['index'], r['outcome']) for r in a['transparent']['legacy']] ==
            ([(1, 0, 'ok'), (3, 0, 'ok')] if name == B else []), name + ' legacy')
    pq = a['transparent']['pq']
    require([(r['dynamic'], r['sigops'], r['outcome']) for r in pq] == ([(1, 1, 'ok')] if name == C else []),
            name + ' PQ input')
    cost = int(name == C)
    require(a['charges'] == {'total': cost, 'pq': cost, 'p2sh': 0, 'dynamic': cost, 'covered': cost * 7858},
            name + ' PQ charge')
    if name == B:
        require(rows[2]['spent'][0]['creator'] == '1' and rows[2]['spent'][0]['hash'] == rows[1]['txid'],
                'same-block V7→V5')
        require([(r['fee'], r['voluntary']) for r in rows] == [('0', '0'), ('7', '0'), ('4', '0'), ('11', '3')],
                'fee and removal')
    if name == C:
        require(rows[1]['spent'][0]['kind'] == 'pq' and (rows[1]['fee'], rows[1]['voluntary']) == ('13', '2'),
                'subsequent PQ spend')
    require(len(a['recovery']) == cost, name + ' recovery')
    if cost:
        result = a['recovery'][0]['response']
        require(result['ok'] and [(x['outputIndex'], x['value']) for x in result['recoveredOutputs']] ==
                [(0, 5), (1, 0)] and len(result['ironwoodRecovery']) == 2, 'recover both actions')
    action = ['aggregateProof', 'actionSignature', 'actionSignature', 'binding']
    sapling = ['spendProof', 'spendSignature', 'outputProof', 'outputProof', 'binding']
    roles = {B: [action], C: [action], D: [sapling, action]}.get(name, [])
    require(len(a['shielded']) == len(roles), name + ' shielded jobs')
    messages = set()
    for job, expected in zip(a['shielded'], roles):
        calls = job['response']['calls']
        require([c['role'] for c in calls] == expected and all(c['accepted'] for c in calls),
                name + ' proof and signature inventory')
        messages.update(c['args']['message'] for c in calls if 'message' in c['args'])
    require(len(messages) == (1 if name == D else 3 if roles else 0), name + ' site messages')
    require((a['deferred'], a['fdldf']) == ((12500002, 8333334) if name == FUNDED else (0, 0)), name + ' locks')


def expected_files(workers):
    names = {'identity.json'}
    for key, steps in workers.items():
        names.update([key + '.json', key + '.stderr'])
        for step in steps:
            names.update([step.name + '.json', step.name + '.request.json'])
    return names


def verify(root):
    blocks = inputs(root)
    folder = root / 'Campaign'
    workers = sessions()
    inventory = json.loads((folder / 'files.json').read_bytes())
    names = expected_files(workers)
    require(set(inventory) == names and {p.name for p in folder.iterdir()} == names | {'files.json'}, 'case omission')
    for path in names:
        require(inventory[path] == digest(folder / path), 'altered observation ' + path)
    def read(key):
        return json.loads((folder / (key + '.json')).read_bytes())
    identity = read('identity')
    require(identity['controls'] == {k: plan(root, s) for k, s in workers.items()}, 'control generation inventory')
    require(set(identity['programs']) == set(COMPONENTS) and len(identity['revision']) == 40, 'runner inventory')
    require(identity['lockSha'] == digest(ROOT / 'crates/bonsai-native/Cargo.lock'), 'Bonsai lock')
    require(set(identity['source']) == {'tools/nu8_acceptance_campaign.py', 'tools/nu8_header_provider.py',
            'tools/nu8_acceptance_projection.py', 'lean/lakefile.toml', 'lean/Tests/NU8AcceptanceControls.lean',
            'lean/Zcash/Runtime/NU8Acceptance.lean', 'lean/Zcash/Runtime/NU8AcceptanceProbe.lean'}, 'source inventory')
    for path, value in identity['source'].items():
        require(digest(ROOT / path) == value, 'wrong reviewed source ' + path)
    known, sessions_seen, jobs = {}, set(), 0
    for key, steps in workers.items():
        prev = read(key)
        session = prev['session']
        basis = 'supplied-funded' if key == 'funded-h599' else 'historical'
        require(session not in sessions_seen and prev['basis'] == basis and prev['status'] == 'initialized' and
                prev['generation'] == 0 and not prev['issued'] and prev['height'] == 599 and not prev['attempts'] and
                prev['phase'] == 'historical', key + ' genesis replay')
        sessions_seen.add(session)
        projection.check_initial(root, prev['observed'])
        origin = 'funded-h599' if basis == 'supplied-funded' else 'h599'
        require(prev['observed'] == known.setdefault(origin, prev['observed']), key + ' cold predecessor')
        chain, handles = [origin], []
        for step in steps:
            name = step.name
            require((folder / (name + '.request.json')).read_bytes() == wire(step.request(blocks, prev)),
                    name + ' exact command')
            now = read(name)
            require((now['status'], now['reason'], now['session'], now['basis']) ==
                    (step.status, step.reason, session, basis), name + ' outcome')
            g = prev['generation']
            require(now['generation'] == g + step.issued(), name + ' lifecycle')
            attempted = step.blocks if step.op in ('switch', 'resume') and step.status != 'stale' else ()
            if step.fault == 'retired':
                attempted = step.blocks
            require(len(now['attempts']) == len(attempted), name + ' attempts')
            progress = len(attempted) if step.status == 'ok' else max(0, len(attempted) - 1)
            require(now['progress'] == progress, name + ' progress')
            for i, block in enumerate(attempted):
                a = now['attempts'][i]
                operation_check(block, a, blocks[block], session, g + i, i < progress)
                if i >= progress:
                    require((a['status'], a['reason']) == (step.status, step.reason), name + ' failure stage')
                if step.fault in ('root', 'reset', 'late'):
                    require(a['history']['leaves'] == a['height'] - 599 and a['action'] and a['sapling'], name + ' late')
                jobs += 1
            if step.op == 'prepare':
                require(now['announced'] == {'job': g, 'n': 200, 'k': 9,
                        'raw': blocks[step.blocks[0]]['sourceHex'][:2974]}, name + ' exact pending header')
            else:
                require(now['announced'] is None, name + ' unissued job')
            if step.status == 'ok' and step.op != 'prepare':
                chain = chain[:len(chain) - step.detach] + list(step.blocks)
                handles = list(reversed(range(g, g + progress))) + handles[step.detach:]
            else:
                require(now['observed'] == prev['observed'], name + ' partial publication')
            require(now['issued'] == handles and now['height'] == 598 + len(chain) and
                    now['phase'] == ('historical' if len(chain) == 1 else 'modern'), name + ' retained path')
            target = chain[-1]
            if target not in known:
                require(step.blocks == (target,), name + ' missing single-step reference')
                projection.controls(root, known[chain[-2]], now['observed'], target)
                known[target] = now['observed']
            require(now['observed'] == known[target], name + ' replay state')
            prev = now
    def txids(name):
        return [r['txid'] for r in read(name)['attempts'][0]['resolution']['rows']]
    require(txids(B) == txids('h601-bad-legacy-auth') and blocks[B] != blocks['h601-bad-legacy-auth'],
            'same TxID original-data change')
    require(known[ALT] != known[A] and known[FUNDED]['fdldf'] == 8333334, 'competing and funded branches')
    # Mutate the semantic inventory *after* verifying file hashes. These are
    # challenges to this reader, not claims about cryptographic failures.
    for omission in ('pq-charge', 'recovery-row', 'shielded-signature', 'old-site', 'tree-job'):
        case = B if omission == 'old-site' else C
        altered = read(case)
        a = altered['attempts'][0]
        if omission == 'pq-charge':
            a['charges'].update(pq=0, dynamic=0, total=0)
        elif omission == 'recovery-row':
            a['recovery'][0]['response']['recoveredOutputs'].pop()
        elif omission == 'shielded-signature':
            a['shielded'][0]['response']['calls'].pop()
        elif omission == 'old-site':
            a['old'].clear()
        else:
            a['action'][0]['request']['job'] += 1
        try:
            operation_check(case, a, blocks[case], altered['session'], a['generation'], True)
        except ValueError:
            continue
        raise AssertionError('surviving inventory omission: ' + omission)
    print(json.dumps({'qualified': 'recorded-observations', 'cases': sum(map(len, workers.values())),
                      'attempts': jobs, 'boots': len(workers), 'projections': sorted(known),
                      'source': identity['revision'], 'native_reexecuted_by_verifier': False}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest='operation', required=True)
    launch = cmd.add_parser('run')
    for p in [launch, cmd.add_parser('verify')]:
        p.add_argument('--evidence', type=Path, required=True)
    for key in COMPONENTS:
        launch.add_argument('--' + key, type=Path, required=True)
    launch.add_argument('--revision', required=True)
    options = parser.parse_args()
    root = options.evidence.resolve(strict=True)
    if options.operation == 'run':
        run(root, {k: getattr(options, k).resolve(strict=True) for k in COMPONENTS}, options.revision)
    else:
        verify(root)


if __name__ == '__main__':
    main()
