#!/usr/bin/env python3
"""Run the configured NU8 worker, or reconsume its original JSONL observations.

Only `run` starts executables. `verify` cannot attach a new executable identity
or upgrade the native-meaning, supplied-parent or modern comparison boundary.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import platform
import subprocess
from bonsai_session import Session
from nu8_reports import PROTOCOL, captured, check_acceptance_outcome, identical, iter_wire, logical_file

import nu8_acceptance_identity as qualification
import nu8_acceptance_projection as projection
import nu8_acceptance_reader as reader
import nu8_acceptance_reader_controls as challenges
import nu8_acceptance_trees as runtime
from nu8_acceptance_stages import (A, B, C, D, ALT, FUNDED, SPENDS, L0, L1, L2, L3, X, Y,
                                   FALSE, INVALID_EQ, RECOVERY, VERSIONS, operation_check)
import nu8_acceptance_negatives as adjacent
import nu8_header_provider as headers
import nu8_funded_prefix_verify as funded_prefix

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'Prefix-complete/'
PINS = {
    'LivePrefix/report.json': '5b9c891ee11016b4272e64b9903c0c4eb2acfe31897b512f27d0baab81c11cef',
    'LivePrefix/reprocessed.json': 'b23238176656fc246ef816104b2684971e253f7f82ac85596f9caf6626e16df5',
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
    'fixtures/nu8-acceptance/live-suffix.json': 'a87134c6dfc4bbf54df8488e7536c9882534f9519d5c50fcc187cb0bcb75b2f7',
    'fixtures/nu8-acceptance/alt-spends.json': 'd678efc2b122f6d6f996ce7d41811c925840a83085eab46a2e624e00004a73d8',
    'fixtures/nu8-acceptance/negatives.json': 'f8a418fb88f7b71355b1852a778614ac21b7416160a325be64d098ddceedf770',
    'fixtures/nu8-acceptance/configured-regtest-nu8-history.json': 'f141fbf0cd34475fb7a7a960f18d3964a564ea55f36f885d06a8d8f800e93bc7',
    'fixtures/nu8-acceptance/suffix.json': '425f88d53b1a1d3a6603080d79aee11191fc5204d989b8bad5dd5913d5f43536',
    'fixtures/nu8-acceptance/suffix-spends.json': '877185576d5818bacda8da83c1e0e3e369a5a492c2c0caf64d80337b39e8a55f',
    'decisions/modern-conformance.json': '43811e7e1f1f7e15e06109b7dae1daf7ae3f24e5ee573a75b26ef5c8873310c7',
    'profiles/configured-regtest-nu7.json': 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e',
    'fixtures/nu8-economics/configured-regtest-nu8-funded.json': 'e2f9817806dd36f96be3f99a92aa5f1f93095b1febe6c8124a92af78d3453421',
}
COMPONENTS = ('worker', 'controls', 'sha', 'blake', 'native', 'pq', 'shielded')
FIXTURES = ROOT / 'fixtures/nu8-acceptance'
ADDITIONAL = {'h600-over-target': 'proof of work', 'h600-stale-time': 'header context',
              'h600-premature-reset': 'commitments', 'h600-invalid-equihash': 'equihash',
              'live-h601-wrong-claim': 'legacyClaim', RECOVERY: 'invalid-note',
              **{name: 'shielded authorization' for name in FALSE}}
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


def primary_inputs(root):
    for folder, pins in [(root, PINS), (ROOT, SOURCES)]:
        for name, value in pins.items():
            require(digest(folder / name) == value, 'pinned input: ' + name)
    return expired_inputs(root)


def expired_inputs(root):
    """Common original blocks; callers must first verify their own pin sets."""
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


def inputs(root):
    blocks = primary_inputs(root)
    funded_prefix.check_saved(root, projection.LIVE_PROFILE)
    alt = json.loads((FIXTURES / 'alt-spends.json').read_bytes())
    logical = json.loads((FIXTURES / 'live-suffix.json').read_bytes())
    negative = json.loads((FIXTURES / 'negatives.json').read_bytes())
    for key, pin in logical['prefix'].items():
        require(digest(root / 'LivePrefix' / key) == pin, 'funded historical input: ' + key)
    require(set(logical['prefix']) == {'initialize.jsonl', 'advance.jsonl', 'h599.json'}, 'prefix inventory')
    require(logical['profile'] == digest(projection.LIVE_PROFILE) and
            logical['ironwood'] == digest(root / 'ShieldedFixtures/live-h602-ironwood.json') and
            logical['v6Receipts'] == digest(root / 'LiveFixtures/V6/receipts.json'), 'funded witness identity')
    for pool in ('sapling', 'orchard'):
        name = f'h603-v7-{pool}.json'
        require(digest(root / 'ShieldedFixtures' / name) == alt['externalEvidence'][name]['sha256'], name)
    for family in (alt['cases'], logical['cases'], negative):
        for name, row in family.items():
            raw = (root / 'MixedFixtures' / (name + '.raw')).read_bytes()
            require(name not in blocks and row['sha256'] == sha256(raw).hexdigest() and
                    adjacent.fingerprint(raw[:1487]) == row['headerHash'], name + ' original')
            if 'rawHex' in row:
                require(row['rawHex'] == raw.hex(), name + ' frozen transaction')
            validity = headers.verify(raw[:1487], 200, 9)
            require(validity == row.get('equihash', True) == (name not in INVALID_EQ), name + ' Equihash prerequisite')
            blocks[name] = {'sourceHex': raw.hex(), 'receivedAt': row['receivedAt']}
    for name, candidate, remine in adjacent.variants(root):
        raw = bytes.fromhex(blocks[name]['sourceHex'])
        require((raw[:108], raw[1487:]) == (candidate[:108], candidate[1487:]) if remine else raw == candidate,
                name + ' intended mutation')
        passes = int(negative[name]['headerHash'], 16) <= adjacent.decode(int.from_bytes(raw[104:108], 'little'))
        require(passes == negative[name]['meetsTarget'], name + ' target metadata')
        if name != 'h600-stale-time':
            require(passes == (name != 'h600-over-target'), name + ' intended target')
    require(set(blocks) == set(VERSIONS) | set(REJECT) | set(ADDITIONAL), 'missing original family')
    return blocks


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
    controls = [Step('challenge-' + k, (k,)) for k in (A, B)]
    controls.extend([Step('challenge-' + C, (C,), fault='consumers'),
                     Step('challenge-dispatch', ('h603-bad-old-binding',), status='rejected',
                          reason='shielded authorization', fault='dispatch')])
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
    real.extend([Step(SPENDS, (SPENDS,), 1), Step('undo-alt-spends', (), 1),
                 Step('reapply-alt-spends', (SPENDS,)), Step('restore-old-spends', (D,), 1)])
    for name in ('h603-bad-old-binding', 'h603-bad-sapling', 'h603-bad-orchard'):
        owner = D if name == 'h603-bad-old-binding' else SPENDS
        cold.extend([Step(name, (name,), status='rejected', reason=ADDITIONAL[name]),
                     Step('healthy-' + name, (owner,)), Step('detach-' + name, (), 1)])
    cold.extend([Step('cold-alt-spends', (SPENDS,)), Step('cold-rollback', (), 4)])
    for name in ('h600-premature-reset', 'h600-stale-time', 'h600-over-target', 'h600-invalid-equihash'):
        cold.extend([Step(name, (name,), status='rejected', reason=ADDITIONAL[name]),
                     Step('healthy-' + name, (A,)), Step('detach-' + name, (), 1)])
    def refuse(name):
        return Step(name, (name,), status='rejected', reason=ADDITIONAL[name])
    live = [Step(L0, (L0,)), refuse('live-h601-wrong-claim'), Step(L1, (L1,)),
            refuse('live-h602-bad-binding'), Step('live-retry-h602', (L2,)), Step('live-detach-h602', (), 1),
            refuse(RECOVERY), Step(L2, (L2,)), Step(L3, (L3,)), Step('live-detach', (), 3),
            Step('live-reapply', (L1, L2, L3)), Step('live-rollback', (), 4), Step(X, (X,)), Step(Y, (Y,)),
            Step('live-restore', (L0, L1, L2, L3), 2)]
    live_cold = [Step('live-cold-' + k, ('live-' + k,)) for k in (A, B, C, D)]
    live_cold.extend([Step('live-cold-competitor', (X, Y), 4), Step('live-cold-primary', (L0, L1, L2, L3), 2)])
    return {'h599': real, 'cold-h599': cold, 'challenge-h599': controls, 'funded-h599': funded,
            'live-h599': live, 'live-cold-h599': live_cold}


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


def reply_capture(name):
    return name + '.replies.jsonl'


def execute(root, blocks, paths, name, steps):
    directory = root / 'Campaign'
    cmd = [paths['worker']]
    controls = plan(root, steps)
    if controls:
        basis = 'supplied-funded' if name == 'funded-h599' else 'historical'
        cmd = [paths['controls'], basis, controls]
    profile = projection.LIVE_PROFILE if name.startswith('live-') else ROOT / 'profiles/configured-regtest-nu7.json'
    prefix = root / projection.prefix(name)
    if not name.startswith('live-'):
        cmd.append('--legacy-h600')
    cmd += [profile, prefix / 'initialize.jsonl', prefix / 'advance.jsonl',
            paths['sha'], paths['blake'], paths['native'], paths['pq'],
            digest(paths['pq']), digest(ROOT / 'crates/bonsai-native/Cargo.lock'), paths['shielded']]
    with Session(cmd, cwd=ROOT, stdout_path=directory / reply_capture(name),
                 stderr_path=directory / (name + '.stderr')) as child:
        def capture(key):
            with (directory / (key + '.json')).open('xb') as output:
                child.copy_logical(output)
        previous = child.receive()
        check_acceptance_outcome(child.outcome, None)
        capture(name)
        for step in steps:
            with (directory / (step.name + '.request.json')).open('xb') as sent:
                previous = child.exchange_json(step.request(blocks, previous), capture=sent, bind_acceptance=True)
            capture(step.name)
            require((previous['status'], previous['reason']) == (step.status, step.reason),
                    f"{step.name}: {previous['status']}/{previous['reason']}")
        child.finish()


def run(root, paths, revision):
    manifest = root / 'Proofs/Qualification.json'
    qualification.seal_before(ROOT, root, paths, revision, manifest)
    blocks = inputs(root)
    directory = root / 'Campaign'
    directory.mkdir()
    workers = sessions()
    def describe(path):
        return {'bytes': path.stat().st_size, 'sha256': digest(path), 'file': subprocess.check_output(
            ['file', '-b', path], text=True).strip(), 'name': path.name}
    identity = {'basis': 'historical: override before genesis; funded: supplied only; live: funded from genesis',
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
    qualification.seal_after(manifest, ROOT, root, paths)
    runtime.collect(root, paths['native'])
    verify(root)


def expected_files(workers, *, legacy_reports=False):
    names = {'identity.json'}
    for key, steps in workers.items():
        names.update([key + '.json', key + '.stderr'])
        if not legacy_reports:
            names.add(reply_capture(key))
        for step in steps:
            names.update([step.name + '.json', step.name + '.request.json'])
    return names


def verify(root, *, legacy_reports=False):
    blocks = inputs(root)
    folder = root / 'Campaign'
    workers = sessions()
    inventory = json.loads((folder / 'files.json').read_bytes())
    names = expected_files(workers, legacy_reports=legacy_reports)
    require(set(inventory) == names and {p.name for p in folder.iterdir()} == names | {'files.json'}, 'case omission')
    export = ROOT.parent / 'manifest.json'
    if export.is_file() and root == ROOT.parent / 'evidence':
        archive = json.loads(export.read_bytes())
        producer, consumer = reader.verify(ROOT, root, archive['source_revision'], archive['excluded'])
    else:
        producer, consumer = reader.verify(ROOT, root)
    transcript = runtime.transcript(root)
    for path in names:
        require(inventory[path] == digest(folder / path), 'altered observation ' + path)
    def read(key):
        return logical_file(folder / (key + '.json'))
    identity = read('identity')
    require(identity['controls'] == {k: plan(root, s) for k, s in workers.items()}, 'control generation inventory')
    require(set(identity['programs']) == set(COMPONENTS) and len(identity['revision']) == 40, 'runner inventory')
    require(identity['lockSha'] == digest(ROOT / 'crates/bonsai-native/Cargo.lock'), 'Bonsai lock')
    require(set(identity['source']) == {'tools/nu8_acceptance_campaign.py', 'tools/nu8_header_provider.py',
            'tools/nu8_acceptance_projection.py', 'lean/lakefile.toml', 'lean/Tests/NU8AcceptanceControls.lean',
            'lean/Zcash/Runtime/NU8Acceptance.lean', 'lean/Zcash/Runtime/NU8AcceptanceProbe.lean'}, 'source inventory')
    for path, value in identity['source'].items():
        require(digest(producer / path) == value, 'wrong reviewed source ' + path)
    known, jobs, rounds = verify_sessions(root, blocks, workers, read, transcript, legacy_reports=legacy_reports)
    verify_live(root, blocks, read, known, transcript, workers, jobs, rounds, identity, consumer,
                legacy_reports=legacy_reports)


@contextmanager
def recorded_reports(folder, session, read, *, legacy_reports=False):
    """Offer exactly the reports in one capture, tied to the saved logical files."""
    path = folder / reply_capture(session)
    if legacy_reports:
        require(not path.exists(), session + ' legacy mode cannot discard framed evidence')
        yield lambda key, request: read(key)
        return
    with path.open('rb') as physical:
        reports = captured(physical, allow_legacy=False)

        def take(key, request):
            report = next(reports, None)
            require(report is not None, key + ' missing completed framed report')
            check_acceptance_outcome(report.outcome, request)
            require(report.copy_logical() == digest(folder / (key + '.json')), key + ' framed/logical report mismatch')
            return report.body

        yield take
        require(next(reports, None) is None, session + ' surplus framed report')


def verify_sessions(root, blocks, workers, read, transcript, *, legacy_reports=False):
    """Check all attempted jobs, including private branches that never publish."""
    folder = root / 'Campaign'
    known, sessions_seen, jobs, rounds = {}, set(), 0, 0
    for key, steps in workers.items():
        with recorded_reports(folder, key, read, legacy_reports=legacy_reports) as take:
            prev = take(key, None)
            session = prev['session']
            basis = ('supplied-funded' if key == 'funded-h599' else
                     'funded-history' if key.startswith('live-') else 'historical')
            require(session not in sessions_seen and prev['basis'] == basis and prev['status'] == 'initialized' and
                    prev['generation'] == 0 and not prev['issued'] and prev['height'] == 599 and not prev['attempts'] and
                    prev['phase'] == 'historical', key + ' genesis replay')
            sessions_seen.add(session)
            origin = {'supplied-funded': 'funded-h599', 'funded-history': 'live-h599', 'historical': 'h599'}[basis]
            projection.check_initial(root, prev['observed'], origin)
            profile = prev['observed']['historical']['profile']['profileSha256']
            require(identical(prev['observed'], known.setdefault(origin, prev['observed'])), key + ' cold predecessor')
            chain, handles, tree_job = [origin], [], 0
            for step in steps:
                name = step.name
                request = step.request(blocks, prev)
                with (folder / (name + '.request.json')).open('rb') as sent:
                    require(all(sent.read(len(piece)) == piece for piece in iter_wire(request))
                            and not sent.read(1), name + ' exact command')
                now = take(name, request)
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
                for i, (block, a) in enumerate(zip(attempted, now['attempts'], strict=True)):
                    # Both tree providers allocate once per attempted block, even on early rejection.
                    # Generation also advances on detach; it is not the tree job number.
                    tree_job += 1
                    require(a['treeJob'] == tree_job, name + ' tree job allocation')
                    prior = attempted[i - 1] if i else chain[-1 - step.detach]
                    operation_check(block, a, blocks[block], session, g + i, i < progress,
                                    root=root, profile=profile, fault=step.fault if i == len(attempted) - 1 else '',
                                    parent=known[prior], transcript=transcript)
                    rounds += len(a['sapling']) + len(a['action'])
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
                    require(identical(now['observed'], prev['observed']), name + ' partial publication')
                require(now['issued'] == handles and now['height'] == 598 + len(chain) and
                        now['phase'] == ('historical' if len(chain) == 1 else 'modern'), name + ' retained path')
                target = chain[-1]
                if target not in known:
                    require(step.blocks == (target,), name + ' missing single-step reference')
                    projection.controls(root, known[chain[-2]], now['observed'], target)
                    known[target] = now['observed']
                require(identical(now['observed'], known[target]), name + ' replay state')
                prev = now
    return known, jobs, rounds


def verify_live(root, blocks, read, known, transcript, workers, jobs, rounds, identity, consumer, *, legacy_reports):
    def txids(name):
        return [r['txid'] for r in read(name)['attempts'][0]['resolution']['rows']]
    require(txids(B) == txids('h601-bad-legacy-auth') and blocks[B] != blocks['h601-bad-legacy-auth'],
            'same TxID original-data change')
    require(not identical(known[ALT], known[A]) and known[FUNDED]['fdldf'] == 8333334, 'competing and funded branches')
    require(set(known) == set(VERSIONS) | {'h599', 'live-h599', 'funded-h599'}, 'required positive omissions')
    require([known[k]['historical']['nsmRaw'] for k in ('live-h599', L0, L1, L2, L3, X, Y)] ==
            [23670, 23651, 23636, 23626, 23607, 23655, 23636], 'funded reserve recurrence')
    for tip in (L0, L1, L2, L3, X, Y):
        h = len(projection.lineage(tip))
        require(known[tip]['fdldf'] == h * 8333334 and
                known[tip]['historical']['snapshot'][0]['state']['deferredValueBalance'] == 8400000222 + h * 12500002,
                'funded branch-local money ' + tip)
    for negative, positive in [('h603-bad-old-binding', D), ('h603-bad-orchard', SPENDS),
                               ('h603-bad-sapling', SPENDS), ('live-h602-bad-binding', L2)]:
        require(txids(negative) == txids(positive) and blocks[negative] != blocks[positive],
                negative + ' changed original authorization')
    # Mutate the semantic inventory *after* verifying file hashes. These are
    # challenges to this reader, not claims about cryptographic failures.
    for omission in ('pq-charge', 'recovery-row', 'shielded-signature', 'old-site', 'tree-job'):
        case = B if omission == 'old-site' else C
        altered = read(case)
        path, change = {
            'pq-charge': (('charges',), lambda charges: dict(charges, pq=0, dynamic=0, total=0)),
            'recovery-row': (('recovery', 0, 'response', 'recoveredOutputs', -1), projection.MISSING),
            'shielded-signature': (('shielded', 0, 'response', 'calls', -1), projection.MISSING),
            'old-site': (('old',), []),
            'tree-job': (('action', 0, 'request', 'job'), lambda job: job + 1),
        }[omission]
        a = projection._patch(altered['attempts'][0], path, change)
        try:
            operation_check(case, a, blocks[case], altered['session'], a['generation'], True,
                            root=root, profile=known[case]['historical']['profile']['profileSha256'])
        except ValueError:
            continue
        raise AssertionError('surviving inventory omission: ' + omission)
    negative_controls(root, blocks, read)
    rejected = challenges.controls(root, blocks, read, known, transcript)
    print(json.dumps({'qualified': 'recorded-observations', 'cases': sum(map(len, workers.values())),
                      'report_transport': 'legacy-logical-unframed' if legacy_reports else PROTOCOL,
                      'attempts': jobs, 'boots': len(workers), 'projections': sorted(known),
                      'tree_rounds': rounds, 'primitive_inputs': len(transcript),
                      'reader_controls': rejected, 'producer': identity['revision'], 'consumer': consumer,
                      'native_reexecuted_by_verifier': False}, sort_keys=True))


def negative_controls(root, blocks, read):
    # Reconsume the same outcome/reason with a selectively damaged trace. The
    # file hash was already checked; these must fail at the semantic join.
    old = 'h601-bad-legacy-auth'
    drop = projection.MISSING
    for label, record, name, fault, path, change in (
            ('missing prerequisite', old, old, '', ('equihash',), drop),
            ('earlier failure', old, old, '', ('stages', -1), drop),
            ('foreign source', 'h602-reused-input', 'h602-reused-input', '', ('earlySource',), '00' * 32),
            ('missing native verdict', 'h603-bad-orchard', 'h603-bad-orchard', '',
             ('shielded', 1, 'response', 'calls', 1), drop),
            ('substituted operation', 'h603-bad-sapling', 'h603-bad-sapling', '',
             ('shielded', 0, 'response', 'calls', 1, 'index'), 1),
            ('wrong control', 'damage-messages', C, 'messages', ('stages', 3), 'injected:old'),
            ('early provider', 'damage-reset', C, 'reset', ('action',), []),
            ('short recovery', 'damage-summary', C, 'summary',
             ('recovery', 0, 'response', 'ironwoodRecovery', 0, 'calls', -1), drop),
            ('foreign generation', 'retired', C, 'retired', ('stages', 3), 'retired:0'),
            ('truncated installation', 'damage-root', C, 'root', ('sapling', -1), drop),
            ('wrong native false', RECOVERY, RECOVERY, '', ('recovery', 0, 'response', 'actionIndex'), 1),
            ('unreached Equihash', 'h600-invalid-equihash', 'h600-invalid-equihash', '', ('equihash',), drop)):
        data = read(record)
        a = projection._patch(data['attempts'][0], path, change)
        try:
            operation_check(name, a, blocks[name], data['session'], a['generation'], False, root=root,
                            profile=data['observed']['historical']['profile']['profileSha256'], fault=fault)
        except ValueError:
            continue
        raise AssertionError('surviving negative trace change: ' + label)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmd = parser.add_subparsers(dest='operation', required=True)
    launch = cmd.add_parser('run')
    reconsume = cmd.add_parser('verify')
    reconsume.add_argument('--legacy-reports', action='store_true', help='verify an older logical-only campaign')
    for p in (launch, reconsume):
        p.add_argument('--evidence', type=Path, required=True)
    for key in COMPONENTS:
        launch.add_argument('--' + key, type=Path, required=True)
    launch.add_argument('--revision', required=True)
    options = parser.parse_args()
    root = options.evidence.resolve(strict=True)
    if options.operation == 'run':
        run(root, {k: getattr(options, k).resolve(strict=True) for k in COMPONENTS}, options.revision)
    else:
        verify(root, legacy_reports=options.legacy_reports)


if __name__ == '__main__':
    main()
