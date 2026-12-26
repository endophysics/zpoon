"""Bind controlled SDK note hints to the genuine configured NU6.3 corpus.

This qualification reads private fixture openers only inside the native example.
Its output is not an ordinary validator fact or evidence of proof extraction.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import file_digest
import json
from pathlib import Path
import shlex
import subprocess
import sys
import tomllib

from utxo_provenance_reference import read_original
import zip229_reference as v6
import zip244_reference as v5

ROOT = Path(__file__).resolve().parents[1]
LAST = 428
POOLS = ('orchard', 'ironwood')
ROLE = 'controlled-fixture-prover-hints-not-consensus-facts'
CRATE = Path('crates/offline-native')


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def identity(path):
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size, 'sha256': file_digest(stream, 'sha256').hexdigest()}


def records(path):
    with path.open('rb') as stream:
        return [json.loads(line) for line in stream]


def put(path, data):
    path.write_text(json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n')


def capture(directory, label, command):
    argv = [str(arg) for arg in command]
    (directory / (label + '.command')).write_text(f'cd {shlex.quote(str(ROOT))}\n{shlex.join(argv)}\n')
    stdout = directory / (label + '.stdout')
    with stdout.open('wb') as out, (directory / (label + '.stderr')).open('wb') as err:
        subprocess.run(argv, cwd=ROOT, stdout=out, stderr=err, check=True)
    return stdout


@dataclass(frozen=True)
class Component:
    actions: tuple
    flags: int
    anchor: bytes
    balance: int
    proof_length: int

    @property
    def projection(self):
        return {'anchor': self.anchor[::-1].hex(), 'valueBalance': self.balance,
                'enableSpends': bool(self.flags & 1), 'enableOutputs': bool(self.flags & 2),
                'enableCrossAddress': bool(self.flags & 4), 'proofLength': self.proof_length,
                'actions': [{'commitment': a.cmx[::-1].hex(), 'nullifier': a.nullifier[::-1].hex()}
                            for a in self.actions]}


def wire_components(raw, body):
    for t in body.transactions:
        bundles = {}
        if t.version == 5:
            tx = v5.parse(raw, *t.interval)
            if tx.orchard_actions:
                bundles['orchard'] = Component(tx.orchard_actions, tx.orchard_flags[0], tx.orchard_anchor,
                                                int.from_bytes(tx.orchard_value_balance, 'little', signed=True),
                                                len(tx.orchard_proof))
        elif t.version == 6:
            tx = v6.parse(raw, *t.interval)
            for pool in POOLS:
                component = getattr(tx, pool)
                if component.actions:
                    bundles[pool] = Component(component.actions, component.flags[0], component.anchor,
                                               int.from_bytes(component.value_balance, 'little', signed=True),
                                               len(component.proof))
        yield t.txid, bundles


def read_corpus(corpus):
    manifest_path = corpus / 'corpus-manifest.json'
    manifest = json.loads(manifest_path.read_bytes())
    require(manifest['profileId'] == 'configured-regtest-nu63', 'wrong retained profile')
    require(identity(corpus / 'profile.json')['sha256'] == manifest['profileSha256'], 'profile identity differs')
    full_index = corpus / 'corpus-prefix.index.jsonl'
    require(identity(full_index)['sha256'] == manifest['indexSha256'], 'source index identity differs')
    index = records(corpus / 'prefix.index.jsonl')
    require(index == records(full_index)[:LAST + 1] and [r['height'] for r in index] == list(range(LAST + 1)),
            'retained block inventory or source index differs')

    snapshots = records(corpus / 'reference.jsonl')
    by_height = {r['height']: r for r in snapshots}
    require(len(by_height) == len(snapshots) and set(by_height) <= set(range(LAST + 1)), 'snapshot inventory differs')
    blocks = []
    events = {p: {} for p in POOLS}
    counts = {p: [] for p in POOLS}
    retained_roots = {p: {} for p in POOLS}
    for height, entry in enumerate(index):
        expected = f'blocks/{height:010}.raw'
        require(entry['path'] == expected, 'retained original path differs')
        raw_path = corpus / expected
        raw = raw_path.read_bytes()
        body = read_original(raw)
        require(body.raw_sha256 == entry['rawSha256'] and body.block_hash == entry['blockHash']
                and (height == 0 or body.parent_hash == blocks[-1]['blockHash']),
                f'H{height}: original and retained source identities differ')
        blocks.append(dict(entry, bytes=len(raw)))
        for tx, (_, bundles) in enumerate(wire_components(raw, body)):
            for pool, bundle in bundles.items():
                stream = events[pool]
                for action, wire in enumerate(bundle.actions):
                    stream[height, tx, action] = len(stream), bundle, wire
        for pool in POOLS:
            counts[pool].append(len(events[pool]))
        if height in by_height:
            snapshot = by_height[height]
            state = snapshot['state']
            require(body.block_hash == state['tip'] and snapshot['comparisonOutcome'] == 'identical'
                    and state['profileSha256'] == manifest['profileSha256'],
                    f'H{height}: retained snapshot identity differs')
            for pool in POOLS:
                root = state.get(pool + 'Root')
                require(state.get(pool + 'LeafCount', 0) == counts[pool][-1],
                        f'H{height}: {pool} snapshot count disagrees with raw actions')
                if root is not None:
                    retained_roots[pool][height] = bytes.fromhex(root)[::-1].hex()
    return blocks, events, counts, retained_roots


def check_cuts(cuts, counts, retained_roots):
    roots = {}
    for pool in POOLS:
        heights = [h for h, n in enumerate(counts[pool]) if h == 0 or n != counts[pool][h - 1]]
        require([(h, n) for h, n, _ in cuts[pool]] == [(h, counts[pool][h]) for h in heights],
                'native tree cut inventory disagrees with original wire positions')
        changes = {h: root for h, _, root in cuts[pool]}
        root = changes[0]
        roots[pool] = []
        for h, n in enumerate(counts[pool]):
            root = changes.get(h, root)
            if h in retained_roots[pool]:
                require(root == retained_roots[pool][h], f'H{h}: {pool} native root disagrees with retained snapshot')
            roots[pool].append((n, root))
    return roots


def check_retained_exchanges(corpus, blocks):
    requests = records(corpus / 'retained-native.input.jsonl')
    replies = records(corpus / 'retained-native.output.jsonl')
    positions = {block['rawSha256']: block['height'] for block in blocks}
    seen = []
    for request, reply in zip(requests, replies, strict=True):
        if request['command'] != 'project':
            continue
        raw = bytes.fromhex(request['rawBlock'])
        body = read_original(raw)
        projected = reply['block']
        height = positions.get(body.raw_sha256)
        require(raw == (corpus / ('rejected.raw' if height is None else blocks[height]['path'])).read_bytes(),
                'retained project is not from the original captured input')
        require(reply['outcome'] == 'ok' and projected['rawSha256'] == body.raw_sha256 and
                projected['hash'] == body.block_hash and projected['parentHash'] == body.parent_hash,
                'retained projection source identity differs')
        for (txid, bundles), dto in zip(wire_components(raw, body), projected['transactions'], strict=True):
            require(dto['hash'] == txid, 'retained transaction ordinal differs')
            for pool in POOLS:
                bundle = bundles.get(pool)
                require(dto[pool] == (None if bundle is None else bundle.projection),
                        'retained pool Action body differs from wire')
        seen.append({'height': height, 'rawSha256': body.raw_sha256})
    require([r['height'] for r in seen] == [420, None, 424, 428], 'retained project inventory differs')
    return seen


def check_notes(report, events, roots):
    require(report['scope'] == ROLE, 'notes are not marked controlled-only')
    notes = report['notes']
    spends = {}
    creators = set()
    for note in notes:
        pool = note['pool']
        require(pool in POOLS, 'unknown pool')
        stream = events[pool]
        create = (note['createHeight'], note['createTx'], note['createAction'])
        spend = (note['spendHeight'], note['spendTx'], note['spendAction'])
        require(create in stream, 'missing wire creator')
        require((pool, create) not in creators and (pool, spend) not in spends, 'duplicate note occurrence')
        creators.add((pool, create))
        spends[pool, spend] = note['value']
        position, source_bundle, source = stream[create]
        require(source_bundle.flags & 2 and (source.cmx.hex(), source.nullifier.hex()) == (note['cmx'], note['rho']),
                'creator wire fields differ')
        require(spend in stream, 'missing wire spender')
        _, spend_bundle, target = stream[spend]
        require(spend_bundle.flags & 1 and (target.nullifier.hex(), spend_bundle.anchor.hex()) ==
                (note['nullifier'], note['anchor']), 'spend wire fields differ')
        require(sum(wire.nullifier == target.nullifier for _, _, wire in stream.values()) == 1,
                'nullifier does not select exactly one pool occurrence')
        require(type(note['value']) is int and note['value'] > 0, 'not a nonzero controlled note')
        require(note['position'] == position, 'creator position differs')
        cut, parent = note['anchorCut'], spend[0] - 1
        require(create[0] <= cut <= parent, 'anchor cut is not in the owning parent')
        pool_roots = roots[pool]
        require(pool_roots[cut] == (note['leavesAtAnchor'], note['anchor']) and position < note['leavesAtAnchor'],
                'retained anchor root or occupancy differs')
        require(pool_roots[parent] == (note['parentLeaves'], note['parentAnchor']), 'retained parent root differs')
        require(note['equivalentAnchorCuts'] == [c for c in range(parent + 1) if pool_roots[c][1] == note['anchor']],
                'equal-root cut inventory differs')

    for note in notes:
        pool, height, tx = note['pool'], note['createHeight'], note['createTx']
        _, creator_bundle, _ = events[pool][height, tx, note['createAction']]
        spent = sum(value for (p, action), value in spends.items() if p == pool and action[:2] == (height, tx))
        require(note['value'] == spent - creator_bundle.balance, 'fixture deposit/change value differs')

    dummies = set()
    for dummy in report['dummySpends']:
        pool = dummy['pool']
        location = (dummy['height'], dummy['tx'], dummy['action'])
        _, bundle, wire = events[pool][location]
        occurrence = (pool, location)
        require(occurrence not in spends and occurrence not in dummies
                and wire.nullifier.hex() == dummy['nullifier'] and any(wire.nullifier),
                'dummy/real spend classification or wire occurrence differs')
        require(dummy['kind'] == ('fixture-padding' if bundle.flags & 1 else 'spends-disabled'),
                'dummy flags differ')
        dummies.add(occurrence)
    require(spends.keys() | dummies == {(pool, action) for pool, stream in events.items() for action in stream},
            'real/dummy spend inventory differs from raw actions')

    require(report['zeroOutputs'], 'no actual zero-value controlled output')
    for zero in report['zeroOutputs']:
        pool = zero['pool']
        location = (zero['height'], zero['tx'], zero['action'])
        position, _, wire = events[pool][location]
        require((pool, location) not in creators and zero['value'] == 0 and zero['position'] == position
                and (zero['cmx'], zero['rho']) == (wire.cmx.hex(), wire.nullifier.hex()),
                'zero output confused with a nonzero creator')
    require({n['pool'] for n in notes if n['leavesAtAnchor'] < n['parentLeaves']} == set(POOLS),
            'missing a stale-root witness with unrelated appends in both pools')


def challenge(report, events, roots):
    notes = report['notes']
    older = next(n for n in notes if n['pool'] == 'ironwood' and n['leavesAtAnchor'] < n['parentLeaves'])
    dual = next(n for n in notes if n['pool'] == 'ironwood' and n['createHeight'] == 424)
    multi = next(n for n in notes if (n['pool'], n['spendHeight'], n['spendTx']) == ('ironwood', 428, 2))
    _, _, new = events['ironwood'][older['spendHeight'], older['spendTx'], older['spendAction']]
    trials = [
        ('different-pool-same-transaction', dual, {'pool': 'orchard'}, 'creator wire fields differ'),
        ('parent-instead-of-old-anchor', older, {'anchorCut': older['spendHeight'] - 1}, 'retained anchor root or occupancy differs'),
        ('new-output-as-old-note', older, {'cmx': new.cmx.hex(), 'rho': new.nullifier.hex()}, 'creator wire fields differ'),
        ('wrong-global-position', older, {'position': older['position'] + 1}, 'creator position differs'),
        ('dummy-instead-of-real-action', multi, {'spendAction': 1 - multi['spendAction']}, 'spend wire fields differ'),
        ('zero-instead-of-nonzero', older, {'value': 0}, 'not a nonzero controlled note'),
        ('changed-positive-opening-value', older, {'value': older['value'] + 1}, 'fixture deposit/change value differs'),
    ]
    results = []
    for name, row, patch, detail in trials:
        mutated = report | {'notes': [n | patch if n is row else n for n in notes]}
        try:
            check_notes(mutated, events, roots)
        except ValueError as error:
            require(str(error) == detail, f'{name}: unrelated refusal: {error}')
        else:
            raise ValueError(name + ': survived')
        results.append({'control': name, 'refusal': detail})
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True, help='retained inputs directory')
    parser.add_argument('--native', type=Path, required=True, help='locally built lifecycle_notes example')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--toolchain', default='stable', help='rustup toolchain used for the native build')
    args = parser.parse_args()
    corpus, native, output = (path.resolve() for path in (args.corpus, args.native, args.output))
    output.mkdir(parents=True, exist_ok=True)
    blocks, events, counts, retained_roots = read_corpus(corpus)
    exchanges = check_retained_exchanges(corpus, blocks)
    stdout = capture(output, 'run', [native, corpus / 'blocks'])
    report = json.loads(stdout.read_bytes())
    roots = check_cuts(report['treeCuts'], counts, retained_roots)
    check_notes(report, events, roots)
    controls = challenge(report, events, roots)

    commands = {
        'rustc': ['rustc', '+' + args.toolchain, '-vV'],
        'cargo': ['cargo', '+' + args.toolchain, '-V'],
        'architecture': ['file', str(native)],
        'base': ['git', 'rev-parse', 'HEAD'],
        'zebra': ['git', '-C', 'vendor/zebra', 'rev-parse', 'HEAD'],
        'python': [sys.executable, '--version'],
    }
    if sys.platform == 'darwin':
        commands['sdk'] = ['xcrun', '--show-sdk-version']
    for label, command in commands.items():
        capture(output, label, command)
    lock = ROOT / CRATE / 'Cargo.lock'
    packages = tomllib.loads(lock.read_text())['package']
    fixture_names = ('nu5_fixture.rs', 'reward_fixture.rs', 'nu61_fixture.rs', 'nu62_fixture.rs', 'nu63_fixture.rs')
    source_paths = [CRATE / 'Cargo.toml', CRATE / 'Cargo.lock', CRATE / 'examples/lifecycle_notes.rs',
                    *(CRATE / 'src/historical' / name for name in fixture_names),
                    *(Path('tools') / name for name in ('lifecycle_notes.py', 'utxo_provenance_reference.py',
                                                       'mixed_block_reference.py', 'zip229_reference.py',
                                                       'zip244_reference.py'))]
    corpus_files = ('profile.json', 'corpus-manifest.json', 'corpus-prefix.index.jsonl', 'prefix.index.jsonl',
                    'reference.jsonl', 'retained-native.input.jsonl', 'retained-native.output.jsonl', 'rejected.raw')
    put(output / 'inputs.json', {'directory': str(corpus), 'blocks': blocks,
                                 'supporting': {name: identity(corpus / name) for name in corpus_files}})
    put(output / 'notes.json', report)
    transcripts = {}
    for label in ('build', 'run', *commands):
        entries = [output / f'{label}.{suffix}' for suffix in ('command', 'stdout', 'stderr')]
        if all(path.is_file() for path in entries):
            transcripts[label] = {path.name: identity(path) for path in entries}
    put(output / 'evidence.json', {
        'scope': ROLE, 'anchorCutConvention': 'positive-height records, post-block H has cut H',
        'native': {'path': str(native), **identity(native)},
        'sources': {str(p): identity(ROOT / p) for p in source_paths},
        'lockedSdk': [{k: p[k] for k in ('name', 'version', 'source', 'checksum')} for p in packages
                      if p['name'] in ('orchard', 'incrementalmerkletree', 'zcash_note_encryption', 'zcash_primitives')],
        'exchanges': exchanges, 'retainedRootComparisons': {p: len(retained_roots[p]) for p in POOLS},
        'comparisonControls': controls, 'transcripts': transcripts,
        'outputs': {name: identity(output / name) for name in ('notes.json', 'inputs.json')},
    })
    print(f"{len(report['notes'])} controlled lifecycles; {len(report['dummySpends'])} classified dummy spends; "
          f"{len(controls)} comparison controls; {output / 'notes.json'}")


if __name__ == '__main__':
    main()
