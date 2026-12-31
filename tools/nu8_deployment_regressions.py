#!/usr/bin/env python3
"""Fresh deployment-worker observations over the original expired and supplied cases.

This is not a re-seal of the older six-session campaign. Live history belongs to
its own independently mined deployment lane. Keep all original raw pins, but
allow fresh source-bound tree witnesses and re-query the native compressions.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path

import nu8_acceptance_campaign as campaign
from nu8_acceptance_campaign import A, B, C, D, SPENDS, ALT, FUNDED, Step, digest, require, wire
from nu8_reports import logical_file
import v7_state_tree_reference as trees


def sessions():
    groups = {k: v for k, v in campaign.sessions().items() if not k.startswith('live-')}
    groups['h599'].extend([
        Step('late-invalid', (A, B, C, 'h603-bad-old-binding'), 4, 'rejected', 'shielded authorization'),
        Step('healthy-after-invalid', (A, B, C, D), 4)])
    return groups


def originals(root):
    for name, pin in campaign.SOURCES.items():
        require(digest(campaign.ROOT / name) == pin, 'frozen data ' + name)
    for name, pin in campaign.PINS.items():
        if name.startswith(('Prefix-complete/', 'MixedFixtures/')):
            require(digest(root / name) == pin, 'original input ' + name)
    blocks = campaign.expired_inputs(root)
    for name, row in blocks.items():
        require((root / 'MixedFixtures' / (name + '.raw')).read_bytes().hex() == row['sourceHex'], name)
    for family in ('alt-spends', 'negatives'):
        data = json.loads((campaign.FIXTURES / (family + '.json')).read_bytes())
        for name, row in data.get('cases', data).items():
            raw = (root / 'MixedFixtures' / (name + '.raw')).read_bytes()
            require(name not in blocks and row['sha256'] == sha256(raw).hexdigest() and
                    campaign.adjacent.fingerprint(raw[:1487]) == row['headerHash'], name + ' original')
            require(campaign.headers.verify(raw[:1487], 200, 9) == (name not in campaign.INVALID_EQ),
                    name + ' Equihash')
            blocks[name] = {'sourceHex': raw.hex(), 'receivedAt': row['receivedAt']}
    require(set(blocks) == {n for steps in sessions().values() for step in steps for n in step.blocks},
            'unexercised original')
    return blocks


def needed(root):
    names = {path for path in campaign.expected_files(sessions()) if path != 'identity.json'}
    return campaign.runtime.compression_inputs(
        root / 'Campaign' / path for path in sorted(names)
        if path.endswith('.json') and not path.endswith('.request.json'))


def run(root, paths):
    blocks = originals(root)
    binaries = {name: digest(path) for name, path in paths.items()}
    folder = root / 'Campaign'
    folder.mkdir()
    groups = sessions()
    with ThreadPoolExecutor(max_workers=2) as pool:
        tasks = [pool.submit(campaign.execute, root, blocks, paths, name, steps) for name, steps in groups.items()]
        for task in tasks:
            task.result()
    with trees.Trees(paths['native']) as provider:
        records = provider.record_runtime_inputs(list(needed(root).values()))
    (folder / 'compressions.json').write_bytes(wire(records))
    require(binaries == {name: digest(path) for name, path in paths.items()}, 'producer changed')
    (folder / 'identity.json').write_bytes(wire({'programs': binaries,
        'controls': {k: campaign.plan(root, steps) for k, steps in groups.items()},
        'files': {p.name: digest(p) for p in folder.iterdir()}}))


def verify(root, *, legacy_reports=False):
    groups, blocks = sessions(), originals(root)
    folder = root / 'Campaign'
    def read(name):
        return logical_file(folder / (name + '.json'))
    identity = read('identity')
    names = campaign.expected_files(groups, legacy_reports=legacy_reports) | {'compressions.json'}
    require(names == {p.name for p in folder.iterdir()} and
            identity['files'] == {n: digest(folder / n) for n in names - {'identity.json'}}, 'campaign inventory')
    require(set(identity['programs']) == set(campaign.COMPONENTS) and
            identity['controls'] == {k: campaign.plan(root, steps) for k, steps in groups.items()}, 'execution plan')
    records = json.loads((folder / 'compressions.json').read_bytes())
    require([campaign.runtime._key(row) for row in records] == list(needed(root)), 'compression schedule')
    known, jobs, rounds = campaign.verify_sessions(root, blocks, groups, read, records, legacy_reports=legacy_reports)
    require(set(known) == {'h599', 'funded-h599', A, B, C, D, SPENDS, FUNDED, ALT}, 'positive inventory')
    require(known[ALT] != known[A] and known[FUNDED]['fdldf'] == 8333334, 'funded or competing state')
    for bad, good in [('h601-bad-legacy-auth', B), ('h603-bad-old-binding', D),
                      ('h603-bad-sapling', SPENDS), ('h603-bad-orchard', SPENDS)]:
        def txids(name):
            return [r['txid'] for r in read(name)['attempts'][0]['resolution']['rows']]
        require(txids(bad) == txids(good) and blocks[bad] != blocks[good], bad + ' changed authorization')
    require(read('late-invalid')['progress'] == 3 and read('late-invalid')['observed'] == known[D] and
            read('healthy-after-invalid')['observed'] == known[D], 'failed replacement publication')
    print(json.dumps({'boots': len(groups), 'requests': sum(map(len, groups.values())), 'attempts': jobs,
                      'treeRounds': rounds, 'compressions': len(records), 'projections': sorted(known),
                      'nativeReexecutedByReader': False}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['run', 'verify'])
    parser.add_argument('--root', required=True, type=Path)
    parser.add_argument('--legacy-reports', action='store_true', help='verify an older logical-only campaign')
    for role in campaign.COMPONENTS:
        parser.add_argument('--' + role, type=Path)
    args = parser.parse_args()
    if args.mode == 'run' and args.legacy_reports:
        parser.error('--legacy-reports applies only to verification')
    root = args.root.resolve()
    if args.mode == 'run':
        if not all(getattr(args, role) for role in campaign.COMPONENTS):
            parser.error('run needs all worker and provider executables')
        run(root, {role: getattr(args, role).resolve(strict=True) for role in campaign.COMPONENTS})
    verify(root, legacy_reports=args.legacy_reports)


if __name__ == '__main__':
    main()
