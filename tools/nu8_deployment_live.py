#!/usr/bin/env python3
"""Exercise freshly mined funded branches without changing the historical campaign pins."""
import argparse
import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import nu8_acceptance_campaign as campaign
from nu8_acceptance_campaign import digest, require, wire
from nu8_reports import logical_file
import v7_state_tree_reference as trees


def originals(root, expected, groups):
    path = root / 'suffix.json'
    require(digest(path) == expected, 'expected external suffix identity')
    suffix = json.loads(path.read_bytes())
    profile = campaign.projection.LIVE_PROFILE
    campaign.funded_prefix.check_saved(root, profile)
    require(suffix['profile'] == digest(profile) and suffix['prefix'] == {
        k: digest(root / 'LivePrefix' / k) for k in ('initialize.jsonl', 'advance.jsonl', 'h599.json')
    }, 'live activation input')
    require(suffix['ironwood'] == digest(root / 'ShieldedFixtures/live-h602-ironwood.json') and
            suffix['v6Receipts'] == digest(root / 'receipts.json'), 'live fixtures')
    require(set(suffix['cases']) == {name for steps in groups.values() for step in steps for name in step.blocks},
            'live case inventory')
    result = {}
    for name, row in suffix['cases'].items():
        path = root / 'MixedFixtures' / (name + '.raw')
        raw = path.read_bytes()
        require(digest(path) == row['sha256'] and campaign.adjacent.fingerprint(raw[:1487]) == row['headerHash']
                and campaign.headers.verify(raw[:1487], 200, 9), name + ' original header')
        result[name] = {'sourceHex': raw.hex(), 'receivedAt': row['receivedAt']}
    return result


def compression_inputs(folder, groups):
    return campaign.runtime.compression_inputs(
        folder / (step.name + '.json') for steps in groups.values() for step in steps)


def run(root, blocks, groups, paths, expected):
    folder = root / 'Campaign'
    folder.mkdir()
    producers = {k: digest(v) for k, v in paths.items()}
    with ThreadPoolExecutor(max_workers=2) as pool:
        tasks = [pool.submit(campaign.execute, root, blocks, paths, name, steps) for name, steps in groups.items()]
        for task in tasks:
            task.result()
    with trees.Trees(paths['native']) as provider:
        records = provider.record_runtime_inputs(list(compression_inputs(folder, groups).values()))
    (folder / 'compressions.json').write_bytes(wire(records))
    require(producers == {k: digest(v) for k, v in paths.items()}, 'producer changed')
    (folder / 'identity.json').write_bytes(wire({'programs': producers, 'suffix': expected,
        'files': {p.name: digest(p) for p in folder.iterdir()}}))


def verify(root, blocks, groups, expected, *, legacy_reports=False):
    folder = root / 'Campaign'

    def read(name):
        return logical_file(folder / (name + '.json'))

    names = campaign.expected_files(groups, legacy_reports=legacy_reports) | {'compressions.json'}
    identity = read('identity')
    require(identity['suffix'] == expected and set(identity['programs']) == set(campaign.COMPONENTS) - {'controls'}
            and {p.name for p in folder.iterdir()} == names and
            identity['files'] == {n: digest(folder / n) for n in names - {'identity.json'}}, 'live campaign inventory')
    records = json.loads((folder / 'compressions.json').read_bytes())
    require([campaign.runtime._key(row) for row in records] == list(compression_inputs(folder, groups)),
            'live compression inputs')
    known, jobs, rounds = campaign.verify_sessions(root, blocks, groups, read, records, legacy_reports=legacy_reports)
    lineage = ('live-h599', *campaign.projection.LIVE, 'live-competing-h600', 'live-competing-h601')
    require(set(known) == set(lineage), 'missing accepted live projection')
    require([known[k]['historical']['nsmRaw'] for k in lineage] == [23670, 23651, 23636, 23626, 23607, 23655, 23636],
            'branch-local reserve recurrence')
    for name in lineage[1:]:
        depth = len(campaign.projection.lineage(name))
        meta = known[name]['historical']['snapshot'][0]['state']
        require(known[name]['fdldf'] == depth * 8333334 and meta['deferredValueBalance'] == 8400000222 + depth * 12500002,
                name + ' branch-local lockboxes')
    print(json.dumps({'boots': len(groups), 'requests': sum(map(len, groups.values())), 'attempts': jobs,
                      'treeRounds': rounds, 'compressions': len(records), 'projections': sorted(known),
                      'nativeReexecutedByReader': False}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['run', 'verify'])
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--suffix-sha256', required=True)
    parser.add_argument('--legacy-reports', action='store_true', help='verify an older logical-only campaign')
    roles = set(campaign.COMPONENTS) - {'controls'}
    for role in sorted(roles):
        parser.add_argument('--' + role, type=Path)
    args = parser.parse_args()
    if args.mode == 'run' and args.legacy_reports:
        parser.error('--legacy-reports applies only to verification')
    root = args.root.resolve(strict=True)
    groups = {name: steps for name, steps in campaign.sessions().items() if name.startswith('live-')}
    blocks = originals(root, args.suffix_sha256, groups)
    if args.mode == 'run':
        if any(getattr(args, role) is None for role in roles):
            parser.error('run requires all provider and worker paths')
        run(root, blocks, groups, {k: getattr(args, k).resolve(strict=True) for k in roles}, args.suffix_sha256)
    verify(root, blocks, groups, args.suffix_sha256, legacy_reports=args.legacy_reports)


if __name__ == '__main__':
    main()
