#!/usr/bin/env python3
"""Repair seals around a single semantic contradiction in a disposable packet."""
import argparse
from pathlib import Path

from nu8_sapling_lifecycle_issue import FIRST, HEALTHY, V4, load, save
from nu8_sapling_lifecycle_read import file_seal
from nu8_sapling_lifecycle_reference import need, same, sha, wire
from nu8_sapling_lifecycle_worker import lines, meta


PAYLOAD = {'cmu': 32, 'epk': 32, 'compactCiphertext': 52}
ANCHORS = ('anchor-missing', 'anchor-extra', 'anchor-duplicate', 'anchor-value')
REFUSALS = ('blocked-state', 'blocked-issued', 'stale-state', 'stale-issued', 'generation-state', 'generation-issued')


def write_lines(path, rows):
    path.write_bytes(b''.join(map(wire, rows)))


def replace_byte(value):
    return ('01' if value.startswith('00') else '00') + value[2:]


def native_message(root):
    original = load(root / 'expected.json')[FIRST]['sourceSha256']
    path = root / 'native.jsonl'
    rows = list(lines(path))
    row, = (r for r in rows if r['request']['scope']['case'] == original)
    zero, one = [c for c in row['response']['calls'] if c['role'] == 'spendSignature']
    same([zero['index'], one['index']], [0, 1], 'wrong original signature roles')
    a, b = [c['args']['message'] for c in (zero, one)]
    need(a != b, 'nonseparating original signature messages')
    zero['args']['message'] = b
    write_lines(path, rows)


def rewrite_expected(root, expected):
    save(root / 'expected.json', expected)
    pin = sha((root / 'expected.json').read_bytes())
    for launch in (*root.glob('worker*/launch.json'), *root.glob('generation-control/launch.json')):
        value = load(launch)
        value['inputSeals']['expected.json'] = pin
        save(launch, value)


def creator(root, expected, name, control):
    if control.startswith('recover-'):
        need(name == FIRST, 'frozen recovery control requires the A600 packet')
        if control == 'recover-cmu':
            path = root / 'recover.json'
            record = load(path)
            record['spends'][0]['cmu'] = '00' * 32
        else:
            path = root / 'recover.stdout.json'
            record = load(path)
            record[0]['opening']['cmu'] = '00' * 32
        save(path, record)
        return
    if control.startswith('factory-'):
        field = control.removeprefix('factory-')
        path = root / 'factory' / f'{name}.json'
        record = load(path)
        record['spends'][0][field] = '00' * PAYLOAD[field]
        save(path, record)
        return

    if control == 'witness-cmu':
        # The commitment to the *spent* note is not a serialized spend field.
        # Keep the factory transcript and declared witness mutually consistent.
        path = root / 'factory' / f'{name}.jsonl'
        rows = list(lines(path))
        key = 'cmu'
        value = replace_byte(expected[name]['opening']['spends'][0]['opening'][key])
        expected[name]['opening']['spends'][0]['opening'][key] = value
        for row in rows:
            row['response']['spends'][0]['opening'][key] = value
        write_lines(path, rows)
    else:
        field = control.removeprefix('creator-')
        spent = expected[name]['old'][0]
        if field == 'coordinate':
            spent['position'] -= 1
        else:
            spent[field] = '00' * PAYLOAD[field]
    rewrite_expected(root, expected)


def installed_anchors(root, lane, height, control, published_only):
    path = root / lane / 'stdout.jsonl'
    rows = list(lines(path))
    checked, = (r['detail'] for r in rows if isinstance(r['detail'], dict) and 'historical' in r['detail']
                and meta(r['detail'])['height'] == height)
    published, = (r['state'] for r in rows if r['status'] == 'published' and r['height'] == height)
    for state in (published,) if published_only else (checked, published):
        anchors = state['historical']['maps']['saplingAnchors']
        root_key = meta(state)['saplingRoot']
        i, = (i for i, pair in enumerate(anchors) if pair == [root_key, root_key])
        if control == 'anchor-missing':
            del anchors[i]
        elif control == 'anchor-extra':
            extra = '00' * 32
            need(all(a[0] != extra for a in anchors), 'nonseparating extra anchor')
            anchors.append([extra, extra])
        elif control == 'anchor-duplicate':
            anchors.append(anchors[i].copy())
        else:
            anchors[i][1] = replace_byte(root_key)
    write_lines(path, rows)


def refusal(root, control):
    stage, part = control.split('-')
    lane = 'generation-control' if stage == 'generation' else 'worker-late'
    path = root / lane / 'stdout.jsonl'
    rows = list(lines(path))
    hit, = (r for r in rows if r['status'] == ('stale' if stage == 'generation' else stage))
    if part == 'state':
        meta(hit['state'])['saplingValueBalance'] += 1
    else:
        hit['issued'][0][3] += 1
    write_lines(path, rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('disposable_packet', type=Path)
    p.add_argument('--control', default='signature-message', choices=(
        'signature-message', 'creator-coordinate', 'witness-cmu', 'recover-cmu', 'recover-opening', *ANCHORS, *REFUSALS,
        *(f'{kind}-{field}' for kind in ('creator', 'factory') for field in PAYLOAD)))
    p.add_argument('--published-only', action='store_true', help='leave the checked anchor map unaltered')
    args = p.parse_args()
    root, control = args.disposable_packet, args.control
    same(file_seal(root), load(root / 'seal.json'), 'expected pristine input packet')
    expected = load(root / 'expected.json')
    if control == 'signature-message':
        native_message(root)
    elif control in REFUSALS:
        refusal(root, control)
    else:
        name, installed, lane = ((V4, V4, 'worker-production') if V4 in expected else
                                ('h604-v7-spend-v5', 'h604-v7-spend-v5', 'worker') if (root / 'base.json').is_file() else
                                (FIRST, HEALTHY, 'worker-production'))
        if control in ANCHORS:
            installed_anchors(root, lane, expected[installed]['height'], control, args.published_only)
        else:
            creator(root, expected, name, control)
    save(root / 'seal.json', file_seal(root))


if __name__ == '__main__':
    main()
