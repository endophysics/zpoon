#!/usr/bin/env python3
"""Read-only comparator regression on the selected genuine branch packet."""

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
from sapling_local_controls import SIBLING, check_states, equal, load, require, schedule, wire


def pages(state):
    return [page for page in state['snapshot'][1:-1] if page['component'] == 'saplingAnchors']


def check(packet):
    init, primary, alt, bad = load(packet / 'inputs')
    session = schedule(init, primary, alt, bad)
    replies = packet / 'branch.stdout.jsonl'
    index = {label: n for n, (label, *_) in enumerate(session.expected, 1)}
    donor_index, sibling_index = index[f'h{alt.height}'], index[SIBLING]
    with replies.open() as stream:
        donor, sibling = (json.loads(line)['state'] for n, line in enumerate(stream)
                          if n in (donor_index, sibling_index))
    donor_map, sibling_map = (state['maps']['saplingAnchors'] for state in (donor, sibling))
    donor_pages, sibling_pages = pages(donor), pages(sibling)
    donor_meta, sibling_meta = (state['snapshot'][0]['state'] for state in (donor, sibling))
    equal([donor_meta['height'], donor_meta['chainWork']],
          [sibling_meta['height'], sibling_meta['chainWork']], 'same-height, same-work siblings')
    equal([len(page['entries']) for page in donor_pages], [len(page['entries']) for page in sibling_pages],
          'same-count snapshot substitution')
    donor_roots, sibling_roots = ([key for key, _ in table] for table in (donor_map, sibling_map))
    for roots, frames in ((donor_roots, donor_pages), (sibling_roots, sibling_pages)):
        equal(roots, [entry for page in frames for entry in page['entries']], 'authentic anchor views')
    require(set(donor_roots) - set(sibling_roots) == {donor_meta['saplingRoot']}, 'only abandoned root added')
    require(set(sibling_roots) - set(donor_roots) == {sibling_meta['saplingRoot']}, 'only genuine root removed')
    print(f"H{alt.height} successful reply {sibling_index + 1}; donor reply {donor_index + 1}; "
          f"work {sibling_meta['chainWork']}; {len(sibling_roots)} anchors; "
          f"replacing {sibling_meta['saplingRoot']} with {donor_meta['saplingRoot']}")

    with TemporaryDirectory() as directory:
        scratch = Path(directory)
        for views, failure in ((('snapshot', 'map'), 'snapshot'), (('snapshot',), 'snapshot'), (('map',), 'map')):
            with replies.open() as stream, (scratch / replies.name).open('w') as altered:
                for n, line in enumerate(stream):
                    if n == sibling_index:
                        row = json.loads(line)
                        require(row['status'] == 'ok' and row['tip'] == alt.tip, 'not the successful genuine sibling')
                        if 'snapshot' in views:
                            for page, replacement in zip(pages(row['state']), donor_pages, strict=True):
                                page['entries'] = replacement['entries']
                        if 'map' in views:
                            row['state']['maps']['saplingAnchors'] = donor_map
                        line = wire(row)
                    altered.write(line)
            try:
                check_states(session, primary, scratch)
            except ValueError as error:
                equal(str(error), f'{SIBLING}: Sapling anchors {failure}', 'wrong rejection site')
                print(f"{'+'.join(views)}: rejected: {error}")
            else:
                raise AssertionError(f"{'+'.join(views)}: comparator accepted the abandoned sibling's anchors")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet', type=Path)
    check(parser.parse_args().packet)
