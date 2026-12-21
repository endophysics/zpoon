"""Observe Ironwood effects in candidate blocks, without claiming acceptance."""
import argparse
import hashlib
import json
from pathlib import Path

import historical_note_tree_reference as native_tree
import v6_reference
import v7_block_reference as block
import v7_shielded_reference as shielded
import v7_state_tree_reference as tree


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--parent', type=Path, required=True)
    p.add_argument('--blocks', type=Path, nargs='+', required=True)
    p.add_argument('--provider', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    parent = json.loads(args.parent.read_text())
    state = parent['state']['snapshot'][0]['state']
    pool = {'root': bytes.fromhex(state['ironwoodRoot'])[::-1].hex(),
            'frontier': state['ironwoodFrontier'], 'count': state['ironwoodLeafCount']}
    seen = {e['key'] for page in parent['state']['modern']['pages']
            if page['component'] == 'ironwoodNullifiers' for e in page['entries']}
    anchors = {e['key'] for page in parent['state']['modern']['pages']
               if page['component'] == 'ironwoodAnchors' for e in page['entries']}
    tip = state['tip']
    outputs = []
    with tree.Trees(args.provider) as provider:
        for path in args.blocks:
            raw = path.read_bytes()
            q = {'id': str(path), 'job': 1, 'sourceHex': raw.hex(), 'start': 0,
                 'limit': len(raw), 'budget': 2000000, 'countBudget': 100000,
                 'framingOnly': True}
            parsed = block.expected(q)
            if parsed['status'] != 'ok':
                raise ValueError(f'block framing failed: {parsed}')
            header = bytes.fromhex(parsed['headerRawHex'])
            if header[4:36][::-1].hex() != tip:
                raise ValueError('block parent differs from supplied chain')
            tip = hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex()
            leaves, nullifiers, occurrences = [], [], []
            for occurrence in parsed['occurrences']:
                raw_tx = bytes.fromhex(occurrence['rawHex'])
                fmt = occurrence['format']
                if fmt == 'v6':
                    row = v6_reference.parse_v6(raw_tx, 0, len(raw_tx))
                    iw = row['ironwood']
                    if not iw['actions']:
                        continue
                    anchor = bytes.fromhex(iw['anchor']['wireHex'])[::-1].hex()
                    if anchor not in anchors:
                        raise ValueError('unknown old-format Ironwood anchor')
                    for action in iw['actions']:
                        nf = action['nullifier']['wireHex']
                        displayed = bytes.fromhex(nf)[::-1].hex()
                        if displayed in seen:
                            raise ValueError('old-format Ironwood nullifier already used')
                        seen.add(displayed)
                        nullifiers.append(nf)
                        leaves.append(action['cmx']['wireHex'])
                    occurrences.append({'ordinal': occurrence['ordinal'], 'anchor': anchor,
                                        'flags': iw['flags']['value'], 'actions': len(iw['actions'])})
                elif fmt == 'v7':
                    budget = {k: '2000000' for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
                    result = shielded.observe({'bytes': raw_tx.hex(), 'start': '0',
                                               'limit': str(len(raw_tx)), 'budget': budget})
                    if 'error' in result:
                        raise ValueError(f'shielded parsing failed: {result}')
                    iw = next(x for x in result['pools'] if x['type'] == '4')
                    if iw['status'] == 'absent':
                        continue
                    if iw['status'] != 'projected':
                        raise ValueError('opaque Ironwood bundle')
                    anchor = bytes.fromhex(iw['anchor'][2])[::-1].hex()
                    if anchor not in anchors:
                        raise ValueError('Ironwood anchor not registered in parent')
                    for action in iw['actions']:
                        nf = action[1][1][2]
                        displayed = bytes.fromhex(nf)[::-1].hex()
                        if displayed in seen:
                            raise ValueError('Ironwood nullifier already used')
                        seen.add(displayed)
                        nullifiers.append(nf)
                        leaves.append(action[1][3][2])
                    occurrences.append({'ordinal': occurrence['ordinal'], 'anchor': anchor,
                                        'flags': iw['flags'][2], 'actions': len(iw['actions'])})
                elif fmt != 'v5':
                    raise ValueError(f'unsupported transaction format: {fmt}')
            before = dict(pool)
            pool = provider.append('ironwood', pool, leaves)
            reference = native_tree.observe_native(args.provider,
                {'parentFrontier': before['frontier'], 'leaves': leaves, 'compareTree': True})
            if (reference['count'], reference['frontier'], reference['root']) != (
                    pool['count'], pool['frontier'], bytes.fromhex(pool['root'])[::-1].hex()):
                raise ValueError(f'native whole-tree comparison disagrees: {reference}')
            anchors.add(bytes.fromhex(pool['root'])[::-1].hex())
            outputs.append({'file': str(path), 'sha256': hashlib.sha256(raw).hexdigest(),
                            'headerHash': tip, 'parent': before, 'child': pool,
                            'displayRoot': bytes.fromhex(pool['root'])[::-1].hex(),
                            'commitmentsWire': leaves, 'nullifiersWire': nullifiers,
                            'freshAgainstRetainedParentAndEarlierBlocks': True,
                            'occurrences': occurrences, 'nativeWholeTree': reference})
        transcript = provider.export()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps({'scope': 'candidate tree and nullifier observation, not block acceptance',
                                      'blocks': outputs, 'compressionCalls': transcript}, indent=2) + '\n')
    print(json.dumps(outputs[-1], indent=2))


if __name__ == '__main__':
    main()
