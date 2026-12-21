"""H599 supplied configured cache → real H600–602 candidate bytes, not admission.

The parent projection is from the NU7 BranchProbe replay (snapshot SHA256
 e982fadeba7629b7b13a4d9025eef8d95adec9b29b27ea683e573b5ecd82fe7c).
The override is explicit on the history calculation only. Independent candidate
post-block roots are supplied, not obtained from the SDK or inferred validated.
The original mixed suffix and independent MMR records are nonproduction fixtures.
"""
from copy import deepcopy
from hashlib import sha256
import json

from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
from v6_reference import _header, _read_compact, parse_v6
from v5_cases import parse_v5
from v7_block_reference import _v7_plan


def _source(raw):
    _, end = _header(raw, 0, len(raw))
    count, at = _read_compact(raw, end, len(raw))
    activity = [0, 0, 0]
    for ordinal in range(count['value']):
        v = int.from_bytes(raw[at:at+4], 'little')
        if v == 0x80000007:
            at, envelope, _, _ = _v7_plan(raw, at, len(raw), len(raw), ordinal, framing_only=True)
            tags = {int(tag) for tag, _, _ in envelope['value']['effects']}
            active = [pool in tags for pool in (2, 3, 4)]
        else:
            tx = {0x80000005: parse_v5, 0x80000006: parse_v6}[v](raw, at, len(raw))
            at = tx['stop']
            active = [bool(tx['sapling']['spends'] or tx['sapling']['outputs']),
                      bool(tx['orchard']['actions']), bool(tx.get('ironwood', {}).get('actions'))]
        for i, present in enumerate(active):
            activity[i] += present
    if at != len(raw):
        raise ValueError('trailing block data')
    return HistorySource(sha256(sha256(raw[:end]).digest()).digest(), raw[100:108], tuple(activity), (0, 0))


def activation_coinbase(root):
    raw = (root / 'fixtures/modern/h600.raw').read_bytes()
    _, header = _header(raw, 0, len(raw))
    count, start = _read_compact(raw, header, len(raw))
    tx = parse_v6(raw, start, len(raw))
    if count['value'] != 1 or tx['stop'] != len(raw):
        raise ValueError('H600 is not the selected V6 singleton')
    return raw[start:]


def cases(root):
    base = root / 'fixtures/modern'
    parent = json.loads((base / 'h599-history.json').read_bytes())
    frontier = HistoryFrontier(HistoryEpoch(3, 0x42e13092))
    request = {'parent': parent, 'attempts': []}
    result = {'status': 'ok', 'parent': parent['history'], 'steps': []}
    tip = parent['tip']
    for height in (600, 601, 602):
        raw = (base / f'h{height}.raw').read_bytes()
        fixture = json.loads((base / f'h{height}-history.json').read_bytes())
        source = _source(raw)
        roots = tuple(bytes.fromhex(r)[::-1] for r in fixture['roots'])
        frontier = frontier.append(source.leaf(height, roots, frontier.epoch))
        if (raw[4:36][::-1].hex() != tip or source.block_hash[::-1].hex() != fixture['blockHash'] or
                frontier.cache() != fixture['history'] or list(source.tx_counts) != fixture['activity']):
            raise ValueError(f'H{height} source/history fixture disagreement')
        if height == 601:
            wrong = bytearray(raw)
            wrong[4] ^= 1
            request['attempts'].append({'block': wrong.hex(), 'roots': fixture['roots']})
            result['steps'].append(dict(result['steps'][-1], stage='unlinked'))
        tip = fixture['blockHash']
        request['attempts'].append({'block': raw.hex(), 'roots': fixture['roots']})
        result['steps'].append({'tip': tip, 'stage': 'appended', 'history': frontier.cache()})
        if height == 600:
            yield 'activation-reset', deepcopy(request), deepcopy(result)
            bad = deepcopy(request)
            bad['parent']['history']['root'] = '00' * 32
            yield 'wrong-predecessor-root', bad, {'status': 'precondition', 'stage': 'history-root'}
    yield 'unlinked-then-mixed-continuation', request, result
