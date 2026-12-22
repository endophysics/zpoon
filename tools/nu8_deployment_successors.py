#!/usr/bin/env python3
"""Extend the funded A500 replay through both exclusive funding endpoints.

Only the historical H499 parent and original mined H500 are inputs. H502
uses a V5 coinbase and spends the retained H426 fixture coin in a V7 legacy
input at zero fee. No NU8 worker observation drives mining or signing.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from historical_nu63_evidence import HistoryFrontier, HistorySource
import nu8_acceptance_projection as projection
from nu8_acceptance_exact import exact
from nu8_deployment_driver import qualify
import nu8_deployment_reference as reference
from nu8_funded_prefix_mine import retarget
import nu8_live_suffix as live
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import v7_reference as wire
import v7_transparent_cases as transparent


def digest(data):
    return sha256(data).hexdigest()


def spend(parent):
    donor, = [c for _, c in parent['maps']['utxos'] if c['hash'] == live.DONOR and c['index'] == 0]
    coin = projection._coin(projection._typed_legacy(donor))
    value = int(coin['value'])
    if coin['coinbase'] or coin['created'] != '426' or value != 6939444:
        raise ValueError('unexpected historical donor')

    def create(script):
        return suffix.v7_transaction(live.BRANCH, legacy_inputs=[(recipes._v7_input(coin), value)],
            legacy_outputs=[transparent.legacy(value, b'\x51')], unlocks=[script], fee=0)

    return suffix.sign_legacy_input(create, [coin], live.BRANCH, 1, *suffix.historical_test_key())['transaction']


def mine(root, miner, workers):
    profile = (root / 'funded-profiles/funding-after.json').read_bytes()
    parent_bytes = (root / 'funded-after-fork/parent.json').read_bytes()
    parent = json.loads(parent_bytes)['state']
    co = json.loads(profile)['consensus']
    state = parent['snapshot'][0]['state']
    if (state['height'], state['profileSha256'], co['activations']['nu8']) != (499, digest(profile), 500):
        raise ValueError('wrong deployment predecessor')
    headers = projection._page_contents(parent['snapshot'])['headers']
    if len(headers) != 113 or headers[-1]['hash'] != state['tip']:
        raise ValueError('incomplete target window')
    window = [(row['time'], row['nBits']) for row in headers]
    limit = int(co['pow']['powLimit'], 16)
    roots = tuple(bytes.fromhex(state[p + 'Root'])[::-1] for p in projection.POOLS)
    prior = bytes.fromhex(state['tip'])[::-1]
    history, reserve = state['history']['root'], state['nsmValueBalance']
    frontier = HistoryFrontier(live.EPOCH)
    out = root / 'funded-successors'
    out.mkdir()
    steps, records = [], []
    for h in range(500, 503):
        plan = reference.rewards(co, h, reserve)
        if bool(plan['deposits']) != (h < 502):
            raise ValueError('funding interval does not match the endpoint experiment')
        if h == 500:
            raw = (root / 'funded-a500-original/candidate.raw').read_bytes()
            source, = json.loads((root / 'funded-a500-original/cases.json').read_bytes())['steps']
            if digest(raw) != source['sha256'] or raw[4:36] != prior:
                raise ValueError('wrong activation original')
            txs = [raw[1488:]]
        else:
            outputs = [transparent.legacy(plan['claim'], b'\x51')]
            txs = ([suffix.v7_coinbase(live.BRANCH, h, plan['subsidy'], plan['deposits'], outputs)]
                   if h == 501 else [suffix.old_coinbase(5, live.BRANCH, h, outputs), spend(parent)])
            cut = dict(profile=digest(profile), revision=wire.SOURCE, activation='500',
                       maxSubsidy=str(co['subsidy']['maxSubsidy']), parentId=prior.hex(),
                       parent=str(h - 1), height=str(h))
            timestamp, bits = window[-1][0] + 75, retarget(window, limit)
            template = (b'\x04\x00\x00\x00' + prior + bytes(64) + timestamp.to_bytes(4, 'little') +
                        bits.to_bytes(4, 'little') + bytes(32) + b'\xfd\x40\x05' + bytes(1344))
            candidate, _ = suffix.block_candidate(template, txs, history, live.BRANCH, cut)
            header = bytes.fromhex(subprocess.check_output([miner, candidate[:140].hex(), str(workers)],
                                                           text=True).strip())
            if len(header) != 1487 or header[:108] != candidate[:108]:
                raise ValueError('solver changed the header template')
            raw = header + candidate[1487:]
        timestamp, bits = int.from_bytes(raw[100:104], 'little'), int.from_bytes(raw[104:108], 'little')
        name = f'h{h}.raw'
        (out / name).write_bytes(raw)
        steps.append(dict(kind='accept', file=name, sha256=digest(raw), receivedAt=timestamp))
        records.append(dict(height=h, parent=prior[::-1].hex(), history=history,
                            transactions=list(map(digest, txs)), plan=plan))
        prior = live.digest(raw)
        leaf = HistorySource(prior, raw[100:108], (0, 0, 0), (0, 0)).leaf(h, roots, live.EPOCH)
        frontier = frontier.append(leaf)
        history, reserve = frontier.cache()['root'], plan['reserve']
        window.append((timestamp, bits))
        print(h, digest(raw), flush=True)
    result = dict(steps=steps, mining=records, parentSha256=digest(parent_bytes), profileSha256=digest(profile),
                  minerSha256=digest(miner.read_bytes()), workers=workers, sourceSha256=digest(Path(__file__).read_bytes()))
    (out / 'cases.json').write_text(json.dumps(result, indent=2) + '\n')


def cold_agreement(root):
    """Independently check both sessions before crediting cold state agreement."""
    a, b = [qualify(root / name, profile=root / 'funded-profiles/funding-after.json',
                    initialize=root / 'funded-after-cut/initialize.jsonl',
                    advance=root / 'funded-after-fork/advance.jsonl',
                    cases=root / 'funded-successors/cases.json')[0] for name in ('extended', 'cold')]
    if a['initial']['session'] == b['initial']['session']:
        raise ValueError('cold run reused a session')
    for k in ('sources', 'programs', 'casesSha256', 'initializeSha256', 'advanceSha256', 'profileSha256'):
        exact(a[k], b[k], 'cold identity: ' + k)
    if len(a['records']) != 3:
        raise ValueError('missing a funded step')
    exact(a['initial']['observed'], b['initial']['observed'], 'cold predecessor')
    for h, (left, right) in enumerate(zip(a['records'], b['records'], strict=True), 500):
        exact(left['request']['blocks'], right['request']['blocks'], f'H{h} original bytes')
        for k in ('status', 'observed', 'issued', 'generation', 'phase'):
            exact(left['response'][k], right['response'][k], f'H{h} cold {k}')
        print(h, 'cold replay agrees')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['mine', 'compare'])
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--miner', type=Path)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    if args.mode == 'mine':
        if args.miner is None or args.workers < 1:
            parser.error('mine requires --miner and a positive worker count')
        mine(args.root, args.miner, args.workers)
    else:
        cold_agreement(args.root)
