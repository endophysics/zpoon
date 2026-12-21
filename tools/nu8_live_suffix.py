"""Mine the original two branches and adjacent negatives for the frozen funding history.

Uses public fixture keys only. The history accumulator and rewards are derived
from original inputs, not an accepted NU8 snapshot or a previous worker run.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from historical_nu63_evidence import HistoryEpoch, HistoryFrontier, HistorySource
import nu8_acceptance_projection as projection
from nu8_funded_prefix_mine import retarget
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import v7_pq_reference as pq
import v7_reference as wire
import v7_transparent_cases as transparent

BRANCH = projection.BRANCH
EPOCH = HistoryEpoch(3, BRANCH)
DONOR = 'a8dce05be96a65be909bafdaaab7f59a248bf0b1d8694273830b970fcbef9fe0'


def digest(raw):
    return sha256(sha256(raw[:1487]).digest()).digest()


def rewards(height, reserve, fee=0, removal=0):
    if not 600 <= height < 636:
        raise ValueError('outside funded interval')
    plan = suffix.configured_economics(height, 1_250_000_000, reserve, [fee], [removal])
    amount = plan['subsidy']
    plan['deposits'] = [(0, 12 * amount // 100), (1, 8 * amount // 100)]
    plan['claim'] = amount + plan['minerFees'] - sum(v for _, v in plan['deposits'])
    return plan


def transactions(parent, bonsai):
    donor, = [c for _, c in parent['maps']['utxos'] if c['hash'] == DONOR and c['index'] == 0]
    coin = projection._coin(projection._typed_legacy(donor))
    if coin['coinbase'] or coin['created'] != '426':
        raise ValueError('wrong retained donor')
    value, locked = int(coin['value']), 1_000_000
    secret, public = suffix.historical_test_key()
    with suffix.BonsaiFactory(bonsai) as factory:
        key, _ = factory.sign(b'')
        commitment = pq.commitment(recipes.legacy.push(key) + b'\xba')
        output = locked.to_bytes(8, 'little') + b'\x00\x01' + commitment

        def create(script):
            return suffix.v7_transaction(BRANCH, legacy_inputs=[(recipes._v7_input(coin), value)],
                legacy_outputs=[transparent.legacy(value - locked - 7, b'\x51')], pq_outputs=[output],
                unlocks=[script], fee=7)

        original = suffix.sign_legacy_input(create, [coin], BRANCH, 1, secret, public)['transaction']
        new = recipes._created(original, BRANCH, 601, 1, 1)
        new['creator'] = None

        def consume(script):
            return suffix.v7_transaction(BRANCH, pq_inputs=[(recipes._v7_input(new), locked)],
                legacy_outputs=[transparent.legacy(locked - 15, b'\x51')], unlocks=[script], fee=13, removal=2)

        spend = suffix.sign_pq(factory, consume, [new], BRANCH, 1)['transaction']
    return original, spend


def coinbase(plan, height, version=7, adjustment=0):
    outputs = [transparent.legacy(plan['claim'] + adjustment, b'\x51')]
    if version != 7:
        return suffix.old_coinbase(version, BRANCH, height, outputs)
    return suffix.v7_coinbase(BRANCH, height, plan['subsidy'], plan['deposits'], outputs,
                              claimed_fees=plan['grossFees'], mandatory_fees=plan['mandatoryFees'])


def generate(args):
    out = args.output
    out.mkdir(exist_ok=False)
    parent = json.loads(args.parent.read_bytes())['state']
    state = parent['snapshot'][0]['state']
    profile = sha256(projection.LIVE_PROFILE.read_bytes()).hexdigest()
    if (state['profileSha256'], state['height'], state['nsmValueBalance'], state['deferredValueBalance']) != (
            profile, 599, 23670, 8400000222):
        raise ValueError('not the derived funded H599')
    headers = projection._page_contents(parent['snapshot'])['headers']
    last = headers[-1]
    if last['hash'] != state['tip'] or len(headers) != 113:
        raise ValueError('missing retained target window')
    window = [(row['time'], row['nBits']) for row in headers]
    limit = int(parent['profile']['consensus']['pow']['powLimit'], 16)
    for _ in range(4):
        window.append((window[-1][0] + 75, retarget(window, limit)))
    roots = tuple(bytes.fromhex(state[p + 'Root'])[::-1] for p in projection.POOLS)
    create, spend = transactions(parent, args.bonsai)
    cases = {}

    def mine(name, height, previous, history, txs, plan, target='accept'):
        cut = {'profile': profile, 'revision': wire.SOURCE, 'activation': '600', 'maxSubsidy': '1250000000',
               'parentId': previous.hex(), 'parent': str(height - 1), 'height': str(height)}
        timestamp, bits = window[height - 604]
        template = (b'\x04\x00\x00\x00' + previous + bytes(64) + timestamp.to_bytes(4, 'little') +
                    bits.to_bytes(4, 'little') + bytes(32) + b'\xfd\x40\x05' + bytes(1344))
        candidate, commitments = suffix.block_candidate(template, txs, history, BRANCH, cut)
        header = bytes.fromhex(subprocess.check_output([args.miner, candidate[:140].hex(), str(args.workers)],
                                                       text=True).strip())
        if len(header) != 1487 or header[:108] != candidate[:108]:
            raise ValueError('foreign mined header')
        raw = header + candidate[1487:]
        (out / (name + '.raw')).write_bytes(raw)
        cases[name] = {'sha256': sha256(raw).hexdigest(), 'headerHash': digest(raw)[::-1].hex(),
                       'receivedAt': timestamp, 'height': height, 'parent': previous[::-1].hex(),
                       'historyRoot': history, 'stage': target, 'plan': plan,
                       'transactions': [sha256(t).hexdigest() for t in txs],
                       'roots': {k: commitments[k] for k in ('transactionRoot', 'authorizationRoot', 'combinedCommitment')}}
        print(name, cases[name]['headerHash'], flush=True)
        return raw

    def append(frontier, raw, height, installed=roots, counts=(0, 0, 0)):
        source = HistorySource(digest(raw), raw[100:108], counts, (0, 0))
        return frontier.append(source.leaf(height, installed, EPOCH))

    previous, history = bytes.fromhex(state['tip'])[::-1], state['history']['root']
    a = rewards(600, state['nsmValueBalance'])
    x = mine('live-h600', 600, previous, history, [coinbase(a, 600)], a)
    first = append(HistoryFrontier(EPOCH), x, 600)
    b = rewards(601, a['reserve'], 7)
    y = mine('live-h601', 601, digest(x), first.cache()['root'], [coinbase(b, 601, 5), create], b)
    second = append(first, y, 601)
    c = rewards(602, b['reserve'], 13, 2)
    v6 = json.loads((args.v6 / 'receipts.json').read_bytes())
    if (v6['height'], v6['payout']) != (602, c['claim']):
        raise ValueError('foreign V6 economics')
    valid, invalid = [(args.v6 / (n + '.raw')).read_bytes() for n in ('valid', 'invalid-note')]
    for tag, tx in zip(('valid', 'invalid-note'), (valid, invalid), strict=True):
        if sha256(tx).hexdigest() != v6['cases'][tag]['sha256']:
            raise ValueError('foreign V6 transaction')
    z = mine('live-h602', 602, digest(y), second.cache()['root'], [valid, spend], c)
    tree = out / 'live-h602-ironwood.json'
    with (out / 'ironwood.log').open('xb') as log:
        subprocess.run([sys.executable, '-B', Path(__file__).with_name('nu8_shielded_fixtures_tree.py'),
                        '--parent', args.parent, '--blocks', *(out / (name + '.raw') for name in projection.LIVE[:3]),
                        '--provider', args.native, '--output', tree], check=True, stdout=log)
    installed = bytes.fromhex(json.loads(tree.read_bytes())['blocks'][-1]['child']['root'])
    third = append(second, z, 602, (*roots[:2], installed), (0, 0, 1))
    d = rewards(603, c['reserve'])
    mine('live-h603', 603, digest(z), third.cache()['root'], [coinbase(d, 603)], d)
    mine('live-h601-wrong-claim', 601, digest(x), first.cache()['root'],
         [coinbase(b, 601, 5, -1), create], b, 'legacyClaim')
    mine('live-h602-invalid-note', 602, digest(y), second.cache()['root'], [invalid, spend], c, 'invalid-note')
    bad = bytearray(valid)
    bad[-32] ^= 1  # one low bit of the final V6 binding signature; all effects unchanged
    mine('live-h602-bad-binding', 602, digest(y), second.cache()['root'], [bytes(bad), spend], c, 'binding')
    # The same parent coin funds a different branch one height earlier. Its
    # fee contribution changes the reserve already at the competing activation.
    alt = rewards(600, state['nsmValueBalance'], 7)
    w = mine('live-competing-h600', 600, previous, history, [coinbase(alt, 600, 5), create], alt)
    alt_first = append(HistoryFrontier(EPOCH), w, 600)
    alt_child = rewards(601, alt['reserve'])
    mine('live-competing-h601', 601, digest(w), alt_first.cache()['root'], [coinbase(alt_child, 601)], alt_child)
    pins = {k: sha256((args.parent.parent / k).read_bytes()).hexdigest()
            for k in ('initialize.jsonl', 'advance.jsonl', 'h599.json')}
    (out / 'suffix.json').write_text(json.dumps({'profile': profile, 'prefix': pins,
        'origin': 'configured-funding-from-genesis', 'donor': DONOR, 'cases': cases,
        'v6Receipts': sha256((args.v6 / 'receipts.json').read_bytes()).hexdigest(),
        'ironwood': sha256(tree.read_bytes()).hexdigest()}, sort_keys=True, indent=2) + '\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('parent', 'miner', 'bonsai', 'v6', 'native', 'output'):
        parser.add_argument('--' + flag, type=Path, required=True)
    parser.add_argument('--workers', type=int, default=3)
    generate(parser.parse_args())
