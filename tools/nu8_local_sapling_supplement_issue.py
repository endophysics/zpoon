#!/usr/bin/env python3
"""Issue the mixed-authorizer crossing supplement with the existing public-test factory."""
import argparse
import os
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import nu8_local_sapling_fixtures as f
import nu8_sapling_lifecycle_issue as l
import typed_coin_reference as coins
from nu8_sapling_lifecycle_reference import SaplingHistory, need, original_blocks, original_rows, reverse, same, sha
from nu8_sapling_lifecycle_worker import meta

WINNER = 'heavy600-mixed'
NEXT = 'heavy601-continuation'
SPENDS = ((0xf4, 50000),)
# NU8 admission forbids negative Sapling balances. The old-format jobs
# still prove two distinct Outputs and sign Binding over real prevouts.
DESTINATIONS = {7: ((0xa2, 18000), (0xa3, 19000)), 5: ((0xb1, 0), (0xb2, 0)),
                6: ((0xb3, 0), (0xb4, 0))}
ORIGINALS = ('profile.json', 'initialize.jsonl', 'replay.jsonl', 'replay-residual.jsonl',
             'light.jsonl', 'light-residual.jsonl', 'heavy.jsonl', 'heavy-residual.jsonl',
             'live-h600.raw', 'live-h601.raw', 'live-h602.raw', 'heavy600.raw', 'baseline-states.json')


def history(root):
    subtree = SaplingHistory()
    for h, raw in enumerate(original_blocks(root / 'initialize.jsonl', root / 'replay.jsonl')):
        subtree.append(raw, h)
    same(h, 505, 'original fork point')
    for h, q in enumerate(f.lines(root / 'heavy.jsonl'), 506):
        block, = q['blocks']
        subtree.append(bytes.fromhex(block['request']['sourceHex']), h)
    same(h, 599, 'original heavy prefix crosses at H600')
    return subtree


def creator(prefix):
    origin = prefix.select(l.DIRECT_POSITION, None)
    same((origin['height'], origin['format'], origin['ordinal'], origin['index']), (426, 'v6', 2, 0),
         'original historical test note coordinate')
    return l.selected(origin, *SPENDS[0])


def source_tx(tx, ordinal):
    return coins._frame({'id': 'activation-supplement', 'epoch': str(l.BRANCH), 'job': '1', 'budget': '2000000'},
                        {'ordinal': str(ordinal), 'selection': None, 'source': l.projection._source(tx)})


def previous_output(tx, ordinal, height):
    version, txid, cb, _, (out,), _ = source_tx(tx, ordinal)
    same((cb, out['kind'], out['script']), (False, 'legacy', '51'), 'original same-block authorized withdrawal')
    return out | dict(hash=txid, index='0', created=str(height), coinbase=cb, version=str(version), creator=str(ordinal))


def old_authorizer(version, height, coin, data):
    spend = l.suffix.old_input(bytes.fromhex(coin['hash']), int(coin['index']))
    change = int(coin['value']) + data['balance']
    need(change > 0, 'old-format coin does not cover the Sapling deposit')
    base = l.suffix.old_transaction(version, l.BRANCH, height, [spend], [l.legacy(change, b'\x51')])
    empty = 4 if version == 6 else 3
    same(base[-empty:], bytes(empty), 'old-format empty Sapling and Action suffix')
    return base[:-empty] + l.shielded.legacy_bundle('sapling', data) + bytes(empty - 2)


def message(version, tx, coin):
    parser = l.zip244_reference if version == 5 else l.zip229_reference
    return parser.signature_tree(parser.parse(tx), dict(target='shielded', inputIndex=None, hashType=None,
        previousOutputs=[dict(value=int(coin['value']), scriptPubKey=coin['script'])]))['digest']


def continuation_coinbase(profile, balance, height):
    scheduled, additional, locked = l.projection.subsidy_terms(profile['consensus'], height, balance)
    subsidy = scheduled + additional
    return l.suffix.v7_coinbase(l.BRANCH, height, subsidy, [(i, n) for i, n in enumerate(locked) if n],
                               [l.legacy(subsidy - sum(locked), b'\x51')]), balance - additional


def issue(a):
    a.out.mkdir(parents=True, exist_ok=False)
    for name in ORIGINALS:
        shutil.copyfile(a.originals / name, a.out / name)
    a.prover_env = dict(os.environ, RAYON_NUM_THREADS='2')
    f.save(a.out / 'issuers.json', {k: {'path': str(p), **f.seal(p)} for k, p in
        [('factory', a.factory), ('miner', a.miner), ('native', a.native)]})
    hist = history(a.out)
    selected = creator(hist)
    base = (a.out / 'heavy600.raw').read_bytes()
    profile_path = a.out / 'profile.json'
    a.profile = f.load(profile_path)
    profile_hash = sha(profile_path.read_bytes())
    parent = f.load(a.out / 'baseline-states.json')[reverse(hist.tip.hex())]
    before = meta(parent)
    pools = l.projection._pool_trees(before)
    where = l.cut(profile_hash, hist.tip_header, 600, 600)
    same(base[4:36], hist.tip, 'exact heavy H599 header context')
    cb, = f.transactions(base)
    txs = [cb]
    with l.Trees(a.native) as oracle:
        l.same_tree(pools['sapling'], hist.tree(oracle, 599).observe())
        for version in (7, 5, 6):
            spec = [selected] if version == 7 else []
            arrange = dict(version=version, height=600, fee=0, anchorCut=599, cb=cb, where=where)
            if version != 7:
                ordinal = len(txs) - 1
                coin = previous_output(txs[-1], ordinal, 600)
                arrange |= dict(transaction=lambda data: old_authorizer(version, 600, coin, data),
                                messages=lambda tx: [message(version, tx, coin)])
            (tx, record), = l.prove(a, f'v{version}-heavy600', hist, spec, DESTINATIONS[version], [arrange])
            txs.append(tx)
            # Note and proof coordinates must be read back from actual bytes.
            template = f.block_template(base, txs, before['history']['root'], where)
            l.verify_openings(oracle, hist, 599, original_rows(template, 600)[-1], spec, record, DESTINATIONS[version])
        raw = l.mine(a, WINNER, template)
        (a.out / f'{WINNER}.raw').write_bytes(raw)
        mmr, after = l.modern_history(l.HistoryFrontier(l.EPOCH), pools, raw, 600, oracle)
        hist.append(raw, 600)
        l.same_tree(after['sapling'], hist.tree(oracle, 600).observe())
        _, reserve = continuation_coinbase(a.profile, before['nsmValueBalance'], 600)
        cb, _ = continuation_coinbase(a.profile, reserve, 601)
        where = l.cut(profile_hash, raw, 601, 600)
        successor = l.save_case(a, NEXT, raw, mmr.cache()['root'], {'where': where}, [cb], hist.recent)
        l.modern_history(mmr, after, successor, 601, oracle)
        f.save(a.out / 'compressions.json', oracle.export())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('originals', 'out', 'miner', 'factory', 'native'):
        p.add_argument('--' + name, type=lambda s: Path(s).resolve(), required=True)
    issue(p.parse_args())


if __name__ == '__main__':
    main()
