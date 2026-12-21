"""Remine original-block mutations with recomputed source commitments.

These are candidate negatives, not observations of a rejection stage. Mutants
that change shielded proof inputs retain the original proofs and therefore do
not isolate state checks from proof verification; their metadata says so.
"""
import argparse
import difflib
import hashlib
import json
from pathlib import Path
import subprocess

import fees_cases
import nu8_suffix as suffix
import typed_coin_cases as coin
import typed_coin_reference as coins
import v7_block_reference as block
import v7_legacy_reference as legacy
import v7_reference as wire


def observe(raw):
    result = block.expected({'id':'negative', 'job':1, 'sourceHex':raw.hex(), 'start':0,
                             'limit':len(raw), 'countBudget':100, 'budget':2000000})
    if result['status'] != 'ok':
        raise ValueError(result)
    return result


def mutation_ranges(original, mutant):
    """Report each changed original-transaction byte interval, including inserts."""
    return [{'beforeOffset':a, 'afterOffset':c, 'beforeHex':original[a:b].hex(),
             'afterHex':mutant[c:d].hex()}
            for op, a, b, c, d in difflib.SequenceMatcher(
                None, original, mutant, autojunk=False).get_opcodes() if op != 'equal']


def mutate_map(raw, role, typ, transform):
    budget = dict.fromkeys(('perMap','entries','payload','totalPayload','items'), '2000000')
    view = wire.observe({**coin._source(raw), 'budget':budget, 'op':'exact', 'queries':[]})
    if 'value' not in view:
        raise ValueError(view)
    env = view['value']
    entries = [item for item in env[role] if item[0] == str(typ) and item[1] == '0']
    if len(entries) != 1:
        raise ValueError('missing or duplicate bundle')
    old = bytes.fromhex(entries[0][2])
    entries[0][2] = transform(old).hex()
    return wire.encode(env)


def main():
    p = argparse.ArgumentParser()
    for flag in ('parent', 'h600', 'h600-history', 'h601', 'h601-history', 'h601-projection', 'h602', 'miner', 'output'):
        p.add_argument('--' + flag, type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    state = json.loads(a.parent.read_bytes())['state']['snapshot'][0]['state']
    base601, base602 = a.h601.read_bytes(), a.h602.read_bytes()
    obs601, obs602 = observe(base601), observe(base602)
    tx601 = [bytes.fromhex(x['rawHex']) for x in obs601['occurrences']]
    tx602 = [bytes.fromhex(x['rawHex']) for x in obs602['occurrences']]
    projection = json.loads(a.h601_projection.read_bytes())
    old_signature = bytes.fromhex(projection['legacyAuthorization']['signature'])
    changed_signature = old_signature[:-2] + bytes([old_signature[-2] ^ 1]) + old_signature[-1:]
    if tx601[1].count(old_signature) != 1:
        raise ValueError('signature occurrence is ambiguous')
    bad_sig = tx601[1].replace(old_signature, changed_signature)
    c = projection['transparent']['rows'][1]['spent'][0]
    point = bytes.fromhex(c['hash']) + int(c['index']).to_bytes(4, 'little')
    q = {'id':'pq-frame','epoch':str(legacy.EPOCH),'job':'1','budget':'2000000'}
    tx = {'source':coin._source(tx602[1]),'ordinal':'1','selection':None}
    _, _, _, inputs, _, _ = coins._frame(q, tx)
    if len(inputs) != 1 or inputs[0][2] != 'pq':
        raise ValueError('H602 does not have the expected PQ input')
    previous = bytes.fromhex(inputs[0][0]) + int(inputs[0][1]).to_bytes(4, 'little')
    def swap_input(body):
        if body.count(previous) != 1:
            raise ValueError('PQ input occurrence is ambiguous')
        return body.replace(previous, point)
    bad_reused = mutate_map(tx602[1], 'effects', 0, swap_input)
    def bad_subsidy(body):
        result = bytearray(body)
        n = int.from_bytes(result[4:12], 'little') + 1
        result[4:12] = n.to_bytes(8, 'little')
        return bytes(result)
    def bad_deposit(body):
        height = int.from_bytes(body[:4], 'little')
        subsidy = int.from_bytes(body[4:12], 'little')
        if body != fees_cases.cb(height, subsidy, ()):
            raise ValueError('unexpected coinbase deposit payload')
        return fees_cases.cb(height, subsidy, ((0,1),))
    bad_s = mutate_map(tx602[0], 'effects', 1, bad_subsidy)
    bad_d = mutate_map(tx602[0], 'effects', 1, bad_deposit)
    def foreign_anchor(body):
        return bytes([body[0] ^ 1]) + body[1:]
    bad_anchor = mutate_map(tx601[3], 'auths', 4, foreign_anchor)
    # H601's original first Ironwood action nullifier, extracted from source.
    b = wire.observe({**coin._source(tx601[3]), 'budget':dict.fromkeys(('perMap','entries','payload','totalPayload','items'),'2000000'), 'op':'exact', 'queries':[]})['value']
    iw = bytes.fromhex(next(e[2] for e in b['effects'] if e[0] == '4'))
    if iw[0] != 2:
        raise ValueError('unexpected H601 Ironwood action count')
    prior_nf = iw[33:65]
    def reused_nullifier(body):
        if body[0] != 2:
            raise ValueError('unexpected H602 Ironwood action count')
        return body[:33] + prior_nf + body[65:]
    bad_nf = mutate_map(tx602[0], 'effects', 4, reused_nullifier)
    cases = [
        ('h601-bad-legacy-auth', base601, tx601, 1, bad_sig, a.h600_history, 'legacy-authorization', True, 'same effect txid; only ECDSA authorizing bytes changed'),
        ('h602-wrong-subsidy', base602, tx602, 0, bad_s, a.h601_history, 'economic-plan', False, 'coinbase subsidy increased; shielded authorizations now stale'),
        ('h602-wrong-deposit', base602, tx602, 0, bad_d, a.h601_history, 'economic-plan', False, 'fabricated 1-zat FDLDF deposit; shielded authorizations now stale'),
        ('h602-reused-input', base602, tx602, 1, bad_reused, a.h601_history, 'coin-resolution', False, 'PQ input points to already consumed H599 legacy input'),
        ('h601-foreign-anchor', base601, tx601, 3, bad_anchor, a.h600_history, 'shielded-anchor', True, 'foreign anchor fails trees.prepare pre-authorization; aggregate proof remains original'),
        ('h602-reused-nullifier', base602, tx602, 0, bad_nf, a.h601_history, 'shielded-nullifier', False, 'copied prior Ironwood nullifier fails trees.prepare pre-authorization'),
    ]
    a.output.mkdir(parents=True, exist_ok=True)
    for name, original, txs, ordinal, replacement, history_path, stage, same_txid, note in cases:
        mutated = list(txs)
        mutated[ordinal] = replacement
        parent_height = 600 if original is base601 else 601
        parent_hash = original[4:36]
        history = json.loads(history_path.read_bytes())['history']['root']
        cut = {'profile':state['profileSha256'], 'revision':wire.SOURCE, 'activation':'600',
               'maxSubsidy':'1250000000', 'parentId':parent_hash.hex(),
               'parent':str(parent_height), 'height':str(parent_height+1)}
        candidate, _ = suffix.block_candidate(original[:1487], mutated, history, legacy.EPOCH, cut)
        before, after = observe(original), observe(candidate)
        same = before['occurrences'][ordinal]['txid'] == after['occurrences'][ordinal]['txid']
        if same_txid and not same:
            raise ValueError('authorizing mutation changed txid')
        (a.output / (name + '-candidate.raw')).write_bytes(candidate)
        answer = subprocess.run([str(a.miner), candidate[:140].hex(), str(a.workers)],
                                check=True, stdout=subprocess.PIPE, text=True)
        header = bytes.fromhex(answer.stdout.strip())
        if header[:108] != candidate[:108] or len(header) != 1487:
            raise ValueError('miner returned a foreign header')
        raw = header + candidate[1487:]
        (a.output / (name + '.raw')).write_bytes(raw)
        info = {'scope':'mined-mutant-not-observed-rejection', 'stageIntended':stage,
                'limitation':note, 'baseSha256':hashlib.sha256(original).hexdigest(),
                'sha256':hashlib.sha256(raw).hexdigest(), 'occurrence':ordinal,
                'originalTxid':before['occurrences'][ordinal]['txid'],
                'mutantTxid':after['occurrences'][ordinal]['txid'], 'sameTxid':same,
                'oldTransactionSha256':hashlib.sha256(txs[ordinal]).hexdigest(),
                'newTransactionSha256':hashlib.sha256(replacement).hexdigest(),
                'transactionMutations':mutation_ranges(txs[ordinal], replacement),
                'receivedAt':int.from_bytes(header[100:104], 'little')}
        (a.output / (name + '.json')).write_text(json.dumps(info, indent=2) + '\n')


if __name__ == '__main__':
    main()
