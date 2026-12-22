"""Generate source-bound, public-key-only alternate V7 historical spends.

This produces mined candidates and primitive observations, not acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import nu8_shielded_fixtures as shielded
import nu8_suffix as suffix
import nu8_suffix_negatives as negatives
import nu8_suffix_spends_generate as historical
import typed_coin_cases as coin
import v7_authorization_cases as cases
import v7_authorization_reference as authorization
import v7_legacy_reference as legacy
import v7_reference as wire
import v7_transparent_cases as transparent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def dump(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def main():
    p = argparse.ArgumentParser()
    for flag in ('parent', 'h602', 'history', 'projection', 'original-h603', 'miner', 'factory', 'corpus', 'provider', 'output'):
        p.add_argument('--' + flag, type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    historical.validate_corpus(a.corpus, a.original_h603.read_bytes())
    parent = json.loads(a.parent.read_bytes())['state']['snapshot'][0]['state']
    h602 = a.h602.read_bytes()
    parent_hash = hashlib.sha256(hashlib.sha256(h602[:1487]).digest()).digest()
    history = json.loads(a.history.read_bytes())
    if history['blockHash'] != parent_hash[::-1].hex():
        raise ValueError('H602 history belongs to another block')
    previous = json.loads(a.projection.read_bytes())
    economy = suffix.configured_economics(603, 1_250_000_000, previous['economics']['reserve'], [11], [])
    cb = suffix.old_coinbase(6, legacy.EPOCH, 603, [transparent.legacy(economy['subsidy'] + economy['minerFees'], b'\x51')])
    shielded.FIXTURE_POOLS.update({'sapling-historical': 'sapling', 'orchard-historical': 'orchard'})

    def request(parts):
        effects = [(str(t), '0', x['effect']) for t, x in parts.items()]
        auths = [(str(t), '0', x['auth']) for t, x in parts.items()]
        deltas = [(str(t), '0', str(x['balance'])) for t, x in parts.items() if x['balance']]
        value = sum(x['balance'] for x in parts.values()) - 11
        tx = suffix.v7_transaction(legacy.EPOCH, legacy_outputs=[transparent.legacy(value, b'\x51')],
                                   fee=11, effects=effects, auths=auths, deltas=deltas)
        q = cases._base()
        q['epoch'] = str(legacy.EPOCH)
        q['context'].update(parent='602', height='603')
        q['funding']['cut'] = dict(q['context'])
        q['entries'] = []
        q['transactions'] = [{'source': coin._source(tx), 'ordinal': '1', 'selection': None}]
        return q

    with (a.output / 'factory-transcript.jsonl').open('w') as transcript:
        factory = historical.HistoricalFactory(a.factory, a.corpus, transcript)
        try:
            q, plans = shielded.sign_v7(factory, {2: 'sapling-historical', 3: 'orchard-historical'}, request, 0)
        finally:
            factory.close()
    tx = bytes.fromhex(q['transactions'][0]['source']['bytes'])
    hdr = bytearray(a.original_h603.read_bytes()[:140]); hdr[4:36] = parent_hash
    if int.from_bytes(hdr[100:104], 'little') != int.from_bytes(h602[100:104], 'little') + 75:
        raise ValueError('foreign original timestamp context')
    cut = {'profile': parent['profileSha256'], 'revision': wire.SOURCE, 'activation': '600',
           'maxSubsidy': '1250000000', 'parentId': parent_hash.hex(), 'parent': '602', 'height': '603'}
    entries = [coin._entry(dict(c, creator=None)) for c in previous['transparent']['inventory']]
    projection = suffix.transparent_projection(entries, [cb, tx], legacy.EPOCH, 603)
    dump(a.output / 'h603-v7-projection.json', {'scope': 'source-derived-mined-candidate-not-acceptance',
         'economics': economy, 'transparent': projection, 'saplingBalance': 50000, 'orchardBalance': 723380,
         'parentHistoryRoot': history['history']['root']})
    dump(a.output / 'authorization-request.json', q)
    dump(a.output / 'authorization-plans.json', plans)
    # Flipping one signature byte leaves every proof, effect and the other pool unchanged.
    mutations = {'h603-v7': tx}
    for name, typ in (('h603-bad-sapling', 2), ('h603-bad-orchard', 3)):
        plan = next(x for x in plans if x['pool'] == ('sapling' if typ == 2 else 'orchard'))
        sig = bytes.fromhex(plan['bundle'].get('spends', plan['bundle'].get('actions'))[0]['auth']['signature'])
        def change(payload):
            if payload.count(sig) != 1:
                raise ValueError('signature not unique in authorization payload')
            altered = bytes([sig[0] ^ 1]) + sig[1:]
            return payload.replace(sig, altered)
        mutations[name] = negatives.mutate_map(tx, 'auths', typ, change)

    for name, transaction in mutations.items():
        candidate, roots = suffix.block_candidate(bytes(hdr) + b'\xfd\x40\x05' + bytes(1344),
                            [cb, transaction], history['history']['root'], legacy.EPOCH, cut)
        (a.output / (name + '-candidate.raw')).write_bytes(candidate)
        result = subprocess.run([str(a.miner), candidate[:140].hex(), str(a.workers)], check=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        header = bytes.fromhex(result.stdout.strip())
        if len(header) != 1487 or header[:108] != candidate[:108]:
            raise ValueError('miner returned foreign header')
        raw = header + candidate[1487:]
        (a.output / (name + '.raw')).write_bytes(raw)
        obs = negatives.observe(raw)
        qcase = json.loads(json.dumps(q))
        qcase['transactions'][0]['source'] = coin._source(transaction)
        plans_case = authorization.inventory(qcase, 0)
        scope = {'case': name, 'rawSha256': sha(raw), 'ordinal': 1, 'source': transaction.hex(),
                 'start': obs['occurrences'][1]['span'][0], 'stop': obs['occurrences'][1]['span'][1]}
        requests = [{'scope': scope, 'pool': plan['pool'], 'revision': plan['revision'], 'bundle': plan['bundle']} for plan in plans_case]
        native = subprocess.run([str(a.provider)], input=''.join(json.dumps(x, separators=(',', ':')) + '\n' for x in requests),
                                capture_output=True, text=True, check=True, timeout=120)
        responses = [json.loads(x) for x in native.stdout.splitlines()]
        if len(responses) != 2:
            raise ValueError('native response cardinality')
        target = {'h603-bad-sapling': 'sapling', 'h603-bad-orchard': 'orchard'}.get(name)
        for plan, req, response in zip(plans_case, requests, responses, strict=True):
            if set(response) != {'request', 'derived', 'calls'} or response['request'] != req:
                raise ValueError('native response association failure')
            expected_calls = plan['calls']
            calls = response['calls']
            if len(calls) != len(expected_calls):
                raise ValueError('native call cardinality')
            for want, got in zip(expected_calls, calls, strict=True):
                expected = not (plan['pool'] == target and want['role'] in ('spendSignature', 'actionSignature') and want['index'] == 0)
                if {**want, 'accepted': expected} != got:
                    raise ValueError('unexpected native result: ' + repr(got))
        dump(a.output / (name + '-native-shielded.json'), {'scope': 'source-bound-native-component-not-acceptance',
             'requests': requests, 'responses': responses})
        dump(a.output / (name + '-mined.json'), {'scope': 'mined-candidate-not-acceptance', 'sha256': sha(raw),
             'headerHash': hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex(),
             'receivedAt': int.from_bytes(header[100:104], 'little'), 'transactionId': obs['occurrences'][1]['txid'],
             'transactionSha256': sha(transaction), 'stageIntended': 'shielded-authorization' if target else 'accept',
             'mutations': negatives.mutation_ranges(tx, transaction),
             'roots': {k: roots[k] for k in ('transactionRoot', 'authorizationRoot', 'combinedCommitment')}})


if __name__ == '__main__':
    main()
