"""Mine a H602 V7 recoverable coinbase and native-signed Bonsai spend.

Consumes the economics owner's explicit helper and real native factory/provider.
Outputs are source-bound candidate evidence, not an accepted transition.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess

import nu8_shielded_fixtures as shielded
import nu8_suffix as suffix
import typed_coin_cases as coin
import v7_legacy_reference as legacy
import v7_reference as wire


def main():
    p = argparse.ArgumentParser()
    for flag in ('parent', 'h601', 'history', 'projection', 'pq-transaction',
                 'original-h602', 'miner', 'recovery-module', 'factory', 'provider', 'output'):
        p.add_argument('--' + flag, type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    spec = importlib.util.spec_from_file_location('nu8_recoverable', a.recovery_module)
    recovery = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(recovery)
    old = json.loads(a.parent.read_bytes())['state']['snapshot'][0]['state']
    h601, tx = a.h601.read_bytes(), a.pq_transaction.read_bytes()
    h601_hash = hashlib.sha256(hashlib.sha256(h601[:1487]).digest()).digest()
    previous = json.loads(a.projection.read_bytes())
    history = json.loads(a.history.read_bytes())
    if history['blockHash'] != h601_hash[::-1].hex():
        raise ValueError('history belongs to a different H601 block')
    economy = suffix.configured_economics(602, 1_250_000_000, previous['economics']['reserve'], [13], [2])
    amount = economy['subsidy'] + economy['minerFees'] - 5
    a.output.mkdir(parents=True, exist_ok=True)
    shielded.FIXTURE_POOLS['recoverable-coinbase'] = 'ironwood'
    with (a.output / 'h602-coinbase-native-transcript.jsonl').open('w') as transcript:
        with shielded.Factory(a.factory, transcript) as factory:
            cb, plans = recovery.build_v7_coinbase(legacy.EPOCH, 602, economy['subsidy'],
                economy['mandatoryFees'], economy['grossFees'], amount, factory)
            replies = factory.verify(plans, {'case':'configured-nu8-recovery-coinbase',
                                              'height':'602', 'ordinal':'0'})
    (a.output / 'h602-coinbase-authorization.json').write_text(
        json.dumps({'plans':plans, 'replies':replies}, indent=2) + '\n')
    entries = [coin._entry(dict(c, creator=None)) for c in previous['transparent']['inventory']]
    projection = suffix.transparent_projection(entries, [cb, tx], legacy.EPOCH, 602)
    hdr = bytearray(a.original_h602.read_bytes()[:140])
    hdr[4:36] = h601_hash
    if int.from_bytes(hdr[100:104], 'little') != int.from_bytes(h601[100:104], 'little') + 75:
        raise ValueError('foreign original timestamp context')
    cut = {'profile':old['profileSha256'], 'revision':wire.SOURCE, 'activation':'600',
           'maxSubsidy':'1250000000', 'parentId':h601_hash.hex(), 'parent':'601', 'height':'602'}
    header = bytes(hdr) + b'\xfd\x40\x05' + bytes(1344)
    candidate, observation = suffix.block_candidate(header, [cb, tx], history['history']['root'], legacy.EPOCH, cut)
    (a.output / 'h602-candidate.raw').write_bytes(candidate)
    (a.output / 'h602-projection.json').write_text(json.dumps({
        'scope':'source-derived-mined-candidate-not-acceptance', 'economics':economy,
        'transparent':projection, 'parentHistoryRoot':history['history']['root'],
        'roots':{k:observation[k] for k in ('transactionRoot','authorizationRoot','combinedCommitment')},
    }, indent=2) + '\n')
    result = subprocess.run([str(a.miner), candidate[:140].hex(), str(a.workers)],
                            check=True, stdout=subprocess.PIPE, text=True)
    mined_header = bytes.fromhex(result.stdout.strip())
    if mined_header[:108] != candidate[:108] or len(mined_header) != len(header):
        raise ValueError('miner returned a foreign header')
    raw = mined_header + candidate[len(header):]
    (a.output / 'h602.raw').write_bytes(raw)
    request = recovery.recovery_request(legacy.EPOCH, raw, cb)
    with (a.output / 'h602-recovery-native-transcript.jsonl').open('w') as transcript:
        with shielded.Factory(a.provider, transcript) as provider:
            response = provider.exchange(request)
    (a.output / 'h602-recovery.json').write_text(json.dumps({'request':request,'response':response}, indent=2) + '\n')
    if (response.get('ok') is not True or
            [item.get('value') for item in response.get('recoveredOutputs', [])] != [5, 0]):
        raise ValueError('native recovery did not recover the expected coinbase outputs')
    (a.output / 'h602-mined.json').write_text(json.dumps({
        'scope':'mined-candidate-not-acceptance', 'sha256':hashlib.sha256(raw).hexdigest(),
        'headerHash':hashlib.sha256(hashlib.sha256(mined_header).digest()).digest()[::-1].hex(),
        'receivedAt':int.from_bytes(mined_header[100:104], 'little')}, indent=2) + '\n')


if __name__ == '__main__':
    main()
