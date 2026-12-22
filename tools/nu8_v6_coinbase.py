#!/usr/bin/env python3
"""Generate and verify deterministic NU8 V6 Ironwood coinbase fixtures.

The payout is the entire miner claim, including the five-zatoshi Ironwood
output. The invalid-note control has a genuine independently proved and signed
bundle, but does not encrypt its notes to the coinbase all-zero OVK.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

import v6_reference
import v7_reference
import zip229_reference as digest

BRANCH = 0x42e13092
ROOT = Path(__file__).resolve().parents[1]
SIGNING = {'target': 'shielded', 'inputIndex': None, 'hashType': None, 'previousOutputs': []}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def component(payload):
    effect = bytes.fromhex(payload['effect'])
    auth = bytes.fromhex(payload['auth'])
    count, at = v6_reference._read_compact(effect, 0, len(effect))
    count = count['value']
    if count != 2 or len(effect) != at + 820 * count + 1 or payload['balance'] != -5:
        raise ValueError('unexpected factory effect')
    _, end = v6_reference._read_compact(auth, 32, len(auth))
    proof_size = int.from_bytes(auth[33:end], 'little') if end > 33 else auth[32]
    proof_end = end + proof_size
    if len(auth) != proof_end + (count + 1) * 66:
        raise ValueError('unexpected factory authorization length')
    signatures = []
    for i in range(count + 1):
        start = proof_end + i * 66
        if auth[start:start + 2] != b'\x01\x00':
            raise ValueError('unexpected factory signature encoding')
        signatures.append(auth[start + 2:start + 66])
    return effect + int(payload['balance']).to_bytes(8, 'little', signed=True) + auth[:proof_end] + b''.join(signatures)


def raw_coinbase(height, payout, payload):
    number = height.to_bytes((height.bit_length() + 7) // 8 or 1, 'little')
    if number[-1] & 0x80:
        number += b'\x00'
    if len(number) > 75:
        raise ValueError('height script is too large')
    script = bytes([len(number)]) + number + b'\x00'
    txin = bytes(32) + b'\xff' * 4 + v7_reference.compact(len(script)) + script + b'\xff' * 4
    txout = (payout - 5).to_bytes(8, 'little', signed=True) + b'\x01\x51'
    empty = v6_reference.v6_bytes(branch=BRANCH, lock_time=0, expiry_height=height,
                                   inputs=[txin], outputs=[txout])
    if empty[-1:] != b'\x00':
        raise ValueError('unexpected empty Ironwood component')
    return empty[:-1] + component(payload)


def native_request(tx, message, height):
    c = tx.ironwood
    sig = lambda s: {'message': message, 'signature': s.hex()}
    return {'pool': 'ironwood', 'revision': 'PostNu6_3', 'scope': {'height': height, 'ordinal': 0},
            'bundle': {'balance': int.from_bytes(c.value_balance, 'little', signed=True),
                       'anchor': c.anchor.hex(), 'flags': c.flags[0], 'proof': c.proof.hex(),
                       'actions': [{'cv': a.cv.hex(), 'nf': a.nullifier.hex(), 'rk': a.rk.hex(),
                                    'cmx': a.cmx.hex(), 'epk': a.ephemeral_key.hex(),
                                    'auth': sig(a.spend_auth_sig)} for a in c.actions],
                       'binding': sig(c.binding_sig)}}


def actions(tx):
    return [(a.cv + a.nullifier + a.rk + a.cmx + a.ephemeral_key + a.encrypted_ciphertext +
             a.out_ciphertext).hex() for a in tx.ironwood.actions]


def generate(args):
    if not 0 <= args.height <= 0xffffffff or not 5 <= args.payout <= 2_100_000_000_000_000:
        raise ValueError('height or total payout outside supported domain')
    args.output.mkdir(parents=True, exist_ok=True)
    if any((args.output / x).exists() for x in ('valid.raw', 'invalid-note.raw', 'receipts.json')):
        raise FileExistsError('refusing to overwrite fixture evidence')
    receipts = {'branch': BRANCH, 'height': args.height, 'payout': args.payout,
                'factorySha256': sha(args.factory.read_bytes()), 'cases': {},
                'sources': {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in [
                    Path(__file__), ROOT / 'tools/v6_reference.py', ROOT / 'tools/v7_reference.py',
                    ROOT / 'tools/zip229_reference.py', ROOT / 'crates/shielded-native/src/protocol_fixture.rs',
                    ROOT / 'crates/shielded-native/src/main.rs', ROOT / 'crates/shielded-native/Cargo.lock']}}
    process = subprocess.Popen([str(args.factory)], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, text=True, bufsize=1)
    def call(request):
        process.stdin.write(json.dumps(request, separators=(',', ':')) + '\n')
        process.stdin.flush()
        line = process.stdout.readline()
        if not line:
            raise RuntimeError('native factory terminated unexpectedly')
        response = json.loads(line)
        if 'error' in response:
            raise RuntimeError(response['error'])
        return response
    try:
        for name in ('valid', 'invalid-note'):
            calls = []
            def invoke(request):
                response = call(request)
                calls.append({'request': request, 'response': response})
                return response
            fixture = 'nu8-v6-' + name
            provisional = invoke({'fixture': fixture, 'messages': []})
            first = raw_coinbase(args.height, args.payout, provisional)
            before = digest.parse(first)
            message = digest.signature_tree(before, SIGNING)['digest']
            signed = invoke({'fixture': fixture, 'messages': [message] * 3})
            raw = raw_coinbase(args.height, args.payout, signed)
            tx = digest.parse(raw)
            if tx.stop != len(raw) or digest.classification(tx) != 'coinbase' or signed['effect'] != provisional['effect'] or digest.signature_tree(tx, SIGNING)['digest'] != message:
                raise ValueError('original transaction changed during signing')
            request = native_request(tx, message, args.height)
            verify = invoke(request)
            if (set(verify) != {'request', 'derived', 'calls'} or verify['request'] != request
                    or len(verify['calls']) != 4 or not all(c['accepted'] for c in verify['calls'])):
                raise ValueError('native proof or V6 authorization failed')
            # rawSha256 is only an association token here; the controller must
            # repeat recovery with the actual complete block digest.
            recovery = invoke({'recovery': 'ironwood-v3', 'rawSha256': sha(raw),
                               'branchId': BRANCH, 'actions': actions(tx)})
            if name == 'valid':
                if not recovery.get('ok') or sorted(o['value'] for o in recovery['recoveredOutputs']) != [0, 5]:
                    raise ValueError('valid note recovery failed')
            elif recovery.get('ok') is not False or recovery.get('code') != 'invalid-note':
                raise ValueError('invalid note control unexpectedly recovered')
            (args.output / (name + '.raw')).write_bytes(raw)
            receipts['cases'][name] = {'sha256': sha(raw), 'length': len(raw), 'signatureDigest': message,
                'txid': digest.txid_tree(tx)['digest'], 'authDigest': digest.authorization_tree(tx)['digest'],
                'nullifiers': [a.nullifier.hex() for a in tx.ironwood.actions],
                'noteCommitments': [a.cmx.hex() for a in tx.ironwood.actions], 'calls': calls}
    finally:
        process.stdin.close()
        stderr = process.stderr.read()
        status = process.wait()
        if status or stderr:
            raise RuntimeError(f'native factory exit {status}: {stderr}')
    (args.output / 'receipts.json').write_text(json.dumps(receipts, indent=2, sort_keys=True) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int, required=True)
    parser.add_argument('--payout', type=int, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--factory', type=Path, required=True, help='fixture-factory-enabled shielded-native executable')
    generate(parser.parse_args())


if __name__ == '__main__':
    main()
