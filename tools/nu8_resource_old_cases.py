#!/usr/bin/env python3
"""Mine signed old-Script siblings on the retained configured H600 parent.

All keys are public nonproduction fixture keys. Mining and fixture construction
are outside validator measurements; these candidates are not acceptance receipts.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

import historical_script_reference as script
import nu8_header_provider as headers
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import nu8_transition_isolates as base
import v7_legacy_reference as legacy
import v7_reference as wire
import v7_transparent_cases as transparent
import zip229_reference as v6
import zip244_reference as v5


def identity(path):
    data = path.read_bytes()
    return {'path': str(path.resolve()), 'bytes': len(data), 'sha256': sha256(data).hexdigest()}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--miner', type=Path, required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    source = a.inputs / 'MixedFixtures' / 'h601.raw'
    h600 = a.inputs / 'MixedFixtures' / 'h600.raw'
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != base.ORIGINALS[601]:
        raise ValueError('foreign original H601')
    txs = base.txs(raw)
    if raw[4:36] != sha256(sha256(h600.read_bytes()[:1487]).digest()).digest():
        raise ValueError('foreign H600 parent')
    branch = legacy.EPOCH
    # Public, deliberately trivial test-only keys. CHECKMULTISIG tries the
    # topmost (rightmost serialized) key first; the other signs the message.
    wrong_key, signing_key = script.pub(1), script.pub(2)
    lock = b'\x51' + script.push(signing_key) + script.push(wrong_key) + b'\x52\xae'
    change = recipes._created(txs[1], branch, 601, 1, 0)
    value = int(change['value'])
    if change['script'] != '51' or value <= 15:
        raise ValueError('unexpected retained V7 change')
    funding = suffix.old_transaction(5, branch, 601, [recipes._old_input(change)],
                                     [transparent.legacy(value - 4, lock)])
    funded = recipes._created(funding, branch, 601, 2, 0)
    provenance = []

    def signed(version, coin, ordinal, amount, output_script, bad=False):
        lib = v5 if version == 5 else v6
        def build(unlock):
            return suffix.old_transaction(version, branch, 601,
                [suffix.old_input(bytes.fromhex(coin['hash']), int(coin['index']), unlock)],
                [transparent.legacy(amount, output_script)])
        context = {'target': 'transparent', 'inputIndex': 0, 'hashType': 1,
                   'previousOutputs': [{'value': int(coin['value']), 'scriptPubKey': lock.hex()}]}
        unsigned = build(b'')
        tree = lib.signature_tree(lib.parse(unsigned), context)
        message = bytes.fromhex(tree['digest'])
        signed_message = sha256(b'NU8 old fixture wrong message:' + message).digest() if bad else message
        sig = script.sign(signed_message, 2, 1)
        unlock = b'\x00' + script.push(sig)
        result = build(unlock)
        if lib.signature_tree(lib.parse(result), context)['digest'] != tree['digest']:
            raise ValueError('unlock changed signature message')
        if script.verify(message, sig, wrong_key) or script.verify(message, sig, signing_key) == bad:
            raise ValueError('incorrect trial results')
        provenance.append({'version': version, 'occurrence': ordinal, 'input': 0,
                           'previous': coin, 'context': context, 'lock': lock.hex(),
                           'unlock': unlock.hex(), 'signature': sig.hex(), 'message': message.hex(),
                           'signedMessage': signed_message.hex(), 'expectedTrials': [False, not bad],
                           'tree': tree, 'bad': bad})
        return result

    second = signed(6, funded, 3, value - 4, lock)
    second_coin = recipes._created(second, branch, 601, 3, 0)
    good = signed(5, second_coin, 4, value - 15, b'\x51')
    bad = signed(5, second_coin, 4, value - 15, b'\x51', bad=True)
    cut = {'profile': base.PROFILE, 'revision': wire.SOURCE, 'activation': '600',
           'maxSubsidy': '1250000000', 'parentId': raw[4:36].hex(),
           'parent': '600', 'height': '601'}
    cases = {}
    for name, last in [('h601-old-good', good), ('h601-old-bad', bad)]:
        candidate, roots = suffix.block_candidate(raw[:1487], [txs[0], txs[1], funding, second, last],
                                                  base.HISTORY[601], branch, cut)
        (a.output / (name + '-candidate.raw')).write_bytes(candidate)
        cases[name] = (candidate, roots)
    (a.output / 'construction.json').write_text(json.dumps({
        'scope': 'mined candidates only; parent is retained H599 history followed by retained H600',
        'inputs': [identity(source), identity(h600)], 'miner': identity(a.miner),
        'generator': identity(Path(__file__)), 'publicKeys': [signing_key.hex(), wrong_key.hex()],
        'lock': lock.hex(), 'cases': {'h601-old-good': ['V6 coinbase', 'V7 signed existing', 'V5 funding', 'V6 signed', 'V5 signed'],
                                    'h601-old-bad': ['V6 coinbase', 'V7 signed existing', 'V5 funding', 'V6 signed', 'V5 wrong-message signature']},
        'trials': provenance, 'roots': {k: v[1] for k, v in cases.items()}}, sort_keys=True) + '\n')

    def mine(item):
        name, (candidate, _) = item
        command = [str(a.miner.resolve()), candidate[:140].hex(), str(a.workers)]
        start = time.monotonic()
        proc = subprocess.run(command, capture_output=True, text=True, timeout=1800)
        product = {'command': command, 'stdout': proc.stdout, 'stderr': proc.stderr,
                   'exit': proc.returncode, 'seconds': time.monotonic() - start}
        (a.output / (name + '-mining.json')).write_text(json.dumps(product, sort_keys=True) + '\n')
        if proc.returncode:
            raise RuntimeError('miner failed: ' + name)
        header = bytes.fromhex(proc.stdout.strip())
        if len(header) != 1487 or header[:108] != candidate[:108] or not headers.verify(header, 200, 9):
            raise ValueError('invalid mined header')
        bits = int.from_bytes(header[104:108], 'little')
        target = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
        if int.from_bytes(sha256(sha256(header).digest()).digest(), 'little') > target:
            raise ValueError('insufficient work')
        block = a.output / (name + '.raw')
        block.write_bytes(header + candidate[1487:])
        return name, {'block': identity(block), 'receivedAt': int.from_bytes(header[100:104], 'little')}
    with ThreadPoolExecutor(max_workers=2) as pool:
        mined = dict(pool.map(mine, cases.items()))
    (a.output / 'mined.json').write_text(json.dumps(mined, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()
