#!/usr/bin/env python3
"""Construct only the new mixed-route test siblings; use existing fixture signers."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess

import historical_script_reference as fixture_signer
import nu8_header_provider as headers
from nu8_local_recovery_cases import digest, emit, identity, need, same
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import nu8_transition_isolates as originals
import v7_legacy_cases as cases
import v7_legacy_reference as legacy
import v7_reference as wire
import v7_transparent_cases as transparent
import zip229_reference as v6
import zip244_reference as v5

HEIGHT = 602
GOOD, BAD = 'mixed-h602', 'mixed-h602-late'
BRANCH = legacy.EPOCH
# Intentionally unequal types and independent reference schedules.
MODES = {3: (5, 2), 4: (6, 3)}
MINER_SOURCE = ('Cargo.lock', 'Cargo.toml', 'src/main.rs')


def p2pkh(key):
    return b'\x76\xa9\x14' + legacy.digest('hash160', key) + b'\x88\xac'


def old_digest(version, raw, previous, tag, index=0):
    lib = {5: v5, 6: v6}[version]
    context = {'target': 'transparent', 'inputIndex': index, 'hashType': tag,
               'previousOutputs': [{'value': int(c['value']), 'scriptPubKey': c['script']} for c in previous]}
    return bytes.fromhex(lib.signature_tree(lib.parse(raw), context)['digest'])


def expectation_inputs(folder):
    orig = {h: (folder / f'h{h}.raw').read_bytes() for h in (601, 602)}
    for h, raw in orig.items():
        same(digest(raw), originals.ORIGINALS[h], f'original h{h} bytes')
    return orig


def templates(folder):
    src = expectation_inputs(folder)
    parent, block = (originals.txs(src[h]) for h in (601, 602))
    key, wrong = fixture_signer.pub(2), fixture_signer.pub(1)
    # The rightmost key is tried first. Preserve both the false and true trials.
    lock = b'\x51' + cases.push(key) + cases.push(wrong) + b'\x52\xae'
    coin = recipes._created(parent[3], BRANCH, HEIGHT - 1, 3, 0)
    amount = int(coin['value'])
    same(coin['script'], '51', 'original h601 unspent output')

    def old(version, previous, script, unlock=b''):
        return suffix.old_transaction(version, BRANCH, HEIGHT,
            [suffix.old_input(bytes.fromhex(previous['hash']), int(previous['index']), unlock)],
            [transparent.legacy(amount, script)])

    funding = old(5, coin, lock)
    previous = recipes._created(funding, BRANCH, HEIGHT, 2, 0)
    old_transactions, witnesses = [], []
    for row, (version, tag) in MODES.items():
        output = p2pkh(key) if version == 6 else lock
        message = old_digest(version, old(version, previous, output), [previous], tag)
        sig = fixture_signer.sign(message, 2, tag)
        unlock = b'\x00' + cases.push(sig)
        signed = old(version, previous, output, unlock)
        same(old_digest(version, signed, [previous], tag), message, 'old authorization does not edit binding')
        need(message != old_digest(version, signed, [previous], 1), 'old demand differs from ALL')
        need(not legacy.verify(wrong, sig[:-1], message) and legacy.verify(key, sig[:-1], message),
             'old fixture genuinely tries false, then true')
        witnesses.append({'occurrence': row, 'version': version, 'tag': tag, 'previous': previous,
                          'message': message.hex(), 'signature': sig.hex(), 'keys': [wrong.hex(), key.hex()]})
        previous = recipes._created(signed, BRANCH, HEIGHT, row, 0)
        old_transactions.append(signed)

    def modern(unlock):
        return suffix.v7_transaction(BRANCH, [(cases._input(previous), amount)],
                                    [transparent.legacy(amount, b'\x51')], unlocks=[unlock])

    good = suffix.sign_legacy_input(modern, [previous], BRANCH, 5, 2, key)
    # Reuse an actual old signature witness, with the V7-permitted suffix. The
    # DER and key remain valid, but the reached V7 message is different.
    wrong_sig = sig[:-1] + b'\x01'
    need(not legacy.verify(key, wrong_sig[:-1], good['message']), 'late V7 wrong message genuinely false')
    bad = modern(cases.push(wrong_sig) + cases.push(key))
    siblings = {}
    for label, last in ((GOOD, good['transaction']), (BAD, bad)):
        cut = {'profile': originals.PROFILE, 'revision': wire.SOURCE, 'activation': '600',
               'maxSubsidy': '1250000000', 'parentId': src[602][4:36].hex(),
               'parent': '601', 'height': str(HEIGHT)}
        candidate, roots = suffix.block_candidate(src[602][:1487], [*block, funding, *old_transactions, last],
                                                  originals.HISTORY[602], BRANCH, cut)
        siblings[label] = (candidate, roots)
    return siblings, {'scope': 'public fixture keys; mining is not admission',
                      'originals': {str(h): digest(raw) for h, raw in src.items()},
                      'unchangedTransactions': list(map(digest, block)),
                      'old': witnesses, 'v7': {'previous': previous, 'key': key.hex(),
                       'message': good['message'].hex(), 'trueOperand': good['signature'].hex(),
                       'falseOperand': wrong_sig.hex()}, 'parentHistoryRoot': originals.HISTORY[602]}


def valid(candidate, raw):
    same((raw[:108], raw[1487:]), (candidate[:108], candidate[1487:]), 'mined source and commitments')
    need(headers.verify(raw[:1487], 200, 9), 'test fixture Equihash')
    bits = int.from_bytes(raw[104:108], 'little')
    target = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
    need(int.from_bytes(sha256(sha256(raw[:1487]).digest()).digest(), 'little') <= target, 'test fixture target')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ('originals', 'output', 'miner', 'miner-source'):
        p.add_argument('--' + arg, type=lambda s: Path(s).resolve(), required=True)
    p.add_argument('--workers', type=int, default=2)
    a = p.parse_args()
    same({f: identity(a.miner_source / f) for f in MINER_SOURCE},
         {f: identity(Path(__file__).parent / 'nu8_suffix_miner' / f) for f in MINER_SOURCE}, 'retained miner source bytes')
    from nu8_local_recovery_run import binary, copy
    exe = binary(a.miner)
    items, construction = templates(a.originals)
    a.output.mkdir(parents=True)
    for source in MINER_SOURCE:
        copy(a.miner_source / source, a.output / 'miner-source' / source)
    emit(a.output / 'construction.json', construction | {'miner': exe, 'workers': a.workers,
         'minerSource': {f: identity(a.miner_source / f) for f in MINER_SOURCE}})

    def mine(item):
        name, (candidate, roots) = item
        command = [str(a.miner), candidate[:140].hex(), str(a.workers)]
        (a.output / (name + '.candidate')).write_bytes(candidate)
        proc = subprocess.run(command, capture_output=True, timeout=600)
        (a.output / (name + '.stdout')).write_bytes(proc.stdout)
        (a.output / (name + '.stderr')).write_bytes(proc.stderr)
        emit(a.output / (name + '.mining.json'), {'argv': command, 'exit': proc.returncode, 'roots': roots})
        same(proc.returncode, 0, name + ': miner exit')
        raw = bytes.fromhex(proc.stdout.decode().strip()) + candidate[1487:]
        valid(candidate, raw)
        (a.output / (name + '.raw')).write_bytes(raw)
        print(name, digest(raw), flush=True)

    # Bound total worker count; reserve the other cores for the current builds.
    for item in items.items():
        mine(item)
    same(binary(a.miner), exe, 'miner unchanged during execution')


if __name__ == '__main__':
    main()
