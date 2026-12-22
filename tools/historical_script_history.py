"""Recover exact old-format Script executions from genesis-derived histories.

This independent Python trace is not a block-acceptance or shielded-proof
oracle. The native source oracle and the checked history must separately
accept the same block occurrence. JSON rows can also be fed to the pinned
zcashd component observer.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from historical_capture import require
import historical_script_reference as signing
import mixed_block_reference as mixed
import script_vm_native as modern
import script_vm_reference as vm
from utxo_provenance_reference import replay_original

MANIFESTS = {
    'fast': 'b8640ab79e8eee66c13a7757c24e8e08c1cab88ab7e4f4902654e1918f5f3fe9',
    'nu5': 'eeaf2e52efd63d350689225b5a302b4d5b357f82b99b70f22390b907e26ae9fd',
    'nu7': 'a77127703ae86b6938835893967de62a5ea9058ca84bb77cc5a4e8c7f16e5842',
}
# Pinned independently of whatever transactions a reader happens to find.
OCCURRENCES = {
    'fast': ((101, 1, 'effective-v2', '341ec663cbb8700fd9734aa99c0c2a526636908f6d987da6f881e2a0e3c46c7e'),
             (105, 1, 'v3', '2a072793e0bce76c6601a5c84b7c9ac2e61b7426a82bd341454fdb410ac947af'),
             (110, 2, 'v4', '731dbf5986b8fd68aa011a6cac96580382c3090fa64d6dc29b816d3a7f0b86c3')),
    'nu5': ((34, 2, 'v4', 'b422bd845756e0f49d4f22a9dcc0bb63f31aca88c71e5bfd0a61dacf9dd8ee7e'),),
    'nu7': ((110, 2, 'v4', '59eeb6ff08b87373eb53f25668ace411f23f441c1d621fc5cbf67c90ef67d72a'),
             (281, 2, 'v4', '8a0ed0f03edb4001e20481e800d323fa5375c8623f2edda6b421bc5871081710'),
             (396, 1, 'v4', 'd8923528bbd9327078e992fe7a4ea09f37fe16c53f9c01bc65bc88eadd0d15dd'),
             (408, 1, 'v4', '16dcb3be248d488e864157c6fa7fa1eff8f5cf2b2c02e9bf0d9df0d42bf95e32'),
             (414, 1, 'v4', '91d47535e4b969a1e7e9276aa1a7088b8d0a8b2e98537a91449f26199f8e4f68'),
             (423, 1, 'v4', 'cf7af41228d2efff8fc4dc67db7580c3344c7974ae9f8516ba0d211a2b25a508')),
}
BRANCHES = modern.BRANCHES


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def branch(activations, height):
    result = 0
    for name, value in BRANCHES:
        start = activations.get(name)
        if start is not None and height >= start:
            result = value
    return result


def load(corpus, profile, name, through):
    corpus, profile = Path(corpus), Path(profile)
    mb = (corpus / 'manifest.json').read_bytes()
    require(sha(mb) == MANIFESTS[name], name + ': foreign manifest')
    manifest = json.loads(mb)
    pb = profile.read_bytes()
    require(sha(pb) == manifest['profileSha256'], name + ': foreign profile')
    ib = (corpus / 'prefix.index.jsonl').read_bytes()
    require(sha(ib) == manifest['indexSha256'], name + ': foreign block index')
    index = [json.loads(line) for line in ib.splitlines()]
    require([x['height'] for x in index] == list(range(len(index))) and through < len(index),
            name + ': missing prefix')
    blocks = [(corpus / row['path']).read_bytes() for row in index[:through+1]]
    require(all(sha(raw) == row['rawSha256'] for raw, row in zip(blocks, index, strict=False)),
            name + ': changed original block')
    consensus = json.loads(pb)['consensus']
    trace = replay_original(blocks, genesis=bytes.fromhex(consensus['genesis']['rawHex']),
                            maturity=consensus['subsidy']['coinbaseMaturity'], max_money=consensus['subsidy']['maxMoney'])
    require(all(block.block_hash == row['blockHash'] for block, row in zip(trace.blocks, index, strict=False)),
            name + ': changed block identity')
    return manifest, index, blocks, consensus, trace


def occurrence(trace, consensus, height, ordinal, *, valid=True, name=None):
    block = trace.blocks[height]
    tx = block.transactions[ordinal]
    require(not tx.coinbase and tx.format in ('v1', 'effective-v2', 'v3', 'v4'), 'not an old spend')
    start, stop = tx.interval
    raw = block.raw[start:stop]
    fmt, end, decoded, _ = mixed._parse_old(raw, 0, len(raw))
    require(fmt == tx.format and end == len(raw), 'transaction source framing mismatch')
    fmt = 'v2' if fmt == 'effective-v2' else fmt
    epoch = branch(consensus['activations'], height)
    inputs, messages = [], []
    for i, coin in enumerate(trace.contexts[height, ordinal]):
        def trial(site, signature, key):
            preimage, digest, error = signing.raw_digest(fmt, raw, i, bytes.fromhex(site['program']),
                                                        coin.output[0], signature[-1], epoch)
            if error == 'missing-single':
                return None
            require(error is None, 'independent signing context refused')
            messages.append(dict(inputIndex=i, program=site['program'], hashType=signature[-1],
                                 preimage=preimage, digest=digest))
            return dict(digest=digest, result=signing.verify(bytes.fromhex(digest), signature, key))
        source = decoded['inputs'][i]
        expected = vm.expected(dict(id=str(i), unlock=source['scriptSig'], lock=coin.output[1].hex(),
                                    inputIndex=i, outputCount=len(decoded['outputs']),
                                    lockTime=decoded['lockTime'], sequence=source['sequence'], results=[]),
                               historical_trial=trial)
        require(expected['status'] == ('ok' if valid or i + 1 < len(tx.inputs) else 'falseTop'),
                f'{name or ordinal}: unexpected independent Script verdict')
        inputs.append(dict(inputIndex=i, events=expected['events'], status=expected['status']))
        if expected['status'] != 'ok':
            break
    return dict(id=name or f'history-{height}-{ordinal}', family='history', case='original', format=fmt,
                raw=raw.hex(), branch=epoch,
                previousOutputs=[dict(value=c.output[0], scriptPubKey=c.output[1].hex())
                                 for c in trace.contexts[height, ordinal]],
                valid=valid, inputs=inputs), messages


def modern_occurrence(trace, consensus, height, ordinal):
    """Independently execute a V5/V6 input using its complete resolved vector."""
    block = trace.blocks[height]
    tx = block.transactions[ordinal]
    require(not tx.coinbase and tx.format in ('v5', 'v6'), 'not a modern spend')
    raw = block.raw[slice(*tx.interval)]
    fmt, end, decoded, _, _, _ = mixed._transaction(raw, 0, len(raw))
    require(fmt == tx.format and end == len(raw), 'modern source framing mismatch')
    previous = [dict(value=c.output[0], scriptPubKey=c.output[1].hex())
                for c in trace.contexts[height, ordinal]]
    inputs = []
    for i, coin in enumerate(trace.contexts[height, ordinal]):
        def trial(site, signature, key):
            tag = signature[-1]
            require(tag in (1, 2, 3, 129, 130, 131), 'noncanonical modern signing tag')
            require(tag & 31 != 3 or i < len(decoded['outputs']), 'missing modern SINGLE output')
            digest = modern._digest(raw, tx.version, tag, previous, i)
            return dict(digest=digest, result=signing.verify(bytes.fromhex(digest), signature, key))
        source = decoded['inputs'][i]
        result = vm.expected(dict(id=str(i), unlock=source['scriptSig'], lock=coin.output[1].hex(),
                                  inputIndex=i, outputCount=len(decoded['outputs']), lockTime=decoded['lockTime'],
                                  sequence=source['sequence'], results=[]), historical_trial=trial)
        require(result['status'] == 'ok', 'modern original Script reference refused')
        inputs.append(dict(inputIndex=i, events=result['events'], status=result['status']))
    return dict(id=f'history-{height}-{ordinal}', family='history', case='original', format=fmt,
                raw=raw.hex(), branch=branch(consensus['activations'], height), previousOutputs=previous,
                valid=True, inputs=inputs)


def selected(corpus, profile, name):
    required = OCCURRENCES[name]
    _, _, _, consensus, trace = load(corpus, profile, name, max(row[0] for row in required))
    rows = []
    for h, i, fmt, txid in required:
        tx = trace.blocks[h].transactions[i]
        require((tx.format, tx.txid) == (fmt, txid), 'selected occurrence changed')
        case, messages = occurrence(trace, consensus, h, i, name=f'{name}-h{h}-tx{i}')
        rows.append(dict(case=case, messages=messages, context=trace.context(h, i)))
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--corpus', type=Path, required=True)
    p.add_argument('--profile', type=Path, required=True)
    p.add_argument('--name', choices=tuple(MANIFESTS), required=True)
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    rows = selected(a.corpus, a.profile, a.name)
    with a.output.open('x') as out:
        json.dump(rows, out, indent=2)
        out.write('\n')


if __name__ == '__main__':
    main()
