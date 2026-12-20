"""Role and envelope checks for the fixed configured Script campaigns.

The worker supplies tree and shielded context. Its *entire* job must pass
unchanged through the request, reply and finalize frames. Only Script gets
an independent count and ordered-coin interpretation here.
"""
from historical_capture import require
from historical_v5_bytes import _strict_equal
from ironwood_recovery_reference import check_receipts as check_ironwood
from script_sigops_exchange import SCHEMA
from sapling_recovery_transport import expected_recovery


EMPTY = dict(merkleRoot='', mutated=False, sproutRoot='', sproutFrontier='', saplingRoot='', saplingFrontier='',
             anchorTrace=[], history=None, recoveredOutputs=[], proofs=0, spendSignatures=0, bindingSignatures=0)


def roles(block, height, activations):
    yield 0, 0, 0
    if height == 0:
        return
    for i, tx in enumerate(block['transactions']):
        yield 1, i, 0
        if tx['joinSplits']:
            yield 2, i, 0
            for j in range(len(tx['joinSplits'])):
                yield 5 if height >= activations['sapling'] else 3, i, j
        sapling = tx['saplingSpends'] or tx['saplingCommitments']
        if sapling:
            yield 6, i, 0
        if tx['orchard'] is not None:
            yield 11, i, 0
        if tx['ironwood'] is not None:
            yield 15, i, 0
        if not i:
            if sapling and height >= activations['heartwood']:
                yield 10, i, 0
            if tx['orchard'] is not None:
                yield 14, i, 0
            if tx['ironwood'] is not None:
                yield 17, i, 0
    if any(tx['joinSplits'] for tx in block['transactions']):
        yield 8, 0, 0
    yield 4, 0, 0
    if height >= activations['sapling']:
        yield 7, 0, 0
    if height >= activations['nu5']:
        yield 12, 0, 0
        if 'nu6_3' in activations and height >= activations['nu6_3']:
            yield 16, 0, 0
        yield 13, 0, 0
    if height >= activations['heartwood']:
        yield 9, 0, 0


def projection(reply, original):
    require(reply.get('outcome') == 'ok' and set(reply) == {'outcome', 'schemaVersion', 'block'},
            'native projection did not succeed')
    block = reply['block']
    _strict_equal([block['hash'], block['parentHash'], block['rawSha256'], block['rawSize']],
                  [original.block_hash, original.parent_hash, original.raw_sha256, len(original.raw)],
                  'projection source')
    for i, (tx, raw) in enumerate(zip(block['transactions'], original.transactions, strict=True)):
        _strict_equal([tx['hash'], tx['rawSize'], tx['overwintered'], tx['version']],
                      [raw.txid, raw.interval[1] - raw.interval[0], bool(raw.version_word >> 31), raw.version],
                      f'projected transaction {i}')
        _strict_equal([[x['prevHash'], x['index']] for x in tx['inputs']], [list(p) for p in raw.inputs],
                      f'projected outpoints {i}')
        _strict_equal(tx['outputs'], [dict(value=v, scriptPubKey=s.hex()) for v, s in raw.outputs],
                      f'projected outputs {i}')
    return block


def context(profile, height, block):
    return dict(height=height, parentHash=block['parentHash'], blockHash=block['hash'],
                rawSha256=block['rawSha256'], profileSha256=profile)


def uint(n, width):
    return type(n) is int and 0 <= n < 1 << width


def encoded(value, size=None):
    return (isinstance(value, str) and value and (size is None or len(value) == 2 * size)
            and bytes.fromhex(value).hex() == value)


def check_history_shape(history):
    require(set(history) == {'branchId', 'leafCount', 'nodeCount', 'root', 'peaks'}
            and uint(history['branchId'], 32) and uint(history['leafCount'], 64)
            and uint(history['nodeCount'], 64) and encoded(history['root'], 32)
            and isinstance(history['peaks'], list)
            and all(set(p) == {'index', 'entry'} and uint(p['index'], 64) and encoded(p['entry'])
                    for p in history['peaks']), 'malformed history context')


def check_jobs(jobs, block, height, profile, activations, trace):
    require(isinstance(jobs, list) and jobs, 'missing worker job batch')
    base = context(profile, height, block)
    expected = list(roles(block, height, activations))
    require(len(jobs) == len(expected), f'H{height}: incomplete worker job schedule')
    for job, (kind, i, j) in zip(jobs, expected, strict=True):
        previous = []
        tx = block['transactions'][i]
        if kind in (1, 11, 15) or (kind == 6 and tx['version'] >= 5):
            previous = [dict(value=c.output[0], scriptPubKey=c.output[1].hex()) for c in trace.contexts[height, i]]
        fields = dict(**base, kind=kind, txIndex=i, joinSplitIndex=j, previousOutputs=previous,
                      sproutFrontier='', saplingFrontier='', sproutAnchorTrees=[], history=None)
        if kind in (4, 8):
            fields['sproutFrontier'] = job['sproutFrontier']
        if kind == 8:
            fields['sproutAnchorTrees'] = job['sproutAnchorTrees']
        if kind in (7, 9):
            fields['saplingFrontier'] = job['saplingFrontier']
        if kind in (9, 13):
            if job['history'] is not None:
                check_history_shape(job['history'])
            fields['history'] = job['history']
        if kind == 12 or (kind == 9 and height >= activations['nu5']):
            fields['orchardFrontier'] = job['orchardFrontier']
        if kind == 16 or (kind == 9 and 'nu6_3' in activations and height >= activations['nu6_3']):
            fields['ironwoodFrontier'] = job['ironwoodFrontier']
        _strict_equal(job, fields, f'H{height}: worker job context {kind}/{i}/{j}')


def check_receipt(receipt, job, block, failed, raw):
    kind = job['kind']
    tx = block['transactions'][job['txIndex']]
    require(receipt.get('ok') is (not failed) and receipt.get('code') == ('script' if failed else 'ok'),
            f"H{job['height']}: wrong verification status for job {kind}/{job['txIndex']}")
    n = receipt['sigops']
    require(uint(n, 32) and (n == 0 or (kind in (0, 1) and not failed)),
            'invalid receipt count or role')
    shape = dict(**EMPTY, job=job, ok=not failed, code='script' if failed else 'ok', sigops=n)
    if kind == 0:
        shape['merkleRoot'] = block['merkleRoot']
    elif kind in (3, 5):
        shape['proofs'] = 1
    elif kind == 6:
        spends = len(tx['saplingSpends'])
        shape.update(proofs=spends + len(tx['saplingCommitments']), spendSignatures=spends, bindingSignatures=1)
        if tx['version'] >= 5:
            auth = receipt['saplingAuthorization']
            require(set(auth) == {'source', 'format', 'balance', 'anchor', 'sighash', 'bindingKey', 'bindingSignature',
                                  'spends', 'outputs', 'spendKeySha256', 'outputKeySha256', 'queued', 'validated'}
                    and auth['source'] == 'sapling-batch-validator' and auth['format'] == tx['version']
                    and auth['queued'] is True and auth['validated'] is True
                    and isinstance(auth['spends'], list) and len(auth['spends']) == spends
                    and isinstance(auth['outputs'], list) and len(auth['outputs']) == len(tx['saplingCommitments']),
                    'foreign Sapling authorization')
            shape['saplingAuthorization'] = auth
    elif kind in (11, 15):
        pool = 'orchard' if kind == 11 else 'ironwood'
        auth = receipt['actionAuthorization']
        require(set(auth) == {'source', 'pool', 'format', 'revision', 'flags', 'balance', 'anchor', 'sighash',
                              'proof', 'bindingKey', 'bindingSignature', 'actions'} and auth['pool'] == pool
                and auth['source'] == 'zebra-halo2-item-input' and isinstance(auth['actions'], list)
                and len(auth['actions']) == len(tx[pool]['actions']), 'foreign authorization')
        shape.update(proofs=1, spendSignatures=len(tx[pool]['actions']), bindingSignatures=1, actionAuthorization=auth)
    elif kind in (4, 7, 12, 16):
        pool = {4: 'sprout', 7: 'sapling', 12: 'orchard', 16: 'ironwood'}[kind]
        for suffix in ('Root', 'Frontier'):
            value = receipt[pool + suffix]
            require(encoded(value, 32 if suffix == 'Root' else None), 'malformed tree receipt')
            shape[pool + suffix] = value
    elif kind == 8:
        _strict_equal([[r['txIndex'], r['joinSplitIndex']] for r in receipt['anchorTrace']],
                      [[i, j] for i, t in enumerate(block['transactions']) for j in range(len(t['joinSplits']))],
                      'anchor trace occurrences')
        for r in receipt['anchorTrace']:
            require(set(r) == {'txIndex', 'joinSplitIndex', 'inputRoot', 'inputFrontier', 'outputRoot', 'outputFrontier'}
                    and all(encoded(r[p + 'Root'], 32) and encoded(r[p + 'Frontier']) for p in ('input', 'output')),
                    'malformed anchor trace')
        shape['anchorTrace'] = receipt['anchorTrace']
    elif kind == 9:
        check_history_shape(receipt['history'])
        shape['history'] = receipt['history']
    elif kind in (10, 14, 17):
        recovered = receipt['recoveredOutputs']
        count = len(tx['saplingCommitments'] if kind == 10 else tx['orchard' if kind == 14 else 'ironwood']['actions'])
        _strict_equal([row['outputIndex'] for row in recovered], list(range(count)), 'coinbase recovery')
        require(all(set(r) == {'outputIndex', 'recipient', 'value', 'plaintextVersion'}
                    and uint(r['plaintextVersion'], 32) and uint(r['value'], 64 if kind == 10 else 63)
                    and encoded(r['recipient']) for r in recovered), 'malformed recovered output')
        shape['recoveredOutputs'] = recovered
        if kind == 10 and tx['version'] in (5, 6):
            require(job['txIndex'] == 0, 'Sapling recovery is not the head transaction')
            traces, records = expected_recovery(raw)
            _strict_equal(recovered, records, 'Sapling recovery source projection')
            _strict_equal(receipt['saplingRecovery'], traces, 'Sapling recovery source trace')
            shape['saplingRecovery'] = receipt['saplingRecovery']
        if kind == 17:
            # H420 is in the NU7 Script prefix. Authenticate its complete trace
            # against the original before admitting the extra receipt field.
            check_ironwood(raw, job['height'], [receipt])
            shape['ironwoodRecovery'] = receipt['ironwoodRecovery']
    elif kind == 13:
        shape['blockCommitment'] = block['commitment']
    _strict_equal(receipt, shape, f"H{job['height']}: receipt shape or job echo {kind}/{job['txIndex']}")


def execute(provider, worker, jobs, block, height, manifest, activations, trace, *, invalid=False):
    check_jobs(jobs, block, height, manifest['profileSha256'], activations, trace)
    result, _ = provider.call({**SCHEMA, 'command': 'execute', 'jobs': jobs})
    receipts = result.get('receipts')
    require(set(result) == {'schemaVersion', 'outcome', 'receipts'} and result['outcome'] == 'ok'
            and isinstance(receipts, list), 'native execute did not succeed')
    # The invalid control stops on the first failure: tx 1, not the coinbase.
    expected = jobs[:3] if invalid else jobs
    if invalid:
        require([(j['kind'], j['txIndex']) for j in expected] == [(0, 0), (1, 0), (1, 1)],
                'invalid authorization targeted a different job')
    require(len(receipts) == len(expected), 'wrong receipt batch cardinality')
    for i, (receipt, job) in enumerate(zip(receipts, expected, strict=True)):
        check_receipt(receipt, job, block, invalid and i == len(expected) - 1, trace.blocks[height].raw)
    provider.jobs_submitted += len(jobs)
    provider.receipts_observed += len(receipts)
    # Worker accounting covers its emitted plans and consumed finalizations.
    # Genesis has an external header job, not a worker prepare.
    if height:
        worker.jobs_submitted += len(jobs)
        worker.receipts_observed += len(receipts)
    return receipts
