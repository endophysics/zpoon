"""Deterministic same-block historical Script failure candidates.

The original fast blocks and consensus profile are caller supplied; no VM
observation participates in constructing the transactions or mining the block.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
from pathlib import Path
import shutil

from historical_capture import records, require
from historical_v5_bytes import _strict_equal as equal
from observations import sha256
from script_sigops_exchange import Exchanges, SCHEMA, wire
from script_vm_history import Replay
import historical_script_history as history
import historical_script_history_builder as builder
import historical_script_reference as signing
import script_vm_native as crypto
from utxo_provenance_reference import read_original, replay_original

ROOT = Path(__file__).resolve().parents[1]
HEIGHTS = {1: 103, 2: 103, 3: 106, 4: 113}
ORIGINAL_FRAMES_SHA256 = 'e3926de443ca5fafb9a1da8a430b635e3acd09a266039434451a1d25bae88cf1'


def _lock(secret):
    return b'\x76\xa9\x14' + crypto._hash160(signing.pub(secret)) + b'\x88\xac'


def _transaction(version, points, scripts, outputs):
    fmt = {1: 'v1', 2: 'v2', 3: 'v3', 4: 'v4'}[version]
    raw = signing.le(signing.WORDS[fmt])
    if version >= 3:
        raw += signing.le(0x03c48270 if version == 3 else 0x892f2085)
    raw += signing.compact(len(points))
    raw += b''.join(builder._input(point, script) for point, script in zip(points, scripts, strict=True))
    raw += signing.compact(len(outputs)) + b''.join(builder._output(value, lock) for value, lock in outputs)
    raw += bytes(4)
    if version >= 3:
        raw += bytes(4)
    if version == 4:
        raw += bytes(8) + b'\x00\x00'
    if version >= 2:
        raw += b'\x00'
    return raw


def _signed(version, points, previous, outputs, secrets, branch, *, bad=False):
    fmt = {1: 'v1', 2: 'v2', 3: 'v3', 4: 'v4'}[version]
    unsigned = _transaction(version, points, [b''] * len(points), outputs)
    scripts = []
    for i, ((value, lock), secret) in enumerate(zip(previous, secrets, strict=True)):
        require(lock == _lock(secret), 'fixture key mismatch')
        _, digest, error = signing.raw_digest(fmt, unsigned, i, lock, value, 1, branch)
        require(error is None, 'fixture signing failed')
        message = bytes.fromhex(digest)
        signed_message = hashlib.sha256(message).digest() if bad and i == 1 else message
        signature = signing.sign(signed_message, secret, 1)
        require(signing.verify(message, signature, signing.pub(secret)) == (not bad or i != 1),
                'wrong ECDSA fixture result')
        scripts.append(signing.push(signature) + signing.push(signing.pub(secret)))
    return _transaction(version, points, scripts, outputs)


def build(blocks, consensus, version, bad):
    """Return the mined sibling at HEIGHTS[version], derived from original bytes."""
    require(version in HEIGHTS and isinstance(bad, bool), 'invalid candidate selector')
    h = HEIGHTS[version]
    require(len(blocks) > h, 'original history missing candidate height')
    prefix = replay_original(blocks[:h], genesis=bytes.fromhex(consensus['genesis']['rawHex']),
                             maturity=consensus['subsidy']['coinbaseMaturity'],
                             max_money=consensus['subsidy']['maxMoney'])
    coin, = [c for c in prefix.boundary(h - 1) if c.origin == (101, 1, 1, 0)]
    key = builder._fixture_key()
    require(coin.output[1] == _lock(key), 'original funding key mismatch')
    original = read_original(blocks[h])
    require(original.parent_hash == prefix.blocks[-1].block_hash and len(original.transactions) == 1,
            'candidate height is not the selected coinbase-only block')
    branch = history.branch(consensus['activations'], h)
    values = [coin.output[0] // 3] * 2
    values.append(coin.output[0] - sum(values))
    secrets = (11, 12, 13)
    outputs = [(value, _lock(secret)) for value, secret in zip(values, secrets, strict=True)]
    fund = _signed(version, [coin.point], [coin.output], outputs, [key], branch)
    fundid = signing.sha256d(fund)[::-1].hex()
    spend = _signed(version, [(fundid, i) for i in range(3)], outputs,
                    [(sum(values), _lock(14))], secrets, branch, bad=bad)
    coinbase = original.raw[slice(*original.transactions[0].interval)]
    txs = [coinbase, fund, spend]
    header = original.raw[:36] + builder._merkle(txs) + original.raw[68:108]
    raw = builder.mine(header, signing.compact(len(txs)) + b''.join(txs))
    trace = replay_original([*blocks[:h], raw], genesis=blocks[0],
                            maturity=consensus['subsidy']['coinbaseMaturity'],
                            max_money=consensus['subsidy']['maxMoney'])
    require([c.origin for c in trace.contexts[h, 2]] == [(h, 1, 1, i) for i in range(3)],
            'same-block funding provenance differs')
    return raw


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _inventory():
    data = json.loads((ROOT / 'tests/historical_script_candidates.json').read_bytes())
    equal({k: data[k] for k in ('origin', 'transactionIndex', 'hashType', 'expected')},
          dict(origin=[101, 1, 1, 0], transactionIndex=2, hashType=1,
               expected=dict(nativeNegative='native_invalid', isolatedNegative='script-false',
                             successfulInputs=[0], failingInput=1, unreachedInputs=[2], healthy='accepted')),
          'frozen Script stages')
    equal({v: case['height'] for v, case in data['cases'].items()},
          {str(v): h for v, h in HEIGHTS.items()}, 'frozen occurrences')
    return data


def _load(folder):
    folder = Path(folder)
    manifest_bytes = (folder / 'manifest.json').read_bytes()
    require(_sha(manifest_bytes) == _inventory()['fastManifestSha256'], 'foreign original manifest')
    manifest = json.loads(manifest_bytes)
    index_bytes = (folder / 'prefix.index.jsonl').read_bytes()
    require(_sha(index_bytes) == manifest['indexSha256'], 'foreign original index')
    profile_bytes = (folder / 'profile.json').read_bytes()
    require(_sha(profile_bytes) == manifest['profileSha256'], 'foreign original profile')
    index = [json.loads(line) for line in index_bytes.splitlines()]
    require([r['height'] for r in index] == list(range(len(index))) and len(index) > max(HEIGHTS.values()),
            'incomplete original index')
    sources = records((folder / 'blocks.jsonl').read_bytes())
    equal([r['height'] for r in sources], list(range(max(HEIGHTS.values())+1)), 'original heights')
    blocks = [bytes.fromhex(r['sourceHex']) for r in sources]
    require(all(_sha(raw) == index[h]['rawSha256'] for h, raw in enumerate(blocks)),
            'foreign original block bytes')
    profile = json.loads(profile_bytes)
    consensus = profile['consensus']
    require(blocks[0] == bytes.fromhex(consensus['genesis']['rawHex']), 'foreign genesis')
    return manifest, index, blocks, profile


def _candidate_check(raw, version, bad):
    case = _inventory()['cases'][str(version)]
    frozen = case['negative' if bad else 'positive']
    block = read_original(raw)
    require(_sha(raw) == frozen['sha256'] and block.block_hash == frozen['blockHash'] and
            block.parent_hash == case['parent'] and len(block.transactions) == 3 and
            block.transactions[1].txid == case['fundingTxid'] and
            block.transactions[2].txid == frozen['spendTxid'], 'foreign frozen candidate')


def _reference(trace, consensus, version, bad):
    import mixed_block_reference as mixed
    import script_vm_reference as vm

    h = HEIGHTS[version]
    tx = trace.blocks[h].transactions[2]
    raw = trace.blocks[h].raw[slice(*tx.interval)]
    fmt, end, decoded, _ = mixed._parse_old(raw, 0, len(raw))
    require(end == len(raw) and fmt == {1: 'v1', 2: 'effective-v2', 3: 'v3', 4: 'v4'}[version],
            'candidate transaction format mismatch')
    require(len(tx.inputs) == 3 and len(set(tx.inputs)) == 3, 'wrong spend input inventory')
    fmt = 'v2' if fmt == 'effective-v2' else fmt
    branch = history.branch(consensus['activations'], h)
    observed = []
    for i, coin in enumerate(trace.contexts[h, 2]):
        messages = []
        def trial(site, signature, key):
            require(signature[-1] == 1, 'candidate uses a non-ALL hash type')
            preimage, digest, error = signing.raw_digest(fmt, raw, i, bytes.fromhex(site['program']),
                                                        coin.output[0], signature[-1], branch)
            require(error is None, 'reference signing context refused')
            result = signing.verify(bytes.fromhex(digest), signature, key)
            messages.append(dict(inputIndex=i, program=site['program'], hashType=signature[-1],
                                 preimage=preimage, digest=digest, result=result))
            return dict(digest=digest, result=result)
        source = decoded['inputs'][i]
        result = vm.expected(dict(id=str(i), unlock=source['scriptSig'], lock=coin.output[1].hex(),
                                  inputIndex=i, outputCount=len(decoded['outputs']), lockTime=decoded['lockTime'],
                                  sequence=source['sequence'], results=[]), historical_trial=trial)
        wanted = not (bad and i == 1)
        require(result['status'] == ('ok' if wanted else 'falseTop') and len(messages) == 1 and
                messages[0]['result'] is wanted, 'reference input verdict or signing demand mismatch')
        observed.append(dict(inputIndex=i, status=result['status'], events=result['events'], messages=messages,
                             previousOutput=coin.record(), origin=list(coin.origin)))
    # Evaluate input 2 separately even on the negative: it is valid but must
    # not appear among the reached inputs or provider requests.
    equal([r['inputIndex'] for r in observed], [0, 1, 2], 'reference input inventory')
    return dict(version=version, height=h, negative=bad, transactionIndex=2, branch=branch,
                inputs=observed[:2] if bad else observed, unreached=observed[2:] if bad else [])


def _schedule(folder, paths, io):
    from historical_script_history_runner import _check_jobs, _execute, _project, _provider_args
    from script_sigops_route import source_counts, source_request
    from script_sigops_jobs import check_receipt

    manifest, index, blocks, profile = _load(folder)
    consensus = profile['consensus']
    original = replay_original(blocks, genesis=blocks[0], maturity=consensus['subsidy']['coinbaseMaturity'],
                               max_money=consensus['subsidy']['maxMoney'])
    require(all(block.block_hash == row['blockHash'] for block, row in zip(original.blocks, index, strict=False)),
            'original block identities differ from index')
    candidates, references = {}, []
    for version, h in HEIGHTS.items():
        for bad in (False, True):
            raw = build(blocks, consensus, version, bad)
            _candidate_check(raw, version, bad)
            candidates[version, bad] = raw
            trace = replay_original([*blocks[:h], raw], genesis=blocks[0],
                                    maturity=consensus['subsidy']['coinbaseMaturity'],
                                    max_money=consensus['subsidy']['maxMoney'])
            references.append(_reference(trace, consensus, version, bad))
        import mixed_block_reference as mixed
        decoded = []
        for bad in (False, True):
            block = read_original(candidates[version, bad])
            tx = block.transactions[2]
            _, end, item, _ = mixed._parse_old(block.raw[slice(*tx.interval)], 0, tx.interval[1]-tx.interval[0])
            require(end == tx.interval[1]-tx.interval[0], 'spend framing differs')
            decoded.append(item)
        positive, negative = decoded
        require(positive['inputs'][1]['scriptSig'] != negative['inputs'][1]['scriptSig'],
                'negative signature did not change')
        negative['inputs'][1]['scriptSig'] = positive['inputs'][1]['scriptSig']
        negative['rawSize'] = positive['rawSize']
        equal(negative, positive, 'candidate changed fields beyond the second unlocking script')
    io.artifact('reference.jsonl', b''.join(map(wire, references)))

    env = {**os.environ, 'ZPOON_HISTORY_BLAKE2B': paths['blake']}
    profile_path = io.out / 'profile.json'
    providers = lambda name: _provider_args(paths[name], profile_path, paths['params'], paths['env'])
    with (io.session('legacy', providers('legacy')) as legacy,
          io.session('modern', providers('modern')) as modern,
          io.session('prefix-worker', [paths['worker']], env=env) as worker):
        for provider in (legacy, modern):
            hello, _ = provider.call(dict(**SCHEMA, command='hello'))
            require(hello.get('outcome') == 'ok' and hello.get('profileSha256') == manifest['profileSha256'],
                    'foreign native provider')
        genesis = _project(legacy, blocks[0], original.blocks[0])
        job = dict(kind=0, height=0, parentHash=genesis['parentHash'], blockHash=index[0]['blockHash'],
                   rawSha256=index[0]['rawSha256'], profileSha256=manifest['profileSha256'], txIndex=0,
                   joinSplitIndex=0, previousOutputs=[], sproutFrontier='', saplingFrontier='',
                   sproutAnchorTrees=[], history=None)
        receipts = _execute(legacy, worker, [job], genesis, original, manifest)
        init = dict(**SCHEMA, command='initialize', profileId=manifest['profileId'],
                    profileSha256=manifest['profileSha256'], consensus=consensus,
                    zebraCompatible=profile['network']['zebraCompatible'], block=genesis, receipt=receipts[0])
        initial, _ = worker.call(init)
        require(initial.get('outcome') == 'initialized' and initial.get('height') == 0,
                'genesis initialization failed')
        io.artifact('initialize.jsonl', wire(init))
        prefix, projections = [], []
        for h in range(1, max(HEIGHTS.values())):
            provider = legacy if h < consensus['activations']['sapling'] else modern
            block = _project(provider, blocks[h], original.blocks[h])
            plan, _ = worker.call(dict(**SCHEMA, command='prepare', block=block, receivedAt=manifest['receivedAt']))
            require(plan.get('outcome') == 'prepared', f'original H{h} not prepared')
            receipts = _execute(provider, worker, plan['jobs'], block, original, manifest,
                                anchor_provider=modern if provider is legacy else None)
            final = dict(**SCHEMA, command='finalize', receipts=receipts)
            result, _ = worker.call(final)
            require(result.get('outcome') == 'accepted' and result.get('blockHash') == index[h]['blockHash'],
                    f'original H{h} not accepted')
            projections.append(block)
            prefix.append(dict(request=source_request(f'original-{h}', h, blocks[h]),
                               receivedAt=manifest['receivedAt'], finalize=final))
        original_frames = (folder / 'original-history.input.jsonl').read_bytes()
        require(_sha(original_frames) == ORIGINAL_FRAMES_SHA256, 'foreign original frame evidence')
        equal(prefix[:110], records(original_frames), 'original fast frames through H110')
        all_frames = {}
        for version, h in HEIGHTS.items():
            provider = legacy if h < consensus['activations']['sapling'] else modern
            with io.session(f'worker-v{version}', [paths['worker']], env=env) as fork:
                equal(fork.call(init)[0], initial, 'fork initialization')
                for i in range(h - 1):
                    plan, _ = fork.call(dict(**SCHEMA, command='prepare', block=projections[i],
                                             receivedAt=manifest['receivedAt']))
                    final = prefix[i]['finalize']
                    require(plan.get('outcome') == 'prepared' and
                            plan['jobs'] == [r['job'] for r in final['receipts']], 'fork prefix job mismatch')
                    fork.jobs_submitted += len(plan['jobs'])
                    fork.receipts_observed += len(final['receipts'])
                    answer, _ = fork.call(final)
                    require(answer.get('outcome') == 'accepted' and answer.get('height') == i + 1,
                            'fork prefix rejected')
                selected = []
                for bad in (True, False):
                    raw = candidates[version, bad]
                    trace = replay_original([*blocks[:h], raw], genesis=blocks[0],
                                            maturity=consensus['subsidy']['coinbaseMaturity'],
                                            max_money=consensus['subsidy']['maxMoney'])
                    block = _project(provider, raw, trace.blocks[h])
                    plan, _ = fork.call(dict(**SCHEMA, command='prepare', block=block,
                                             receivedAt=manifest['receivedAt']))
                    require(plan.get('outcome') == 'prepared', f'V{version} candidate not prepared')
                    jobs = plan['jobs']
                    receipts = _execute(provider, fork, jobs, block, trace, manifest, invalid=bad,
                                        anchor_provider=modern if provider is legacy else None)
                    for i, (receipt, job) in enumerate(zip(receipts, jobs, strict=False)):
                        check_receipt(receipt, job, block, bad and i == len(receipts)-1, raw)
                    final = dict(**SCHEMA, command='finalize', receipts=receipts)
                    result, _ = fork.call(final)
                    if bad:
                        require(result.get('outcome') == 'rejected' and result.get('stage') == 'finalize' and
                                result.get('reasonCode') == 'native_invalid', 'negative was not natively rejected')
                        stop = len(receipts)
                        tail = []
                        pos = stop
                        while pos < len(jobs):
                            current = modern if provider is legacy and jobs[pos]['kind'] == 8 else provider
                            end = pos + 1
                            while end < len(jobs) and (modern if provider is legacy and jobs[end]['kind'] == 8
                                                       else provider) is current:
                                end += 1
                            response, _ = current.call(dict(**SCHEMA, command='execute', jobs=jobs[pos:end]))
                            batch = response.get('receipts')
                            require(response.get('outcome') == 'ok' and len(batch) == end-pos,
                                    'remaining genuine native jobs failed')
                            for receipt, job in zip(batch, jobs[pos:end], strict=True):
                                check_receipt(receipt, job, block, False, raw)
                            current.jobs_submitted += end-pos
                            current.receipts_observed += len(batch)
                            tail.extend(batch)
                            pos = end
                        injected = dict(receipts[-1], ok=True, code='ok', sigops=0)
                        isolated = [*receipts[:-1], injected, *tail]
                        _check_jobs(jobs, block, h, manifest, trace)
                        source_counts(trace, h, isolated, block)
                        selected.append((raw, final, dict(**SCHEMA, command='finalize', receipts=isolated)))
                    else:
                        require(result.get('outcome') == 'accepted' and result.get('blockHash') == block['hash'],
                                'healthy continuation failed')
                        selected.append((raw, final))
                negative, positive = selected
                def frame(label, number, raw, final):
                    return dict(request=source_request(label, number, raw), receivedAt=manifest['receivedAt'],
                                finalize=final)
                all_frames[str(version)] = [
                    frame(f'v{version}-honest-native', h, negative[0], negative[1]),
                    frame(f'v{version}-checked-isolation', h+1, negative[0], negative[2]),
                    frame(f'v{version}-healthy', h+2, positive[0], positive[1])]
    io.artifact('frames.jsonl', wire(dict(prefix=prefix, cases=all_frames)))


def verify(folder):
    folder = Path(folder).resolve(strict=True)
    metadata, = records((folder / 'capture.json').read_bytes())
    original = Path(metadata['output'])
    def resolve(path):
        require(Path(path).parent == original, 'foreign capture path')
        return folder / Path(path).name
    io = Replay(ROOT, original, metadata, resolve)
    _schedule(folder, metadata['paths'], io)
    equal(io.sessions, metadata['sessions'], 'native launch inventory')
    return {'verified': True, 'versions': list(HEIGHTS), 'scope': 'native/worker recorded exchanges'}


def run(args):
    folder = args.output.resolve()
    folder.mkdir(parents=True, exist_ok=False)
    corpus = args.corpus.resolve(strict=True)
    shutil.copyfile(corpus / 'manifest.json', folder / 'manifest.json')
    shutil.copyfile(corpus / 'prefix.index.jsonl', folder / 'prefix.index.jsonl')
    shutil.copyfile(args.profile, folder / 'profile.json')
    shutil.copyfile(args.original_input, folder / 'original-history.input.jsonl')
    index = records((folder / 'prefix.index.jsonl').read_bytes())
    with (folder / 'blocks.jsonl').open('xb') as stream:
        for h in range(max(HEIGHTS.values()) + 1):
            stream.write(wire(dict(height=h, sourceHex=(corpus / index[h]['path']).read_bytes().hex())))
    paths = {name: str(getattr(args, name).resolve(strict=True))
             for name in ('worker', 'legacy', 'modern', 'blake', 'params', 'env')}
    identities = {name: sha256(Path(paths[name])) for name in ('worker', 'legacy', 'modern', 'blake', 'env')}
    io = Exchanges(ROOT, folder)
    _schedule(folder, paths, io)
    io.artifact('capture.json', wire(dict(output=str(folder), paths=paths, sha256=identities,
                                          architecture=platform.machine(), sessions=io.sessions)))
    return verify(folder)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='command', required=True)
    capture = sub.add_parser('run')
    for name in ('output', 'corpus', 'profile', 'worker', 'legacy', 'modern', 'blake', 'params', 'env'):
        capture.add_argument('--' + name, type=Path, required=True)
    capture.add_argument('--original-input', type=Path, required=True)
    check = sub.add_parser('check')
    check.add_argument('folder', type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args) if args.command == 'run' else verify(args.folder), sort_keys=True))


if __name__ == '__main__':
    main()
