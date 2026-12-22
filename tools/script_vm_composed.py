"""Configured H478 sibling campaign. Never send a synthetic receipt to the worker.

The caller authenticates the indexed prefix. Both capture and detached replay
reconstruct the candidates from that prefix, not from observed VM requests.
"""
from copy import deepcopy
from hashlib import blake2b

from historical_capture import require
from historical_v5_bytes import _strict_equal
from mixed_block_reference import evaluate
from script_sigops_exchange import SCHEMA
from script_sigops_jobs import check_jobs, check_receipt, execute, projection
from script_sigops_route import source_counts, source_request
from script_vm_fork import BRANCH, HEIGHT, transactions
import script_vm_native as native
import script_vm_reference as reference
from utxo_provenance_reference import read_original, replay_original

POW = 'fixtures/historical/script-vm-pow.json'
PARENT_ROOT = '99de089b76f6e8e151afd74274d28cc091804f28bcf1034f53afd59f3e54aec1'
VERSIONS = (5, 6)


def _candidate(original, prefix, invalid, solution):
    start, stop = original.transactions[0].interval
    body = b'\x04' + original.raw[start:stop] + b''.join(transactions(prefix, invalid))
    draft = original.raw[:original.header_stop] + body
    roots = evaluate(dict(source_request('sibling', 1, draft), parentHistoryRoot=PARENT_ROOT))
    # Only the mined nonce and Equihash solution are supplied. Native header
    # validation still checks the solution, difficulty and transaction root.
    raw = (draft[:36] + bytes.fromhex(roots['transactionRoot'])[::-1]
           + bytes.fromhex(roots['combinedCommitment'])[::-1] + draft[100:108]
           + bytes.fromhex(solution) + body)
    block = read_original(raw)
    require(block.header_stop == original.header_stop and block.parent_hash == prefix.blocks[-1].block_hash,
            'foreign sibling header')
    return raw


def _invalid(provider, worker, jobs, block, trace, version):
    tx = version - 3
    stop, = [i+1 for i, j in enumerate(jobs) if j['kind'] == 1 and j['txIndex'] == tx]

    def batch(requests, expected, failing):
        reply, _ = provider.call({**SCHEMA, 'command': 'execute', 'jobs': requests})
        receipts = reply['receipts']
        _strict_equal(reply, dict(**SCHEMA, outcome='ok', receipts=receipts), 'native batch')
        provider.jobs_submitted += len(requests)
        provider.receipts_observed += len(receipts)
        for i, (job, receipt) in enumerate(zip(expected, receipts, strict=True)):
            check_receipt(receipt, job, block, failing and i+1 == stop, trace.blocks[-1].raw)
        return receipts

    prefix = batch(jobs, jobs[:stop], True)
    worker.jobs_submitted += len(jobs)
    worker.receipts_observed += len(prefix)
    rejected, _ = worker.call(dict(**SCHEMA, command='finalize', receipts=prefix))
    _strict_equal(rejected, dict(**SCHEMA, outcome='rejected', stage='finalize', reasonCode='native_invalid'),
                  'expected early native failure')
    # Local checker-only seam. Execute the actual remaining native jobs in a
    # second call on the same projection. Replace just the redundant failure;
    # source_counts independently checks the static count of two keys.
    tail = batch(jobs[stop:], jobs[stop:], False)
    synthetic = dict(prefix[-1], ok=True, code='ok', sigops=2)
    return prefix, [*prefix[:-1], synthetic, *tail]


def schedule(provider, worker, manifest, consensus, blocks, solutions, prefix_length):
    def replay(raws):
        return replay_original(raws, genesis=blocks[0], maturity=consensus['subsidy']['coinbaseMaturity'],
                               max_money=consensus['subsidy']['maxMoney'])
    active = consensus['activations']
    prefix = replay(blocks[:HEIGHT])
    original = read_original(blocks[HEIGHT])
    require(set(solutions) == {'valid', '5', '6'}, 'wrong mined sibling inventory')
    frames, scenarios = [], []
    for invalid in (*VERSIONS, None):
        label = f'bad-v{invalid}' if invalid else 'valid'
        raw = _candidate(original, prefix, invalid, solutions[str(invalid or 'valid')])
        trace = replay([*blocks[:HEIGHT], raw])
        projected, _ = provider.call(dict(**SCHEMA, command='project', rawBlock=raw.hex()))
        block = projection(projected, trace.blocks[-1])
        plan, _ = worker.call(dict(**SCHEMA, command='prepare', block=block, receivedAt=manifest['receivedAt']))
        require(plan.get('outcome') == 'prepared', f'{label}: not prepared: {plan.get("reasonCode")}')
        jobs = plan['jobs']
        require([j['history']['root'] for j in jobs if j['kind'] in (9, 13)] == [PARENT_ROOT]*2,
                'wrong parent history commitment')
        if invalid:
            check_jobs(jobs, block, HEIGHT, manifest['profileSha256'], active, trace)
            refused, receipts = _invalid(provider, worker, jobs, block, trace, invalid)
            attempts = [('native', refused), ('vm', receipts), ('earlier-digest', receipts)]
        else:
            receipts = execute(provider, worker, jobs, block, HEIGHT, manifest, active, trace)
            accepted, _ = worker.call(dict(**SCHEMA, command='finalize', receipts=receipts))
            require(accepted.get('outcome') == 'accepted' and accepted['height'] == HEIGHT and
                    accepted['blockHash'] == block['hash'], 'genuine worker sibling not installed')
            attempts = [('accepted', receipts)]
        counts = source_counts(trace, HEIGHT, receipts, block)
        _strict_equal([t['p2sh'] for t in counts['transactions']], [0, 0, 2, 2], 'sibling P2SH counts')
        for role, replies in attempts:
            frame = dict(request=source_request(f'fork-{label}-{role}', prefix_length+len(frames)+1, raw),
                         receivedAt=manifest['receivedAt'], finalize=dict(**SCHEMA, command='finalize', receipts=replies))
            if role == 'earlier-digest':
                frame['challenge'] = 'wrong-digest'
            frames.append(frame)
        scenarios.append((label, invalid, trace, jobs, counts))
    return frames, scenarios


def _batches(check, source, job):
    # Validate each retained reply, and require exactly the reached signing
    # scopes, in order, even when the second pass stops at a message mismatch.
    expected = []
    for tx in source:
        if tx['version'] < 3: continue
        for row in tx['inputs']:
            i = row['inputIndex']
            for k, event in enumerate(row['events']):
                if event['kind'] == 'verify':
                    expected.append(((tx['job']['txIndex'], i, 4+(i+k)**2+i, None if tx['version'] == 5 else tx['version']),
                                     event['digest']))
    groups = []
    for batch in check['batches']:
        require(batch, 'empty retained signing batch')
        for reply in batch:
            req = reply['request']
            scope = (req['occurrence'], req['index'], req['request'], req.get('version'))
            digest = blake2b(bytes.fromhex(req['input']), digest_size=32, person=bytes.fromhex(req['personalization']))
            require(req['job'] == job and digest.hexdigest() == reply['digest'], 'unbound signing reply')
            if not groups or groups[-1][0] != scope:
                groups.append((scope, []))
            groups[-1][1].append(reply['digest'])
    require([(scope, replies[-1]) for scope, replies in groups] == expected, 'wrong reached signing scopes')
    return len(check['batches'])


def _mutate(source, name):
    changed = deepcopy(source)
    t = next(t for t in changed if t['inputs'])
    row = t['inputs'][0]
    events = row['events']
    if name == 'missing': events.pop()
    elif name == 'surplus': events.extend(events)
    elif name == 'wrong-index': row['inputIndex'] += 1
    elif name == 'wrong-source': t['job']['txIndex'] += 1
    elif name == 'wrong-branch': t['branch'] += 1
    else:
        for event in events:
            if event['kind'] != 'verify': continue
            if name == 'foreign-key': event['key'] = ''
            if name in ('wrong-digest', 'wrong-digest-false'):
                digest = bytearray.fromhex(event['digest'])
                digest[0] ^= 1
                event['digest'] = digest.hex()
            if name in ('wrong-result', 'wrong-digest-false'): event['result'] = False
    return changed


def consumer(row, source, verdict, *, challenge=None, earlier=False):
    check = row['scriptCheck']
    _strict_equal(check['challenge'], challenge, 'injected receipt label')
    _strict_equal(check['captured'], source if challenge else None, 'pre-injection source')
    _strict_equal(check['checked'], _mutate(source, challenge) if challenge else source, 'checked execution prefix')
    _strict_equal(check['pure'], check['staged'], 'pure/staged disagreement')
    _strict_equal(check['pureFinish'], dict(receipts=True, state=True) if verdict == 'ok' else check['staged'],
                  'pure finish and staged outcome disagreement')
    if verdict != 'ok':
        require(not row['noteTreeTrace'] and not row['historyTrace'], 'work after Script refusal')
    retained = _batches(check, source, row['request']['job'])
    if verdict == 'structural':
        category = {'missing': 'missing', 'surplus': 'surplus', 'foreign-key': 'foreign'}.get(challenge, 'association')
        require(check['pure'] == category and check['consumed'] == 0, 'not a structural transcript rejection')
    else:
        _strict_equal(check['pure'], verdict, 'wrong Script consumer outcome')
        require((0 < check['consumed'] < retained) if earlier else check['consumed'] == retained,
                'unexpected signing reply consumption')
    local = []
    if challenge == 'wrong-digest-false':
        # Same original P2PKH unlock, alternate locking programs, no crypto.
        trial = source[-1]['inputs'][0]['events'][-1]
        unlock = (native._push(bytes.fromhex(trial['operand'])) + native._push(bytes.fromhex(trial['key']))).hex()
        for lock, category in [('6a', 'returned'), ('7c7501017cac', 'der'),
                               ('7c75093006020101020101047cac', 'hashType')]:
            expected = reference.expected(dict(id=category, unlock=unlock,
                                               lock=lock, results=[], inputIndex=0, outputCount=1))
            require(expected['status'] == category, 'wrong local preflight')
            error = dict(transaction=2, input=0, failure=category)
            local.append(dict(lock=lock, events=expected['events'], pure=error, staged=error))
    _strict_equal(check['local'], local, 'no-call consumer controls')


def _expectations(label, invalid, trace, jobs, observe, names):
    result, matrix = [], []
    block = trace.blocks[-1]
    for job in jobs:
        if job['kind'] != 1: continue
        txindex = job['txIndex']
        tx = block.transactions[txindex]
        v = tx.version
        require((txindex, v) in ((0, 6), (1, 4), (2, 5), (3, 6)), 'wrong spending occurrence')
        if v == 4:
            name = f'fork-{label}-1-0'
            require(len(tx.inputs) == 1, 'wrong V4 split input count')
            events = observe(block.raw, txindex, 0, job['previousOutputs'], name, [True], True)
            names.add(name)
            result.append(dict(job=job, version=v, branch=BRANCH, inputs=[dict(inputIndex=0, events=events)]))
            continue
        raw = block.raw[slice(*tx.interval)]
        require(int.from_bytes(raw[8:12], 'little') == BRANCH, 'wrong activation branch')
        result.append(dict(job=job, version=v, branch=BRANCH, inputs=[]))
        if tx.coinbase: continue
        coins = trace.contexts[HEIGHT, txindex]
        previous = job['previousOutputs']
        offset = 0 if v == 5 else 3
        require(len(coins) == len(tx.inputs) == 3, 'missing multi-input execution')
        for i, coin in enumerate(coins):
            require(coin.origin_version == 4 and coin.origin == (HEIGHT, 1, 1, offset+i), 'foreign V4 creator')
            name = f'fork-{label}-{txindex}-{i}'
            valid = not (invalid == v and i == 1)
            expected = [False, True] if i == 0 else [valid]
            events = observe(block.raw, txindex, i, previous, name, expected, valid)
            names.add(name)
            trials = [e for e in events if e['kind'] == 'verify']
            phase, pc, op, ordinal = ('lock', 34, 0xac, 1) if i else ('redeem', 72, 0xae, 6)
            _strict_equal([[e['phase'], e['pc'], e['opcode'], e['ordinal'], e['signatureIndex'], e['keyIndex'],
                            e['tag'], e['result']] for e in trials],
                          [[phase, pc, op, ordinal, 0, n, 1, answer] for n, answer in enumerate(expected)], name)
            binding = {}
            if i == 0:
                redeem = bytes.fromhex(trials[0]['program'])
                outer = coin.output[1]
                require(redeem[:3] == b'\x7c\x75\x51' and redeem[-2:] == b'\x52\xae' and
                        outer == b'\xa9\x14'+native._hash160(redeem)+b'\x87' and
                        trials[0]['operand'] == trials[1]['operand'] and trials[0]['key'] != trials[1]['key'],
                        'not a stack-selected P2SH search')
                wrong = [dict(previous[0], scriptPubKey=redeem.hex()), *previous[1:]]
                wrong_digest = native._digest(raw, v, 1, wrong)
                require(all(e['digest'] != wrong_digest for e in trials), 'redeem replaced outer script')
                binding = dict(outer=outer.hex(), redeem=redeem.hex(), redeemSubstitution=wrong_digest)
            result[-1]['inputs'].append(dict(inputIndex=i, events=events))
            matrix.append(dict(observation=name, occurrence=[HEIGHT, txindex, i], version=v, creator=list(coin.origin),
                               previousVersion=4, phase=phase, results=expected, digest=trials[0]['digest'], **binding))
            if not valid: return result, matrix
    return result, matrix


def _required(matrix):
    for v in VERSIONS:
        positive, = [row for row in matrix if row['stage'] == 'accepted']
        matching = [r for r in positive['inputs'] if r['version'] == v]
        require([r['occurrence'] for r in matching] == [[HEIGHT, v-3, i] for i in range(3)] and
                matching[0]['phase'] == 'redeem' and matching[0]['creator'][:2] == [HEIGHT, 1] and
                matching[0]['results'] == [False, True], f'V{v} composed P2SH occurrence missing')
        require(any(row['stage'] == 'vm' and row['invalid'] == v and row['syntheticTx'] == v-3 and
                    row['inputs'][-1]['occurrence'] == [HEIGHT, v-3, 1] and row['inputs'][-1]['results'] == [False]
                    for row in matrix), f'V{v} VM-stage input failure missing')


def _controls(matrix, original, baseline, early):
    _required(matrix)
    results = []
    h, tx, i, *creator = next(row for row in baseline['p2sh'] if row[:3] == [396, 1, 0])
    version = original.blocks[h].transactions[tx].version
    require(version < 5 and early['scriptCheck'] is None, 'foreign control source')
    for v in VERSIONS:
        older = deepcopy(matrix)
        accepted, = [row for row in older if row['stage'] == 'accepted']
        inputs = accepted['inputs']
        inputs[next(j for j, r in enumerate(inputs) if r['version'] == v)] = dict(
            version=version, occurrence=[h, tx, i], creator=creator, phase='native-only')
        earlier = list(matrix)
        earlier[next(j for j, row in enumerate(matrix) if row['stage'] == 'vm' and row['invalid'] == v)] = dict(
            stage='native', invalid=5, request=early['request']['id'])
        for kind, substituted in [('older-p2sh', older), ('early-native', earlier)]:
            try:
                _required(substituted)
            except ValueError as exc:
                require(str(exc).startswith(f'V{v} '), 'undirected omission failure')
                results.append(dict(id=f'fork-v{v}-replace-{kind}', refusal=str(exc)))
            else:
                raise ValueError(f'accepted {kind} substitution')
    return results


def check(scenarios, frames, rows, parent, observe, names, original, baseline, early):
    matrix = []
    require(parent['height'] == HEIGHT-1 and parent['historyRoot'] == PARENT_ROOT, 'foreign sibling parent')
    pairs = iter(zip(frames, rows, strict=True))
    for label, invalid, trace, jobs, counts in scenarios:
        expected, inputs = _expectations(label, invalid, trace, jobs, observe, names)
        for role in (('native', 'vm', 'earlier-digest') if invalid else ('accepted',)):
            frame, row = next(pairs)
            _strict_equal([row['request'], row['before'], row['receivedAt'], row['preparedJobs'], row['provider']],
                          [frame['request'], parent, frame['receivedAt'], jobs, 'lean-staged'], 'sibling preparation')
            if not invalid:
                require(row['status'] == 'ok' and row['installed']['height'] == HEIGHT and
                        row['installed']['tip'] == trace.blocks[-1].block_hash and row['historyTrace'] and
                        row['noteTreeTrace'], 'missing full healthy publication')
                _strict_equal(row['scriptTrace'], expected, 'installed sibling execution')
                consumer(row, expected, 'ok')
            else:
                category = {'native': ('complete', 'historical-receipts'), 'vm': ('script', 'evaluation'),
                            'earlier-digest': ('provider', 'script-transcript')}[role]
                require(row['status'] == 'refused' and (row['kind'], row['code']) == category and
                        row['retained'] is True and row['installed'] == parent, 'wrong sibling refusal or publication')
                if role == 'native':
                    require(row['scriptCheck'] is None, 'native rejection ran Script')
                elif role == 'vm':
                    require(row['ordinal'] == invalid-3 and row['detail']['input'] == 1, 'misattributed VM failure')
                    consumer(row, expected, dict(transaction=invalid-3, input=1, failure='falseTop'))
                else:
                    consumer(row, expected, 'message-disagreement', challenge='wrong-digest', earlier=True)
            matrix.append(dict(request=frame['request']['id'], invalid=invalid, stage=role,
                               syntheticTx=invalid-3 if invalid and role != 'native' else None,
                               installed=row['installed'], inputs=inputs if role != 'native' else [], sigops=counts))
    require(next(pairs, None) is None, 'extra sibling frames')
    return dict(matrix=matrix, substitutions=_controls(matrix, original, baseline, early))
