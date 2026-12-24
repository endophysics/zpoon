"""Independent, per-frame evidence checks for the concrete BLAKE route.

This consumes observations, not a chain or an authority for previous outputs.
The caller must authenticate the frame, retained state and ECDSA results.
"""
from __future__ import annotations

from pathlib import Path
import json

from qualification import require
from historical_v5_bytes import _strict_equal as _equal
from historical_v5_digests import _layers
from checked_shielded_history import _history_handoff
from sapling_tree_component import INITIAL_ROOT, audit_trace
from sapling_tree_genuine import _history as _sapling_history
import mixed_block_reference as mixed
import script_vm_reference as script
import historical_script_history as old
import historical_script_reference as legacy
from historical_script_qualification import components, signing_hash
import zip244_reference
import zip229_reference

# This lane authenticates this particular configured prefix in the caller.
_ACTIVATIONS = json.loads((Path(__file__).resolve().parents[1] /
                           'profiles/configured-regtest-nu7.json').read_bytes())['consensus']['activations']


def _signature(parsed, previous, target, index=None, tag=None):
    version = parsed.dto['version']
    reader = zip244_reference if version == 5 else zip229_reference
    tx = parsed.v5 if version == 5 else parsed.v6
    signing = {'target': target, 'inputIndex': index, 'hashType': tag, 'previousOutputs': previous}
    return reader.signature_tree(tx, signing), signing


def _batch_replies(layers):
    return [[{'request': request, 'digest': reply['digest']}
             for request, reply in zip(layer['requests'], layer['replies'], strict=True)]
            for layer in layers]


def _script(row, plan, job, bad_version, height):
    check = row['scriptCheck']
    require(isinstance(check, dict) and check['challenge'] is None and check['captured'] is None,
            'script: unexpected challenge')
    source = check['checked']
    if bad_version is None:
        _equal(source, row['scriptTrace'], 'script captured trace')
        verdict = 'ok'
    else:
        verdict = {'transaction': bad_version - 3, 'input': 1, 'failure': 'falseTop'}
    _equal(check['pure'], verdict, 'script pure verdict')
    _equal(check['staged'], verdict, 'script staged verdict')
    _equal(check['pureFinish'], dict(receipts=True, state=True) if bad_version is None else verdict,
           'script pure completion')
    _equal(check['local'], [], 'script local controls')
    _equal(check['consumed'], len(check['batches']), 'script replay exhaustion')
    expected_batches = []
    expected_jobs = [j for j in row['preparedJobs'] if j['kind'] == 1]
    require(len(source) <= len(expected_jobs), 'script: surplus jobs')
    if bad_version is None:
        _equal(len(source), len(expected_jobs), 'script jobs')
    else:
        require(source and source[-1]['job']['txIndex'] == bad_version - 3,
                'script: wrong failed transaction')
    results = []
    sequences = []
    for ordinal, (observed, expected_job) in enumerate(zip(source, expected_jobs)):
        _equal(observed['job'], expected_job, 'script job association')
        txindex = expected_job['txIndex']
        parsed = plan.parsed[txindex]
        dto = parsed.dto
        version = 2 if parsed.format == 'effective-v2' else dto['version']
        branch = old.branch(_ACTIVATIONS, height)
        _equal(observed['version'], version, 'script version')
        _equal(observed['branch'], branch, 'script branch')
        if version >= 5:
            _equal(dto['consensusBranchId'], branch, 'encoded script branch')
        previous = expected_job['previousOutputs']
        inputs = observed['inputs']
        coinbase = len(dto['inputs']) == 1 and dto['inputs'][0]['prevHash'] == '00' * 32 and dto['inputs'][0]['index'] == 0xffffffff
        wanted = 0 if coinbase else len(dto['inputs'])
        if bad_version is not None and ordinal == len(source) - 1:
            wanted = 2
        _equal(len(inputs), wanted, 'script input coverage')
        for i, current in enumerate(inputs):
            _equal(current['inputIndex'], i, 'script input order')
            events = current['events']
            trials = [event for event in events if event['kind'] == 'verify']
            answers, hashes = [], []
            raw = plan.source[parsed.start:parsed.stop]
            for k, event in enumerate(events):
                if event['kind'] != 'verify':
                    continue
                if version <= 2:
                    hashes.append(signing_hash(raw, f'v{version}', previous[i], i, event))
                elif version <= 4:
                    expected_batches.extend(components(version, raw, branch, previous[i], i, k, event, job, txindex))
                else:
                    tree, signing = _signature(parsed, previous, 'transparent', i, event['tag'])
                    _equal(event['digest'], tree['digest'], 'script source signing digest')
                    scope = {'job': job, 'occurrence': txindex, 'request': 4 + (i + k) ** 2 + i,
                             'signing': signing}
                    expected_batches.extend(_batch_replies(_layers(tree, scope, version=6 if version == 6 else None)))
                    answers.append({'digest': tree['digest'], 'result': event['result']})
                require(type(event['result']) is bool, 'script: nonboolean signature verdict')
                results.append(event['result'])
            case = {'id': 'frame', 'unlock': dto['inputs'][i]['scriptSig'],
                    'lock': previous[i]['scriptPubKey'], 'inputIndex': i,
                    'outputCount': len(dto['outputs']), 'lockTime': dto['lockTime'],
                    'sequence': dto['inputs'][i]['sequence'], 'results': answers}
            _equal(current.get('sha256d', []), hashes, 'Sprout signing hashes')
            def historical(site, signature, key):
                _, digest, error = legacy.raw_digest(f'v{version}', raw, i, bytes.fromhex(site['program']),
                                                     previous[i]['value'], signature[-1], branch)
                if error == 'missing-single':
                    return None
                require(error is None, 'invalid historical request')
                return dict(digest=digest, result=legacy.verify(bytes.fromhex(digest), signature, key))
            replay = script.expected(case, historical_trial=historical if version <= 4 else None)
            _equal(replay['events'], events, 'script source program and trial order')
            sequences.append((txindex, i, [e['result'] for e in trials]))
            failed = bad_version is not None and ordinal == len(source) - 1 and i == 1
            _equal(replay['status'], 'falseTop' if failed else 'ok', 'script source verdict')
            if failed:
                _equal([e['result'] for e in trials], [False], 'script false trial')
    if row['request']['id'] in ('fork-valid-accepted', 'fork-bad-v5-vm', 'fork-bad-v6-vm'):
        expected_sequences = [(1, 0, [True]), (2, 0, [False, True]),
                              (2, 1, [bad_version != 5])]
        if bad_version != 5:
            expected_sequences += [(2, 2, [True]), (3, 0, [False, True]),
                                   (3, 1, [bad_version != 6])]
            if bad_version != 6:
                expected_sequences.append((3, 2, [True]))
        _equal(sequences, expected_sequences, 'fork signature trial sequences')
    _equal(check['batches'], expected_batches, 'script signing batches')
    return {'batches': len(expected_batches), 'requests': sum(map(len, expected_batches)),
            'trials': len(results), 'true': results.count(True), 'false': results.count(False)}


def _sapling(frame, row, plan, job):
    expected = []
    count = 0
    for receipt in frame['finalize']['receipts']:
        if receipt['job']['kind'] != 6:
            continue
        ordinal = receipt['job']['txIndex']
        parsed = plan.parsed[ordinal]
        if parsed.dto['version'] not in (5, 6):
            continue
        observed = receipt['saplingAuthorization']
        _equal(observed['format'], parsed.dto['version'], 'Sapling format')
        tree, signing = _signature(parsed, receipt['job']['previousOutputs'], 'shielded')
        _equal(observed['sighash'], tree['digest'], 'Sapling authorization message')
        expected.extend(_layers(tree, {'job': job, 'occurrence': ordinal, 'request': 3, 'signing': signing},
                                version=6 if parsed.dto['version'] == 6 else None))
        count += 1
    _equal(row['saplingTrace'], expected, 'Sapling signing transcript')
    return {'batches': len(expected), 'requests': sum(len(x['requests']) for x in expected), 'authorizations': count}


def check_frame(frame, row, height, *, prefix_only=False, note_job=None) -> dict:
    """Check one selected successful frame or one genuine bad-script sibling.

    Previous-output and signature-verdict authority, sequence continuity and the
    actual ECDSA transport are intentionally the caller's separate obligations.
    The caller supplies the independent note-worker allocation counter when
    its schedule includes pre-preparation failures. Never infer it from replies.
    """
    request = frame['request']
    job = request['job']
    label = request['id']
    bad = {'fork-bad-v5-vm': 5, 'fork-bad-v6-vm': 6}.get(label)
    require(type(height) is int and height > 0, 'invalid candidate height')
    _equal(row['request'], request, 'request')
    _equal(row['receivedAt'], frame['receivedAt'], 'received time')
    _equal(row['preparedJobs'], [r['job'] for r in frame['finalize']['receipts']], 'prepared jobs')
    _equal(row['before']['height'], height - 1, 'parent height')
    _equal(row['status'], 'refused' if bad or prefix_only else 'ok', 'outcome')
    if bad or prefix_only:
        if bad:
            _equal((row['kind'], row['code'], row['retained']), ('script', 'evaluation', True), 'bad script refusal')
        _equal(row['installed'], row['before'], 'refusal retention')
    else:
        _equal(row['installed']['height'], height, 'installed height')
    # The wire request deliberately has no structural parent: the checked
    # history phase supplies the actual retained root at the combined-header site.
    source_request = dict(request)
    source_request['parentHistoryRoot'] = row['before']['historyRoot'] if row['headerRule'] == 'history-and-authorization' else None
    plan = mixed._plan(source_request)
    computed = mixed.evaluate(source_request)
    _equal(row['trace'], mixed.expected_trace(source_request, computed), 'source primitive transcript')
    if not bad and not prefix_only:
        for field in ('block', 'span', 'headerSpan', 'countSpan', 'occurrences', 'transactionRoot',
                      'authorizationRoot', 'legacyTailMutated', 'duplicateTxids'):
            _equal(row[field], computed[field], 'source ' + field)
        if row['headerRule'] == 'history-and-authorization':
            _equal(row['combined'], computed['combinedCommitment'], 'header combination')
            _equal(row['block']['commitment'], computed['combinedCommitment'], 'header commitment')
    # finishM constructs Sapling and checks its messages *before* checking
    # captured Script trials, even on a sibling whose VM returns false.
    sapling = _sapling(frame, row, plan, job)
    if height in (412, 425):
        require(sapling['authorizations'] > 0, 'required Sapling authorization missing')
    before, after = row['before'], row['installed']
    block = computed['block']
    leaves = [bytes.fromhex(value)[::-1].hex() for tx in block['transactions']
              for value in tx['saplingCommitments']]
    parent = before['saplingTree']
    query = {'initialRoot': INITIAL_ROOT, 'parentRoot': parent['root'], 'parentCount': parent['leafCount'],
             'parentFrontier': parent['frontier'], 'leaves': leaves}
    context = {'candidate': block['hash'], 'parent': block['parentHash'], 'rawSha256': block['rawSha256']}
    tree = audit_trace(query, row['saplingTreeTrace'], job if note_job is None else note_job, context=context)
    if prefix_only:
        return tree
    signing = _script(row, plan, job, bad, height)
    if not bad:
        _equal(after['saplingTree'], {'active': height >= 4, 'root': tree['root'],
                                     'frontier': tree['frontier'], 'leafCount': tree['count']}, 'Sapling installed tree')
        _history_handoff(row['historyTrace'], before, after, job, row['historyReset'], label)
        _sapling_history(row, height, job, tree)
    else:
        _equal(row['historyTrace'], [], 'early script refusal history trace')
        _equal(row['noteTreeTrace'], [], 'early script refusal modern tree trace')
    general = [batch for batch in row['trace'] if batch['requests'] and 'personalization' in batch['requests'][0]]
    return {'general': {'batches': len(general), 'requests': sum(len(b['requests']) for b in general)},
            'history': {'batches': len(row['historyTrace']), 'requests': len(row['historyTrace'])},
            'script': signing, 'sapling': sapling}
