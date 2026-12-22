"""Independent readback of the old-format, later-input Script prefix."""
from collections import Counter
from copy import deepcopy

from historical_capture import require
from historical_v5_bytes import _strict_equal as equal
import historical_script_history as history
from historical_script_candidates import HEIGHTS, _reference
from historical_script_qualification import components, signing_hash
from concrete_blake_sessions import _events, _wire


CHALLENGES = ('old-missing', 'old-surplus', 'old-reorder', 'old-foreign-key',
              'old-wrong-digest', 'old-earlier-digest')
_STAGES = {'native', 'vm', 'accepted', *CHALLENGES}


def _source(trace, consensus, jobs, stage, job_id):
    height = len(trace.blocks) - 1
    block = trace.blocks[-1]
    require(block.raw is not None and len(block.transactions) == 3, 'candidate transaction inventory')
    coinbase, funding, spending = block.transactions
    require(coinbase.coinbase and not funding.coinbase and not spending.coinbase,
            'candidate transaction roles')
    require(spending.format in ('v1', 'effective-v2', 'v3', 'v4'), 'candidate is not old-format')
    version = 2 if spending.format == 'effective-v2' else spending.version
    require(HEIGHTS[version] == height and funding.format == spending.format, 'wrong old-format occurrence')
    coins = trace.contexts[height, 2]
    require(len(spending.inputs) == len(coins) == 3 and len(funding.outputs) >= 3,
            'missing three-input same-block dependency')
    require([c.origin for c in coins] == [(height, 1, 1, i) for i in range(3)] and
            [c.point for c in coins] == list(spending.inputs) and
            len({c.point for c in coins}) == 3,
            'foreign same-block previous outputs')
    require(all(len(c.output[1]) == 25 and c.output[1][:3] == b'\x76\xa9\x14' and
                c.output[1][-2:] == b'\x88\xac' for c in coins), 'not P2PKH outputs')
    scripts = [j for j in jobs if j['kind'] == 1]
    require([j['txIndex'] for j in scripts] == [0, 1, 2], 'wrong Script job order')
    branch = history.branch(consensus['activations'], height)
    sources, batches = [], []
    for job in scripts:
        ordinal = job['txIndex']
        tx = block.transactions[ordinal]
        previous = trace.contexts[height, ordinal]
        equal(job['previousOutputs'], [dict(value=c.output[0], scriptPubKey=c.output[1].hex())
                                      for c in previous], 'original previous outputs')
        layout = 2 if tx.format == 'effective-v2' else tx.version
        source = dict(job=job, version=layout, branch=branch, inputs=[])
        sources.append(source)
        if tx.coinbase:
            continue
        if ordinal == 1:
            case, _ = history.occurrence(trace, consensus, height, ordinal)
        else:
            case = _reference(trace, consensus, version, stage != 'accepted')
        raw = block.raw[slice(*tx.interval)]
        for row in case['inputs']:
            i, events = row['inputIndex'], row['events']
            coin = job['previousOutputs'][i]
            (k, event), = [(k, e) for k, e in enumerate(events) if e['kind'] == 'verify']
            require(event['tag'] == 1 and event['result'] is (row['status'] == 'ok'), 'wrong P2PKH trial')
            current = dict(inputIndex=i, events=events)
            if version <= 2:
                current['sha256d'] = [signing_hash(raw, f'v{version}', coin, i, event)]
            else:
                batches.extend(components(version, raw, branch, coin, i, k, event, job_id, ordinal))
            source['inputs'].append(current)
    return sources, batches


def _mutate(source, stage):
    changed = deepcopy(source)
    index = 0 if stage == 'old-earlier-digest' else 1
    events = next(t for t in changed if t['job']['txIndex'] == 2)['inputs'][index]['events']
    if stage == 'old-missing':
        events.pop()
    elif stage == 'old-surplus':
        events.extend(deepcopy(events))
    elif stage == 'old-reorder':
        events[0], events[1] = events[1], events[0]
    else:
        event = next(e for e in events if e['kind'] == 'verify')
        if stage == 'old-foreign-key':
            event['key'] = ''
        else:
            digest = bytearray.fromhex(event['digest'])
            digest[0] ^= 1
            event['digest'] = digest.hex()
    return changed


def _batches(check, expected):
    batches = check['batches']
    require(all(batch for batch in batches), 'empty signing batch')
    equal(batches, expected, 'exact ZIP signing requests')
    return batches


def check(row, frame, trace, consensus, *, stage, mode):
    require(stage in _STAGES and mode in ('native', 'local') and
            (mode == 'native' or stage in ('native', 'vm', 'accepted')), 'unsupported prefix stage or mode')
    block = trace.blocks[-1]
    height = len(trace.blocks)-1
    request = frame['request']
    equal(row['request'], request, 'source request')
    require(request['sourceHex'] == block.raw.hex() and request['start'] == 0 and
            request['limit'] == len(block.raw) and request['parentHistoryRoot'] is None,
            'foreign source bytes')
    equal(row['receivedAt'], frame['receivedAt'], 'received time')
    require(row['provider'] == 'lean-staged' and row.get('blakeMode') == mode and
            row.get('auditHeights') == [height] and 'fullBefore' in row and 'fullInstalled' in row,
            'wrong checked history mode')
    jobs = row['preparedJobs']
    require(isinstance(jobs, list) and jobs and jobs[0]['kind'] == 0, 'missing prepared jobs')
    require(all(j['height'] == height and j['parentHash'] == block.parent_hash and
                j['blockHash'] == block.block_hash and j['rawSha256'] == block.raw_sha256 and
                j['profileSha256'] == jobs[0]['profileSha256'] for j in jobs),
            'foreign prepared job')
    require(set(frame['finalize']) == {'schemaVersion', 'command', 'receipts'} and
            frame['finalize']['schemaVersion'] == 2 and frame['finalize']['command'] == 'finalize',
            'foreign finalize frame')
    receipts = frame['finalize']['receipts']
    target = next(i for i, j in enumerate(jobs) if j['kind'] == 1 and j['txIndex'] == 2)
    expected_jobs = jobs[:target+1] if stage == 'native' else jobs
    equal([r['job'] for r in receipts], expected_jobs, 'native receipt order')
    for i, receipt in enumerate(receipts):
        failed = stage == 'native' and i == target
        require(receipt['ok'] is not failed and receipt['code'] == ('script' if failed else 'ok'),
                'wrong comparator result')
    source, expected = _source(trace, consensus, jobs, stage, request['job'])
    challenge = stage if stage.startswith('old-') else None
    equal(frame.get('challenge'), challenge, 'challenge frame')
    if stage == 'native':
        require(row['status'] == 'refused' and (row['kind'], row['code']) ==
                ('complete', 'historical-receipts') and row['retained'] is True and
                row['scriptCheck'] is None and row['ordinal'] is None and row['detail'] is None
                and 'scriptTrace' not in row, 'not an early native refusal')
        return source
    checkrow = row['scriptCheck']
    if stage == 'vm':
        require((row['kind'], row['code']) == ('script', 'evaluation'), 'not a checked Script evaluation')
    require(isinstance(checkrow, dict) and set(checkrow) == {
        'pure', 'staged', 'pureFinish', 'checked', 'captured', 'batches', 'consumed', 'challenge', 'local'},
        'missing checked Script consumer')
    if stage == 'vm':
        require(len(checkrow['checked']) == 3, 'missing composed transaction prefix')
        equal(checkrow['checked'][-1]['version'], source[-1]['version'], 'old-format layout')
    equal(checkrow['challenge'], challenge, 'challenge label')
    equal(checkrow['captured'], source if challenge else None, 'captured execution prefix')
    equal(checkrow['checked'], _mutate(source, stage) if challenge else source, 'checked execution prefix')
    equal(checkrow['local'], [], 'unexpected local controls')
    batches = _batches(checkrow, expected)
    structural = {'old-missing': 'missing', 'old-surplus': 'surplus',
                  'old-reorder': 'foreign', 'old-foreign-key': 'foreign'}
    if stage == 'accepted':
        outcome = 'ok'
        require(row['status'] == 'ok' and row['installed']['height'] == height and
                row['installed']['tip'] == block.block_hash, 'candidate not installed')
        equal(row['scriptTrace'], source, 'published Script trace')
        consumed = len(batches)
    elif stage == 'vm':
        outcome = dict(transaction=2, input=1, failure='falseTop')
        require(row['status'] == 'refused' and (row['kind'], row['code']) == ('script', 'evaluation') and
                row['retained'] is True and row['ordinal'] == 2 and
                'scriptTrace' not in row, 'wrong VM failure attribution')
        equal(row['detail'], dict(input=1, failure='Zcash.Pools.Transparent.Script.VM.Failure.falseTop'),
              'checked Script cause')
        consumed = len(batches)
    else:
        outcome = structural.get(stage, 'message-disagreement')
        require(row['status'] == 'refused' and (row['kind'], row['code']) ==
                ('provider', 'script-transcript') and row['retained'] is True,
                'wrong challenged refusal stage')
        error = 'Zcash.Validation.Historical.ScriptExecution.Error.'
        detail = (f'transcript (Zcash.Pools.Transparent.Script.VM.Mismatch.{outcome})'
                  if stage in structural else 'signing (Zcash.Validation.Historical.ScriptDigest.Error.discrepancy)')
        equal([row['ordinal'], row['detail']], [None, error + detail], 'challenged failure detail')
        consumed = 0
        if outcome == 'message-disagreement' and batches:
            input_index = 0 if stage == 'old-earlier-digest' else 1
            for n, batch in enumerate(batches, 1):
                r = batch[-1]['request']
                if r['occurrence'] == 2 and r['index'] == input_index and r['stage'] == 'final':
                    consumed = n
                    break
            require(consumed > 0, 'missing challenged signing scope')
    equal([checkrow['pure'], checkrow['staged'], checkrow['consumed']],
          [outcome, outcome, consumed], 'Script outcome and consumption')
    # The NU8 probe also replays the surrounding block finisher, including
    # reached tree exchanges. It must agree on the failure or the entire commit.
    finish = dict(receipts=True, state=True) if stage == 'accepted' else outcome
    equal(checkrow['pureFinish'], finish, 'pure block finisher')
    return source


def wire(rows, stream, mode):
    require(mode in ('native', 'local'), 'unknown monitor mode')
    counts = Counter()
    for row in rows:
        # Challenges mutate only the second pass; transport observed the capture.
        if row.get('scriptCheck') and row['scriptCheck'].get('captured') is not None:
            row = dict(row, scriptCheck=dict(row['scriptCheck'], checked=row['scriptCheck']['captured']))
        _wire(row, mode, stream, counts)
        checkrow = row['scriptCheck']
        if checkrow and checkrow.get('challenge') == 'old-wrong-digest':
            # Capture finished before the additional trial. These pre-Heartwood
            # failures do not run any post-Script commitment/history exchange.
            target, = [pending for pending, result in _events(checkrow['captured'], row['request']['job'])
                       if pending['event']['kind'] == 'verify' and result is False]
            require([target['context'][k] for k in ('transaction', 'input', 'ordinal')] == [2, 1, 2],
                    'wrong negative ECDSA occurrence')
            digest = bytearray.fromhex(target['event']['digest'])
            digest[0] ^= 1
            target['event']['digest'] = digest.hex()
            reply = dict(request=target, result=False)
            equal(next(stream, None), dict(channel='script', requests=[target], replies=[reply]),
                  'wrong-message ECDSA transport echo')
            counts['wrongMessageTrial'] += 1
    require(next(stream, None) is None, 'surplus provider monitor calls')
    return dict(counts)


def controls(row, frame, trace, consensus, *, early, substitutes=None):
    """Preserve outer identity; require the intended *semantic* distinction."""
    def substitute(checked):
        return dict(row, scriptCheck=dict(row['scriptCheck'], checked=checked))

    checked = row['scriptCheck']['checked']
    target = checked[-1]
    inputs = target['inputs']
    probes = {
        'early-native': (dict(early, request=frame['request']), 'not a checked Script evaluation'),
        'prepare': (dict(row, kind='prepare', code='historical-guard', scriptCheck=None),
                    'not a checked Script evaluation'),
        'parser': (dict(row, kind='source', code='truncated', scriptCheck=None),
                   'not a checked Script evaluation'),
        'foreign-finish': (dict(row, scriptCheck=dict(row['scriptCheck'], pureFinish='ok')),
                           'pure block finisher'),
        'per-input': (substitute([dict(target, inputs=inputs[1:])]), 'missing composed transaction prefix'),
        'omitted-earlier-input': (substitute([*checked[:-1], dict(target, inputs=inputs[1:])]),
                                  'checked execution prefix'),
        'fabricated-later-work': (substitute([*checked[:-1], dict(target, inputs=[
            *inputs, dict(inputs[-1], inputIndex=2)])]), 'checked execution prefix'),
    }
    standalone = substitutes[target['version']] if substitutes else inputs[-1]
    probes['standalone-probe'] = (dict(row, scriptCheck=standalone), 'missing checked Script consumer')
    for version in (5, 6):
        other = substitutes[version] if substitutes else dict(target, version=version)
        equal(other['version'], version, 'modern substitute')
        probes[f'modern-v{version}'] = (substitute([*checked[:-1], other]), 'old-format layout')
    reasons = {}
    for name, (substitute_row, reason) in probes.items():
        try:
            check(substitute_row, frame, trace, consensus, stage='vm', mode='native')
        except ValueError as error:
            require(reason in str(error), f'{name}: wrong refusal: {error}')
            reasons[name] = str(error)
        else:
            raise ValueError('accepted substitution: ' + name)
    return reasons
