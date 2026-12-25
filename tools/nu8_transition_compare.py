"""Pure checks of accepted transition and refused-block observations; no executables."""
from collections import Counter
from hashlib import sha256

from nu8_acceptance_campaign import require
from nu8_acceptance_exact import exact
import nu8_acceptance_projection as projection
import nu8_transition as t
import nu8_transition_fixtures as extras
import nu8_transition_network as network
import nu8_transition_operations as operations


def consensus(observed):
    return observed['historical']['snapshot'][0]['state']


def header(raw):
    return sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()


def admission(events, tip, received):
    for event in ('target','equihash','merkle','limits','clock '+str(received),'recovery','committed '+tip):
        require(events.count(event) == 1, 'missing or repeated production stage: '+event)
    require(events[:5] == ['target','equihash','merkle','limits','clock '+str(received)] and
            events[-1] == 'committed '+tip, 'production verification order')
    for family in ('sigops ', 'verified '):
        require(sum(x.startswith(family) for x in events) == 1, 'missing semantic stage '+family)


def prefix(boot, reply):
    network.verify(boot['profile'], reply['parameters'])
    exact([reply['status'],reply['checkpointThrough'],reply['trace'],reply['maxBlockBytes']],
          ['initialized',105,boot['trace'],2000000], 'reference prefix route')
    checkpoints = reply['parameters']['checkpoints']
    work = 0
    for h,(frame,row,installed) in enumerate(zip(boot['prefix'],reply['prefix'],reply['observed']['prefix'],strict=True)):
        raw = bytes.fromhex(frame['sourceHex'])
        tip, digest = header(raw), sha256(raw).hexdigest()
        exact(installed, {'height':h,'blockHash':tip,'rawSha256':digest}, 'installed prefix H'+str(h))
        result = row['result']
        exact(row, {'height':h,'sha256':digest,'receivedAt':frame['receivedAt'],
                    'route':'checkpoint' if h <= 105 else 'full',
                    'result':{'status':'ok','hash':tip,'events':result['events']}}, 'original prefix H'+str(h))
        if h <= 105:
            exact(checkpoints[h], {'height':h,'hash':tip}, 'checkpoint hash')
        if h > 105 and boot['trace']:
            admission(result['events'],tip,frame['receivedAt'])
        else:
            exact(result['events'], [], 'no full trace on unobserved route')
        bits = int.from_bytes(raw[104:108], 'little')
        target = (bits & 0x7fffff) << (8 * ((bits >> 24) - 3))
        require(not bits & 0x800000 and 0 < target < (1 << 256) and int(tip,16) <= target, 'prefix difficulty')
        block_work = (1 << 256) // (target+1)
        exact(block_work, reply['observed']['headerWork'][h], 'exact prefix proof work')
        exact(reply['observed']['headers'][h], {'time':t.stamp(raw),'hash':tip,'nBits':bits}, 'original header')
        work += block_work
    exact(str(work),reply['observed']['chainWork'],'prefix accumulated proof work')


def identity(raw, height, before, attempt, reference):
    q = {'id':'original','job':1,'sourceHex':raw.hex(),'start':0,'limit':len(raw),
         'countBudget':100,'budget':2000000,'context':{'mode':'historyAuthorization',
         'history':consensus(before)['history']['root'],'epoch':projection.BRANCH,
         'cut':attempt['resolution']['parent']['context']}}
    decoded = projection.block.expected(q)
    require(decoded['status'] == decoded['contextCheck'] == 'ok' and not decoded['duplicateTxids'] and
            not decoded['legacyTailMutated'], 'independent commitments')
    _, frames, effects, _ = projection._project_transactions(before['entries'], decoded, height)
    expected = operations.decoded_identity(decoded, height, consensus(before)['tip'])
    transactions = expected['transactions']
    events = []
    for tx,row,frame in zip(transactions,attempt['resolution']['rows'],frames,strict=True):
        txid = tx['txid']
        exact([row['txid'],int(row['fee']),int(row['voluntary']),tx['removalBalance']],
              [txid,frame[4],frame[5],-frame[5]], 'transaction accounting')
        events.extend([f'tx {txid}',f'checked {txid} {frame[4]}'])
        for c in frame[1]:
            lock = ('pq {} {} {}'.format(c['format'],c['scheme'],c['commitment']) if c['kind'] == 'pq'
                    else 'legacy '+c['script'])
            events.append('spent {} {} {} {} {} {} {}'.format(txid,c['hash'],c['index'],c['created'],
                          str(c['coinbase']).lower(),c['value'],lock))
    exact(reference.get('identity'),expected,'reference ordered transaction/authorization identity')
    return {'transactionRoot':decoded['transactionRoot'],'authorizationRoot':decoded['authorizationRoot'],
            'commitment':decoded['combinedCommitment'],'transactions':transactions,'effects':effects,
            'coins':[{'ordinal':i,'spent':f[1],'created':f[2]} for i,f in enumerate(frames)]}, events, frames


def transition(frame, before, candidate, reference, trace, prior=()):
    raw = bytes.fromhex(frame['sourceHex'])
    attempt, = candidate['attempts']
    after = candidate['observed']
    height = consensus(after)['height']
    summary, events, frames = identity(raw,height,before,attempt,reference)
    exact([reference['status'],reference['hash'],reference['sha256'],reference['receivedAt']],
          ['ok',header(raw),sha256(raw).hexdigest(),frame['receivedAt']], 'uncommitted production response')
    parent = consensus(before)['nsmValueBalance']
    gross = sum(f[4] for f in frames)
    removals = [f[5] for f in frames]
    mandatory = 6*gross//10
    additional = (parent * (6931680000//864) + 9999999999)//10000000000
    scheduled = 1250000000//2//3//(1 << ((1458+height-480)//864))
    deferred = consensus(after)['deferredValueBalance'] - consensus(before)['deferredValueBalance']
    fdldf = after['fdldf'] - before['fdldf']
    child = parent - additional + mandatory + sum(removals)
    exact([attempt['deferred'],attempt['fdldf'],consensus(after)['nsmValueBalance']],
          [deferred,fdldf,child], 'lockbox and reserve recurrence')
    issued = sum(reference['observed']['pools'].values()) - child
    pools = ('transparent','sprout','sapling','orchard','ironwood','deferred')
    issued_before = sum(consensus(before)[k+'ValueBalance'] for k in pools) + before['fdldf']
    exact(issued - issued_before, scheduled + parent - child, 'issued total including both lockboxes')
    messages = None
    if trace:
        actual = reference['events']
        admission(actual,header(raw),frame['receivedAt'])
        events.extend(['target','equihash','merkle','limits','clock '+str(frame['receivedAt']),'recovery',
                       f'sigops {attempt["charges"]["total"]} 20000', f'verified {gross}',
                       f'reserve 0 {additional} {mandatory}',f'subsidy {parent} {scheduled+additional} {gross}',
                       'committed '+header(raw)])
        exact(Counter(actual),Counter(events),'consumption missing or extra production stage')
        messages = operations.verify(reference,attempt,summary['transactions'],frames,prior)
    else:
        exact([reference['events'],reference['operations']], [[],[]], 'trace disabled')
    summary.update(scheduled=scheduled,additional=additional,parentReserve=parent,childReserve=child,
                   grossFees=gross,mandatory=mandatory,voluntaryByOccurrence=removals,deferred=deferred,
                   fdldf=fdldf,direct=[],issued=issued,consumed=messages if trace else None,
                   charges=attempt['charges'],history=consensus(after)['history'],work=after['historical']['headerWork'][-1])
    return summary


# A rejection must actually reach the named production check. In particular
# these older multi-invalid variants do not isolate anchor or freshness checks.
REFUSALS = {
    'h603-notes-bad': ('transaction', 'Halo2VerificationFailed'),
    'h603-small-bad': ('transaction', 'Halo2VerificationFailed'),
    'h603-chain-bad': ('transaction', 'PqNullFail'),
    'h603-chain-excess': ('block', 'TooManyTransparentSignatureOperations'),
    # Unlike the unbalanced H602 negatives, each coinbase is internally
    # balanced. The selected nsm_subsidy_is_valid needs the installed parent.
    'a501-wrong-deposit': ('context', 'CoinbaseLockboxDepositsMismatch'),
    'a502-late-deposit': ('context', 'CoinbaseLockboxDepositsMismatch'),
    'a642-wrong-bits': ('context', 'InvalidDifficultyThreshold'),
    'a642-wrong-subsidy': ('context', 'CoinbaseSubsidyMismatch'),
    extras.STRUCTURE:('codec','non-canonical CompactSize'),
    'h600-invalid-equihash':('equihash','Equihash'),
    'h600-over-target':('block','DifficultyFilter'),
    extras.MEDIAN:('context','TimeTooEarly'),
    t.additional.MEDIAN:('context','TimeTooEarly'),
    t.additional.BITS:('context','InvalidDifficultyThreshold'),
    t.additional.FUTURE:('clock','InvalidBlockTime'),
    'h600-premature-reset':('context','InvalidChainHistoryBlockTxAuthCommitment'),
    extras.EXCESS:('block','TooManyTransparentSignatureOperations'),
    t.CLOCK:('clock','InvalidBlockTime'),
    'h601-bad-legacy-auth':('transaction','ScriptInvalid'),
    'h601-foreign-anchor':('transaction','Halo2VerificationFailed'),
    'h602-wrong-subsidy':('transaction','coinbase bundle value pool delta'),
    'h602-wrong-deposit':('transaction','coinbase bundle value pool delta'),
    'h602-reused-input':('transaction','PqInputSpendsLegacyCoin'),
    'h602-reused-nullifier':('transaction','CoinbaseOutputsNotDecryptable'),
    'h603-bad-old-binding':('transaction','Halo2VerificationFailed'),
    'h603-bad-orchard':('transaction','Halo2VerificationFailed'),
    'h603-bad-sapling':('transaction','SaplingVerificationFailed'),
    'live-h601-wrong-claim':('context','InvalidMinerFees'),
    'live-h602-bad-binding':('transaction','Halo2VerificationFailed'),
    'live-h602-invalid-note':('transaction','CoinbaseOutputsNotDecryptable'),
    'h601-forward-reference':('context','EarlyTransparentSpend'),
    'h602-bad-pq-signature':('transaction','PqNullFail'),
    'h603-spent-pq':('context','DuplicateTransparentSpend'),
    t.spent_pq.NAME:('context','DuplicateTransparentSpend'),
    'h603-duplicate-nullifiers':('context','DuplicateSaplingNullifier'),
    'h604-duplicate-nullifiers':('context','DuplicateSaplingNullifier'),
    t.additional.anchor.NAME:('context','UnknownSaplingAnchor'),
}


def refusal(case, frame, parent, row, trace=True):
    site, _ = inspect_refusal(case, frame, parent, row, trace)
    return site


def inspect_refusal(case, frame, parent, row, trace=True):
    """Return the reached site and the same checked occurrences for callback verification."""
    stage, site = REFUSALS[case]
    raw = bytes.fromhex(frame['sourceHex'])
    status = 'deferred' if case in (t.CLOCK,t.additional.FUTURE) else 'rejected'
    exact([row['sha256'],row['receivedAt'],row['status'],row['stage']],
          [sha256(raw).hexdigest(),frame['receivedAt'],status,stage],case+' reference attribution')
    exact(row['observed'],parent,case+' reference nonpublication')
    require(site in row['error'] and 'hash' not in row and not any(e.startswith('committed ') for e in row['events']),
            case+' unrelated or published refusal')
    if stage == 'codec':
        exact(row['events'], [], 'codec rejection before router')
        require('identity' not in row, 'unparsed source identity')
        return site, None
    decoded = operations.refusal_identity(row, raw, parent)
    if not trace:
        exact([row['events'],row['operations']], [[],[]], 'disabled refusal trace')
    else:
        if stage not in ('block','equihash') or case in (extras.EXCESS, 'h603-chain-excess'):
            exact(row['events'][:5], ['target','equihash','merkle','limits','clock '+str(frame['receivedAt'])],
                  case+' full semantic route')
        if case in (extras.EXCESS, 'h603-chain-excess'):
            require('sigops 20001 20000' in row['events'], 'missing excess sigop count')
        if stage == 'context':
            require(any(e.startswith('verified ') for e in row['events']), 'context before semantic verification')
    return site, decoded
