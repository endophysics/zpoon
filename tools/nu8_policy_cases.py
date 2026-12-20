"""NU8 policy corpus. Derive wire identities before invoking any candidate."""
from copy import deepcopy
import hashlib

import nu8_policy_admission_cases as admission
import nu8_policy_resource_cases as resources
import v7_block_reference as block
from review_transport import require
from v7_digest_json import encoded

PREFIX = 'Zcash.Experimental.NU8.Policy.Obligation.'
OBLIGATIONS = [PREFIX + name for name in (
    'retainedAuthenticity', 'headerWorkAndTime', 'primitiveTruth', 'historicalScripts',
    'shieldedAuthorization', 'fundingEntitlement', 'recovery', 'poolEffects', 'publication')]


def original(q):
    return {k: q[k] for k in ('id', 'job', 'sourceHex', 'start', 'limit', 'countBudget', 'budget')}


def rows():
    cases = admission.cases() + resources.cases()
    require(len({i for i, *_ in cases}) == len(cases), 'duplicate policy fixture')
    for job, (ident, _, q, result) in enumerate(cases, 1):
        require(q['id'] == ident, 'foreign policy fixture')
        q['job'] = job
        if q['resolver'] is not None:
            q['resolver']['job'] = str(job)
            q['shaRows'] = block.sha_rows(original(q))
            require(q['shaRows'], ident + ': no SHA witness')
        else:
            q['shaRows'] = []
        if result['stage'] == 'complete':
            result['outstanding'] = OBLIGATIONS
        if q['mode'] == 'testnet':
            result['height'] = 4726000
    return cases


def controls(cases):
    return [dict(id=i, family=f, request=hashlib.sha256(encoded(q)).hexdigest(), expected=e)
            for i, f, q, e in cases]


def continuations(cases):
    """Challenge three distinct late failures with the same successful spend.
    Refresh every job, resolver and trace binding, not any signature bytes.
    """
    by_id = {row[0]: row for row in cases}
    result = []
    for label in ('combined-20001', 'provider-fail', 'context-foreign'):
        for name in (label, 'signed-single'):
            _, _, q, e = deepcopy(by_id['r-' + name])
            j = len(cases) + len(result) + 1
            ident = f'continue-{j}-{name}'
            q.update(id=ident, job=j)
            q['resolver'].update(id=ident, job=str(j))
            result.append((ident, 'continuation', q, e))
        before, after = (row[2] for row in result[-2:])
        require(before['parent'] == after['parent'] and before['job'] < after['job'] and
                all(before['resolver'][k] == after['resolver'][k]
                    for k in ('context','balances','reserve','entries')), 'different continuation cut')
    return result
