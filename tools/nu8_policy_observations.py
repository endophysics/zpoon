"""Reconstruct the complete NU8 policy probe observations without running Lean."""
from collections import Counter
from copy import deepcopy

import nu8_policy_cases as cases
import nu8_policy_p2sh as p2sh
from observations import canonical_hash
import v7_block_reference as block
import v7_legacy_reference as legacy
import v7_pq_reference as pq
from review_transport import require
from v7_digest_json import equal, loads
from v7_pq_observations import exchanges

PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
REVISION = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'


def _attempts(kind, response, proposal, inputs):
    """Match the whole successful inventory or the exact first failing prefix."""
    ident = proposal['id']
    sites = [s for s in inputs if s['version'] == 7 and s['kind'] == kind]
    refused = response.get('error') == 'script'
    require(response['id'] == ident and equal(response['parent'], proposal['parent']),
            ident + ': foreign replay scope')
    if refused:
        records = response['attempts']
        require(0 < len(records) <= len(sites) and records[-1]['outcome'] != 'ok' and
                'coverage' not in response and 'proposal' not in response, ident + ': invalid refusal')
    else:
        require(response.get('scope') == 'conditional-' + kind and equal(response['proposal'], proposal),
                ident + ': incomplete replay')
        records = response['coverage']
        require(len(records) == len(sites), ident + ': incomplete coverage')
    for n, record in enumerate(records):
        site = sites[n]
        ordinal, index = site['occurrence'], site['index']
        signatures = proposal['rows'][ordinal]['signing']['signatures']
        message, = [s['digest'] for s in signatures if s['kind'] == kind and s['index'] == index]
        require(record['occurrence'] == ordinal and record['index'] == index and
                record['message'] == message and
                (record['outcome'] == 'ok') == (not refused or n + 1 < len(records)) and
                ((record['lock'], record['unlock']) == (site['lock'], site['unlock']) if kind == 'legacy'
                 else (record['commitment'], record['script']) == (site['commitment'], site['unlock'])),
                ident + ': wrong attempted site, message or outcome')
    if not refused:
        return records, None
    reason = records[-1]['outcome'] if kind == 'legacy' else records[-1]['failure']['reason']
    return records, (kind+'Script', reason)


def expected(rows, binary, lock, inventories=None):
    responses, trace = [], []
    for ident, family, q, authored in rows:
        result = dict(id=ident, mode=q['mode'], job=q['job'], **authored)
        responses.append(result)
        stage = result['stage']
        events = result.pop('events', None)
        if q['resolver'] is not None:
            result['published'] = {k: q['resolver'][k] for k in ('context','balances','reserve','entries')}
        if 'versions' not in result:
            require(stage in ('selection', 'preflight', 'metadata'), ident + ': missing preflight')
            continue
        d = q['parent']
        height = d['height'] + 1
        source = bytes.fromhex(q['sourceHex'])
        time = int.from_bytes(source[q['start']+100:q['start']+104], 'little')
        cut = dict(profile=PROFILE, revision=REVISION, activation=str(d['activation']),
                   parent=str(d['height']), parentId=d['tip'], height=str(height), maxSubsidy=d['maxSubsidy'])
        result.update(height=height, time=time, reset=d['activation'] == height, branch=0x42e13092,
                      history=d['history'], span=[q['start'],q['limit']], cut=cut)
        if stage in ('preflight','header','resolver'):
            continue
        context = dict(cut=cut, mode='historyAuthorization', epoch=result['branch'], history=d['history'])
        parsed = block.expected(dict(cases.original(q), context=context))
        require(parsed['status'] == 'ok' and parsed['contextCheck'] == 'ok' and not parsed['duplicateTxids'],
                ident + ': invalid reference block')
        occurrences = parsed['occurrences']
        require([o['rawVersionWord'] - 0x80000000 for o in occurrences] == result['versions'], ident + ': formats')
        result.update(txids=[o['txid'] for o in occurrences], headerId=parsed['header']['hash'],
                      fingerprint=parsed['header']['rawSha256'])
        request = dict(q['resolver'], transactions=block.manifest(q, occurrences))
        proposal, inputs = p2sh.inventory(q, occurrences, request)
        require(proposal['id'] == ident and request['job'] == str(q['job']) and
                equal(result['published'], proposal['parent']) and equal(request['context'], cut),
                ident + ': wrong generation or cut')
        if inventories is not None:
            inventories.append(dict(id=ident, job=q['job'], request=canonical_hash(request),
                                    proposal=canonical_hash(proposal), inputs=inputs))
        left, right = legacy.expected(request), pq.expected(request)
        old, legacy_error = _attempts('legacy', left, proposal, inputs)
        observations, pq_error = _attempts('pq', right, proposal, inputs)
        if q['mode'] == 'provider-fail':
            require(any(r['events'] for r in observations) and not old and not pq_error,
                    ident + ': provider not reached')
            result['detail'] = 'identity'
            continue
        # Both drivers collect first; the legacy finalizer runs before PQ.
        trace.extend(exchanges([(ident, family, request)], [right], binary, lock))
        result['providers'] = {'legacy':old, 'pq':observations}
        failure = legacy_error or pq_error
        require(failure == ((result['code'], result['reason']) if 'reason' in result else None),
                ident + ': wrong script refusal')
        dynamic = sum(r['dynamic'] for r in observations)
        require(events is None or events == dynamic, ident + ': wrong number of reached verifications')
        if stage == 'authorization':
            require(failure or result['code'] == 'association', ident + ': missing script refusal')
            continue
        require(not failure, ident + ': incomplete authorization cannot certify block resources')
        cost = dict(p2sh=sum(s['count'] for s in inputs), pq=sum(r['sigops'] for r in observations),
                    dynamic=dynamic, covered=sum(r['stop']-r['start'] for r in observations))
        require(all(k not in authored or authored[k] == v for k,v in cost.items()), ident + ': authored resource')
        result.update(**cost, total=authored['legacy'] + cost['p2sh'] + cost['pq'])
        require((result['total'] > 20000) == (result['code'] == 'sigops'), ident + ': combined limit')
    return responses, trace


def read_frames(path):
    with path.open('rb') as stream:
        for line in stream:
            require(line.endswith(b'\n'), 'unterminated policy frame')
            yield loads(line)


def compare(expected, received, kind):
    for index, (want, got) in enumerate(zip(expected, received, strict=True)):
        if not equal(want, got):
            keys = sorted(k for k in want.keys() | got.keys() if k not in got or k not in want or
                          not equal(want.get(k), got.get(k)))
            raise ValueError(f'{kind} {index} {want.get("id", "")}: mismatched {keys}')


def require_identity(selected, actual):
    require(equal(selected, actual), 'changed policy inputs, source, contract, build or evidence scope')


def challenge(selected, responses, trace):
    """Use the production evidence consumers, including full multiplicity."""
    complete = next(r for r in responses if r['id'] == 'r-signed-cap-20')
    require(complete['dynamic'] == 20 and complete['outstanding'] and trace, 'missing positive control')
    checks = []
    def detect(name, check, *args):
        try:
            check(*args)
        except ValueError:
            checks.append(dict(id='custody-'+name, family='policy-custody', outcome='integrity-detection'))
        else:
            raise ValueError('surviving evidence substitution: '+name)
    for key in ('contractDigest', 'sourceSha256', 'roles', 'claims'):
        value = selected[key]
        changed = ('0' if value[0] != '0' else '1') + value[1:]
        detect(key.lower(), require_identity, selected, dict(selected, **{key:changed}))
    foreign = deepcopy(selected)
    binaries = foreign['executables']
    binaries['probe'], binaries['native'] = binaries['native'], binaries['probe']
    detect('executables', require_identity, selected, foreign)
    for name, copy in [('omit-positive',[]), ('obligations',[dict(complete,outstanding=[])]),
                       ('substitute',[dict(complete,id='r-signed-single')]), ('duplicate',[complete,complete]),
                       ('foreign',[dict(complete,published={})])]:
        detect(name, compare, [complete], copy, 'result')
    for name, copy in [('no-exchange',[]), ('copied-exchange',[trace[0],trace[0]]),
                       ('foreign-exchange',[dict(trace[0], request={})])]:
        detect(name, compare, [trace[0]], copy, 'exchange')
    missing = deepcopy(complete)
    missing['providers']['pq'][0]['events'].pop()
    detect('dropped-repeated-verification', compare, [complete], [missing], 'result')
    by_id = {r['id']:r for r in responses}
    for v in (5, 6):
        spend = by_id[f'r-v{v}-p2sh']
        detect(f'omit-v{v}-p2sh', compare, [spend], [dict(spend,p2sh=0,total=0)], 'result')
    for name, kind, expected_replies in [('legacy-negative','legacy',[False]),
                                          ('pq-negative-second','pq',[True,False])]:
        failed = by_id['r-'+name]
        attempts = failed['providers'][kind]
        answers = [e['accepted'] if kind == 'pq' else e['result'] for r in attempts for e in r['events']
                   if e.get('operation',e.get('kind'))=='verify']
        require(equal(answers,expected_replies) and 'total' not in failed and 'outstanding' not in failed,
                name + ': negative native verification was not reached')
        changed = deepcopy(failed)
        changed['providers'][kind].pop()
        detect(name+'-lost-failure', compare, [failed], [changed], 'result')
        detect(name+'-certified-prefix', compare, [failed], [dict(failed,total=0)], 'result')
    negative = next(x for x in trace if x.get('accepted') is False)
    detect('changed-negative-reply', compare, [negative], [dict(negative,accepted=True)], 'exchange')
    return checks


def readback(directory, rows, selected, reviewed):
    probes = rows + cases.continuations(rows)
    compare((q for _,_,q,_ in probes), read_frames(directory/'requests.jsonl'), 'request')
    inventories = []
    responses, trace = expected(probes, selected['executables']['native']['sha256'], selected['lock'], inventories)
    compare(inventories, read_frames(directory/'inputs.jsonl'), 'resolved inputs')
    index = {r['id']:r for r in responses}
    for name, fields in reviewed.items():
        require(all(k in index[name] and equal(index[name][k],v) for k,v in fields.items()),
                name + ': wrong reviewed distinction')
    compare(responses, read_frames(directory/'expected.jsonl'), 'reference')
    compare(responses, read_frames(directory/'responses.jsonl'), 'probe')
    compare(trace, read_frames(directory/'exchanges.jsonl'), 'exchange')
    outcomes = [dict(id=i, family='policy-'+f, outcome=e['stage']+':'+e['code']) for i,f,_,e in probes]
    return outcomes + challenge(selected, responses, trace), dict(
        providerCalls=len(trace), successes=sum(r['stage']=='complete' for r in responses),
        stages=dict(Counter(r['stage'] for r in responses)),
        primary=len(rows), continuations=len(probes)-len(rows),
        scriptRefusals=dict(Counter(r['code']+':'+r['reason'] for r in responses if 'reason' in r)),
        pqVerifications=sum('accepted' in x for x in trace),
        pqNegative=sum(x.get('accepted') is False for x in trace),
        legacyNegative=sum(event['kind']=='verify' and not event['result'] for r in responses
                           for row in r.get('providers',{}).get('legacy',[]) for event in row['events']),
        legacyVerifications=sum(event['kind']=='verify' for r in responses
                                for row in r.get('providers',{}).get('legacy',[]) for event in row['events']))
