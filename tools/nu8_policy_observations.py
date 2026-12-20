"""Reconstruct the complete NU8 policy probe observations without running Lean."""
from collections import Counter
from copy import deepcopy

import nu8_policy_cases as cases
import script_sigops_reference as sigops
import v7_block_reference as block
import v7_legacy_reference as legacy
import v7_pq_reference as pq
from review_transport import require
from v7_digest_json import equal, loads
from v7_pq_observations import exchanges

PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
REVISION = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'


def expected(rows, binary, lock):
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
        left, right = legacy.expected(request), pq.expected(request)
        require('coverage' in left and 'coverage' in right and equal(left['proposal'], right['proposal']) and
                equal(result['published'], right['parent']) and equal(request['context'], cut),
                ident + ': reference resolver or transparent replay did not complete')
        if q['mode'] == 'provider-fail':
            require(any(r['events'] for r in right['coverage']), ident + ': provider not reached')
            result['detail'] = 'identity'
            continue
        trace.extend(exchanges([(ident, family, request)], [right], binary, lock))
        result['providers'] = {'legacy':left['coverage'], 'pq':right['coverage']}
        observations = right['coverage']
        redeems = (sigops.redeem(bytes.fromhex(r['unlock']), bytes.fromhex(r['lock'])) for r in left['coverage'])
        cost = dict(p2sh=sum(r['count'] for r in redeems if r), pq=sum(r['sigops'] for r in observations),
                    dynamic=sum(r['dynamic'] for r in observations),
                    covered=sum(r['stop']-r['start'] for r in observations))
        require(all(k not in authored or authored[k] == v for k,v in cost.items()), ident + ': authored resource')
        require(events is None or events == cost['dynamic'], ident + ': wrong number of reached verifications')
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
    return checks


def readback(directory, rows, selected):
    probes = rows + cases.continuations(rows)
    compare((q for _,_,q,_ in probes), read_frames(directory/'requests.jsonl'), 'request')
    responses, trace = expected(probes, selected['executables']['native']['sha256'], selected['lock'])
    compare(responses, read_frames(directory/'expected.jsonl'), 'reference')
    compare(responses, read_frames(directory/'responses.jsonl'), 'probe')
    compare(trace, read_frames(directory/'exchanges.jsonl'), 'exchange')
    outcomes = [dict(id=i, family='policy-'+f, outcome=e['stage']+':'+e['code']) for i,f,_,e in probes]
    return outcomes + challenge(selected, responses, trace), dict(
        providerCalls=len(trace), successes=sum(r['stage']=='complete' for r in responses),
        stages=dict(Counter(r['stage'] for r in responses)),
        legacyVerifications=sum(event['kind']=='verify' for r in responses
                                for row in r.get('providers',{}).get('legacy',[]) for event in row['events']))
