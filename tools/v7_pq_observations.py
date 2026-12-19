"""Reconstruct all request and result fields, not just successful input counts."""
from copy import deepcopy

from observations import canonical_hash
from review_transport import require, digest
import typed_coin_reference as coins
from v7_digest_json import encoded, equal, load, loads
import v7_pq_bonsai as bonsai
import v7_pq_cases as cases
import v7_pq_mutations as mutations
import v7_pq_reference as reference

PARAMETERS = ('edf0bd5e5b93b2839f6da2094599800ae7c964a6c3e366dc357a8a1d2bce8907'
              'b64afd357038e3baad5daeba66cb9a457399ce166d23bcb9a26c48f7df1a3e8a')
CONTROLS = 'fixtures/v7-pq/controls.json'
FIXTURES = 'fixtures/v7-pq/signatures.json'
LOCK = 'crates/bonsai-native/Cargo.lock'
SCENARIO = 'scenario:experimental-v7-pq'


def frames(values):
    return b''.join(map(encoded, values))


def read_frames(path):
    data = path.read_bytes()
    require(data.endswith(b'\n'), 'truncated or missing frames: ' + path.name)
    return [loads(line) for line in data[:-1].split(b'\n')]


def controls(root, rows, expected):
    targets = [dict(t, eventPrefix=canonical_hash(t['eventPrefix']))
               for t in cases.refusal_inventory(rows, expected)]
    return {'revision': bonsai.REVISION, 'parameters': PARAMETERS, 'lock': digest(root / LOCK),
            'refusals': targets,
            'fixtures': digest(root / FIXTURES), 'cases': [
                {'id': ident, 'family': family, 'request': canonical_hash(q), 'response': canonical_hash(r)}
                for (ident, family, q), r in zip(rows, expected, strict=True)]}


def selection(root):
    scenario = next(s for s in load(root / 'requirements/model.json')['scenarios'] if s['id'] == SCENARIO)
    require(digest(root / CONTROLS) == scenario['pq_controls_sha256'] and
            equal(scenario['pq_mutations'], mutations.inventory()), 'wrong reviewed PQ inventory')
    require(digest(root / FIXTURES) == digest(cases.FIXTURES), 'different signed fixtures')
    rows = cases.rows()
    expected = [reference.expected(q) for _, _, q in rows]
    require(equal(controls(root, rows, expected), load(root / CONTROLS)), 'unreviewed PQ case change')
    require(len({i for i, _, _ in rows}) == len(rows) and all(q['id'] == i for i, _, q in rows),
            'case identity mismatch')
    by_id = dict(zip((i for i, _, _ in rows), expected, strict=True))
    fixtures = load(root / FIXTURES)
    require(fixtures['provenance']['revision'] == bonsai.REVISION, 'fixture revision')
    for kind, fixture in fixtures['cases'].items():
        result = by_id['pq-signed-' + kind]
        events = records(result)
        require(fixture['context'] == (b'ZcashX' if kind == 'wrong-context' else b'ZcashT').hex() and
                fixture['messages'] == [r['message'] for r in events], 'different signed message: ' + kind)
        require(fixture['expectedScript'] is (result.get('scope') == 'conditional-pq') and
                fixture['expectedCheck'] is (kind != 'wrong-context'), 'wrong signed outcome: ' + kind)
        if kind == 'threshold':
            require(fixture['key'] != fixture['secondKey'] and len(events[0]['events']) == 2,
                    'missing two-key threshold')
        signatures = fixture['signatures']
        for index, record in enumerate(events):
            require(record['events'], 'missing signed check: ' + kind)
            for position, event in enumerate(record['events']):
                key = fixture['secondKey'] if kind == 'threshold' and position == 1 else fixture['key']
                signature = signatures[position if kind == 'threshold' else index]
                require(event['key'] == key and event['signature'] == signature and
                        event['accepted'] is fixture['expectedCheck'], 'wrong signed observation: ' + kind)
        for index, signature in enumerate(signatures):
            key = fixture['secondKey'] if kind == 'threshold' and index == 1 else fixture['key']
            message = fixture['messages'][0 if kind == 'threshold' else index]
            require(bonsai.verify(bytes.fromhex(key), bytes.fromhex(message),
                                  bytes.fromhex(fixture['context']), bytes.fromhex(signature)),
                    'fixture not signed under its recorded context: ' + kind)
    return scenario, rows, expected


def records(response):
    return response.get('coverage', response.get('attempts', []))


def exchanges(rows, expected, binary, lock):
    """Independent reference for the driver's private binding and worker requests."""
    result = []
    for (ident, _, q), response in zip(rows, expected, strict=True):
        if not any(r['events'] for r in records(response)):
            continue
        normalized = deepcopy(q)
        for tx in normalized['transactions']:
            tx['selection'] = None
        proposal = coins.expected(normalized)
        for r in records(response):
            j, i = r['occurrence'], r['index']
            coin = [c for c in proposal['rows'][j]['spent'] if c['kind'] == 'pq'][i]
            source = q['transactions'][j]['source']
            require(bytes.fromhex(source['bytes'])[r['start']:r['stop']].hex() == r['script'],
                    ident + ': wrong original script')
            ordinal = 0
            for e in r['events']:
                require(e['ordinal'] == ordinal, ident + ': wrong dynamic ordinal')
                binding = dict(id=ident, epoch=q['epoch'], job=q['job'], cut=q['context'], kind='pq',
                               occurrence=j, source=source, index=i, coin=coin, body=r['body'],
                               span=[str(r['start']), str(r['stop'])], lockTime=r['lockTime'],
                               sequence=r['sequence'], sighashVariant=0, revision=bonsai.REVISION,
                               parameterHash=PARAMETERS, binarySha256=binary, lockSha256=lock,
                               pc=e['pc'], opcode=e['opcode'], ordinal=ordinal)
                request = dict(binding=binding, operation=e['operation'])
                if e['operation'] == 'verify':
                    ordinal += 1
                    request.update(key=e['key'], signature=e['signature'], message=r['message'],
                                   context=b'ZcashT'.hex())
                    result.append(dict(request=request, accepted=e['accepted']))
                else:
                    request.update(input=e['input'])
                    result.append(dict(request=request, output=e['output']))
            require(ordinal == r['dynamic'], ident + ': wrong dynamic count')
    return result


def compare(rows, expected, actual, wanted, replies):
    require(len(rows) == len(actual) == len(expected), 'response cardinality')
    result = []
    for (ident, family, _), target, observed in zip(rows, expected, actual, strict=True):
        require(equal(target, observed), ident + ': different execution or proposal')
        result.append((ident, 'pq-' + family, target.get('error', 'conditional-pq')))
    require(len(wanted) == len(replies), 'native cardinality')
    for i, (target, observed) in enumerate(zip(wanted, replies, strict=True)):
        require(equal(target, observed), f'native exchange {i}: association or verdict')
    positives = {r['request']['binding']['id'] for r in replies if r.get('accepted') is True}
    require({'pq-signed-single', 'pq-signed-mixed', 'pq-signed-threshold', 'pq-signed-repeated',
             'pq-signed-two-pq', 'pq-signed-cap-20'} <= positives, 'missing native transaction positives')
    return result


def vectors(record, replies):
    """Compare every KAT/challenge and distinct transaction verification tuple.

    Tuple deduplication applies only to transaction observations in this algorithm
    lane, after the separate occurrence-by-occurrence native comparison. All KAT
    and challenge identities are retained even if their input tuples coincide.
    """
    selected = [(r['id'], r['request'], r['reply']['accepted'])
                for r in record['cases'] + record['challenges']]
    seen = set()
    for observed in replies:
        req = observed['request']
        if req['operation'] != 'verify':
            continue
        key = tuple(req[k] for k in ('key', 'message', 'context', 'signature'))
        if key not in seen:
            seen.add(key)
            b = req['binding']
            selected.append((f"{b['id']}-{b['index']}-{b['ordinal']}", req, observed['accepted']))
    requests, expected = [], []
    for ident, req, verdict in selected:
        fields = {k: req[k] for k in ('key', 'message', 'context', 'signature')}
        calls = []
        trace = bonsai.inspect(*(bytes.fromhex(v) for v in fields.values()), calls)
        require(trace['accepted'] is verdict, ident + ': native/model verdict mismatch')
        requests.append(dict(id=ident, **fields, calls=[[x.hex() for x in c] for c in dict.fromkeys(calls)]))
        stage = trace['stage']
        if stage == 'width':
            stage = ('key-width' if len(bytes.fromhex(fields['key'])) != 40 else
                     'signature-width' if len(bytes.fromhex(fields['signature'])) != 7812 else 'context')
        result = dict(id=ident, stage=stage, accepted=verdict)
        if trace['stage'] != 'width':
            result.update(prefix=trace['prefix'], digest=trace['digest'], indices=trace['fors_leaves'],
                          position=trace['hypertree_index'], fors=trace['fors_public_key'],
                          layers=[dict(digitHash=layer['digit_hash'],
                                       digitsOK=not layer['leading'] and layer['sum'] == 232,
                                       **({'root': layer['root']} if 'root' in layer else {}))
                                  for layer in trace['layers']])
        expected.append(result)
    return requests, expected


def challenge(root, rows, expected, actual, wanted, replies, selected):
    """Challenge the real readback predicates, one change at a time."""
    killed = []
    def reject(name, check):
        try:
            check()
        except ValueError:
            killed.append(('evidence-' + name, 'pq-evidence', 'rejected'))
        else:
            raise ValueError('evidence substitution survived: ' + name)

    index = {i: k for k, (i, _, _) in enumerate(rows)}
    def execution(tag, case, mutate):
        k = index[case]
        changed = actual.copy()
        changed[k] = deepcopy(actual[k])
        mutate(changed[k])
        reject(tag, lambda: compare(rows, expected, changed, wanted, replies))
    execution('input', 'pq-signed-two-pq', lambda r: r['coverage'].pop(0))
    execution('check', 'pq-signed-repeated', lambda r: r['coverage'][0]['events'].pop(0))
    execution('body', 'pq-signed-single', lambda r: r['coverage'][0].pop('body'))
    execution('message', 'pq-signed-single', lambda r: r['coverage'][0].pop('message'))
    execution('classification', 'pq-invalid-not', lambda r: r.update(error='provider'))
    execution('missing-stage', 'pq-if-63-invalid', lambda r: r['attempts'][0].pop('failure'))
    execution('wrong-stage', 'pq-if-63-invalid', lambda r: r['attempts'][0].update(
        failure=dict(phase='final', reason='falseTop', pc=None)))
    execution('wrong-pc', 'pq-late-refusal', lambda r: r['attempts'][0]['failure'].update(pc=41))
    execution('wrong-prefix', 'pq-late-refusal', lambda r: r['attempts'][0]['events'].pop(0))
    reject('native-positive', lambda: compare(rows, expected, actual, wanted,
                                             [r for r in replies if r.get('accepted') is not True]))
    k = next(i for i, r in enumerate(replies) if r.get('accepted') is True)
    for field in ('parameterHash', 'revision', 'binarySha256', 'lockSha256', 'ordinal', 'index'):
        changed = replies.copy()
        changed[k] = deepcopy(changed[k])
        changed[k]['request']['binding'][field] = None
        reject(field.lower(), lambda: compare(rows, expected, actual, wanted, changed))
    changed = rows.copy()
    a, b = index['pq-signed-single'], index['pq-no-check']
    changed[a] = (rows[a][0], rows[b][1], rows[a][2])
    changed[b] = (rows[b][0], rows[a][1], rows[b][2])
    reject('family', lambda: require(equal(controls(root, changed, expected), load(root / CONTROLS)), 'family'))
    reject('closure', lambda: check_selection(selected, dict(selected, sourceSha256='00'*32)))
    return killed


def check_selection(expected, actual):
    require(equal(expected, actual), 'stale source, tool or binary selection')
