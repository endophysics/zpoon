"""Require typed success and accounting refusal on one original transaction occurrence."""
import json

import fees_cases as corpus
from observations import canonical_hash
from v7_handoff import require
from v7_reference import compare
import v7_transparent_reference as oracle

# Legacy inputs, PQ inputs, shared outputs in wire order. Separate from the generator.
SHAPES = {
    'bound-transparent-legacy-output': (0, 0, ['legacy']),
    'bound-transparent-pq-output': (0, 0, ['pq']),
    'bound-transparent-pq-input': (0, 1, []),
    'bound-transparent-mixed-inputs': (1, 1, []),
}
HEALTHY = 'bound-witness-a'
LABEL = 'fees-transparent'


def sequence(rows):
    indices = [i for i, row in enumerate(rows) if row['family'] == 'transparent-body']
    require([rows[i]['id'] for i in indices] == list(SHAPES), 'missing or reordered transparent fee cases')
    start = indices[0]
    batch = rows[start:start + len(SHAPES) + 1]
    require([r['id'] for r in batch] == [*SHAPES, HEALTHY], 'missing adjacent healthy fee continuation')
    return start, batch


def queries(rows):
    _, batch = sequence(rows)
    return [{**row['request']['transactions'][1]['source'], 'budget': corpus.transparent.BUDGET}
            for row in batch[:-1]]


def check(rows, requests, projections, replies):
    """Both callers bind rows and replies to the entire single fee invocation."""
    start, batch = sequence(rows)
    require(compare(requests, queries(rows)), 'different transparent source window or budget')
    require(len(projections) == len(SHAPES), 'missing transparent projections')
    require(len(replies) == len(rows), 'incomplete fee session')
    manifest = json.loads(corpus.FIXTURE.read_bytes())
    require(corpus.inventory(batch) == manifest['requests'][start:start + len(batch)], 'changed fee boundary inputs')
    expected = [{**row, 'request': request, 'expected': oracle.observe(request)}
                for row, request in zip(batch[:-1], requests, strict=True)]
    require(corpus.inventory(expected) == manifest['transparent'], 'transparent reference drift')
    observations = []
    for i, (row, actual) in enumerate(zip(expected, projections, strict=True)):
        name = row['id']
        require(compare(row['expected'], actual), f'{name}: incorrect transparent projection')
        body = actual.get('transparent', {})
        require(body.get('status') == 'projected' and body['variant'] == '0' and
                (len(body['inputs']), len(body['pqInputs']), [o['kind'] for o in body['outputs']]) == SHAPES[name],
                f'{name}: wrong transparent composition')
        require(compare(replies[start + i], {'error': 'transparent'}), f'{name}: expected transparent refusal')
        tx = batch[i]['request']['transactions'][1]
        observations.append({'id': name, 'feeIndex': start + i, 'ordinal': tx['ordinal'],
                             'windowSha256': canonical_hash(tx['source']),
                             'projectionRequestSha256': canonical_hash(row['request']),
                             'projectionSha256': canonical_hash(actual), 'outcome': 'transparent'})
    healthy = batch[-1]
    index = start + len(SHAPES)
    require(healthy['expected'].get('scope') == 'conditional-accounting' and
            compare(replies[index], healthy['expected']), 'wrong healthy fee continuation')
    observations.append({'id': HEALTHY, 'feeIndex': index, 'outcome': 'conditional-accounting'})
    for item, row in zip(observations, batch, strict=True):
        item.update(feeRequestSha256=canonical_hash(row['request']),
                    feeResponseSha256=canonical_hash(replies[item['feeIndex']]))
    return observations
