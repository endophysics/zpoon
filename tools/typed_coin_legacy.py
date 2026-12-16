"""Reuse a pinned old-format projection and six original native input observations.

The V4 outputs become a supplied snapshot. Keep the two consumer intervals and
occurrence numbers but replace the first two transactions for the research cut.
The old implementations did not execute this new batch or authorize NU8.
"""
from copy import deepcopy
from hashlib import sha256

from review_transport import require
from v7_digest_json import equal, load
import typed_coin_cases as corpus

FIXTURE = 'fixtures/typed-coins/legacy.json'
IDENT = 'legacy-native-overlap'


def wire_hash(display):
    return bytes.fromhex(display)[::-1].hex()


def request(root, rows):
    witness = load(root / FIXTURE)
    projection = witness['projection']
    block = projection['response']['block']
    raw = projection['request']['rawBlock']
    require(projection['request']['command'] == 'project' and projection['response']['outcome'] == 'ok'
            and sha256(bytes.fromhex(raw)).hexdigest() == block['rawSha256']
            and len(raw) == block['rawSize'] * 2, 'native projection source differs')
    _, creator, v5, v6 = block['transactions']
    require([creator['version'], v5['version'], v6['version']] == [4, 5, 6], 'legacy source versions')
    batch = deepcopy(next(q for _, q in rows if q['id'] == 'digest-coupled'))
    batch['id'] = IDENT
    batch['balances'][0] = '250000100'
    require(batch['context']['profile'] == witness['profileSha256'], 'legacy profile changed')
    for i, out in enumerate(creator['outputs']):
        coin = {'hash': wire_hash(creator['hash']), 'index': str(i), 'kind': 'legacy',
                'script': out['scriptPubKey'], 'value': str(out['value']), 'version': '4',
                'coinbase': False, 'created': '478', 'creator': None}
        batch['entries'].append(corpus._entry(coin))
    observations = iter(witness['observer']['observations'])
    start = block['rawSize'] - v5['rawSize'] - v6['rawSize']
    for n, tx in enumerate((v5, v6), 2):
        stop = start + tx['rawSize']
        previous = [creator['outputs'][i['index']] for i in tx['inputs']]
        for j, site in enumerate(tx['inputs']):
            observation = next(observations, None)
            require(observation is not None, 'missing native input')
            ident = f'fork-valid-{n}-{j}'
            req = dict(id=ident, sourceHex=raw, start=start, limit=stop, occurrence=n, inputIndex=j,
                       upgrade='nu6_3', previousOutputs=previous)
            reply = dict(id=ident, source=dict(start=start, stop=stop, occurrence=n, wireHex=raw[2*start:2*stop]),
                         inputIndex=j, previousOutputs=previous, upgrade='nu6_3', branch=tx['consensusBranchId'],
                         sequence=site['sequence'], unlock=site['scriptSig'], lock=previous[j]['scriptPubKey'],
                         lockTime=tx['lockTime'], outputCount=len(tx['outputs']), status='ok', valid=True, error=None)
            require(site['prevHash'] == creator['hash'] and equal(observation, dict(request=req, response=reply, events=[])),
                    'native original input association: ' + ident)
        corpus._add(batch, {'bytes': raw, 'start': str(start), 'limit': str(stop)})
        start = stop
    require(next(observations, None) is None, 'extra native input')
    return batch


def compare(root, actual):
    witness = load(root / FIXTURE)
    _, creator, v5, v6 = witness['projection']['response']['block']['transactions']
    for n, tx in enumerate((v5, v6), 2):
        row = actual['rows'][n]
        inputs = [(wire_hash(i['prevHash']), str(i['index']), creator['outputs'][i['index']]) for i in tx['inputs']]
        spent = [(c['hash'], c['index'], {'value': int(c['value']), 'scriptPubKey': c['script']}) for c in row['spent']]
        outputs = [{'value': int(c['value']), 'scriptPubKey': c['script']} for c in row['created']]
        require(row['version'] == str(tx['version']) and row['txid'] == wire_hash(tx['hash']) and
                equal(inputs, spent) and equal(tx['outputs'], outputs) and
                row['flows'][0] == [str(sum(x['value'] for _, _, x in inputs)), str(sum(x['value'] for x in outputs))],
                'wrong legacy native overlap at ' + str(n))
