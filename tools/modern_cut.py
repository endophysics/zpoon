"""Complete typed cut and changing pool coordinates for the configured boundary.

Input credit: the configured runner's H599 captured inventory, transcribed
independent candidate projections for H601/602, and its separately produced
Ironwood frontiers/sets. These are not observations from the modern adapter.
The fixture producer and SDK can share underlying cryptographic primitives.
The exact full parent/child relation is checked externally by modern_boundary.
"""
import gzip
import json
from modern_history import activation_coinbase
import zip229_reference


def display(raw):
    return bytes.fromhex(raw)[::-1].hex()


def _coin(c):
    payload = dict(kind=c['kind'], value=int(c['value']))
    if c['kind'] == 'legacy':
        payload.update(scriptPubKey=c['script'])
    else:
        payload.update(commitment=display(c['commitment']), format=int(c['format']), scheme=int(c['scheme']))
    return dict(hash=display(c['hash']), index=int(c['index']), payload=payload, coinbase=c['coinbase'],
                version=int(c['version']), created=int(c['created']),
                creator=None if c['creator'] is None else int(c['creator']))


def _rows(root, height):
    if height == 600:
        txid = display(zip229_reference.txid_tree(zip229_reference.parse(activation_coinbase(root)))['digest'])
        coin = dict(hash=txid, index=0, coinbase=True, created=600, version=6, creator=0,
                    payload=dict(kind='legacy', value=104166687, scriptPubKey='51'))
        return [dict(hash=txid, version=6, coinbase=True, spent=[], created=[coin])], 0, 0
    projection = json.loads((root / f'fixtures/modern/h{height}-flow.json').read_bytes())
    economic = projection['economics']
    rows = [dict(hash=display(row['txid']), version=row['version'], coinbase=row['coinbase'],
                 created=list(map(_coin, row['created'])), spent=list(map(_coin, row['spent'])))
            for row in projection['rows']]
    return rows, economic['grossFees'], economic['voluntary']


def _key(coin):
    return coin['hash'], coin['index']


def cases(root):
    base = root / 'fixtures/modern'
    with gzip.open(base / 'h599-cut.json.gz') as f:
        parent = json.load(f)
    for height in range(600, 603):
        req = dict(parent, block=(base / f'h{height}.raw').read_bytes().hex(), height=height)
        rows, fees, voluntary = _rows(root, height)
        inventory = {_key(c): c for c in parent['coins']}
        if len(inventory) != len(parent['coins']):
            raise ValueError('duplicate supplied coin')
        for ordinal, row in enumerate(rows):
            for spent in row['spent']:
                if inventory.pop(_key(spent)) != spent:
                    raise ValueError('wrong source spent coin')
            for created in row['created']:
                if created['creator'] != ordinal or _key(created) in inventory:
                    raise ValueError('wrong creator or duplicate output')
                inventory[_key(created)] = created
        coins = [dict(inventory[k], creator=None) for k in sorted(inventory)]
        balances = parent['balances'].copy()
        balances[0] += sum(c['payload']['value'] for c in coins) - sum(c['payload']['value'] for c in parent['coins'])
        additional = (balances[6] * (6931680000 // 864) + 9999999999) // 10000000000
        balances[6] += fees * 6 // 10 + voluntary - additional
        pools = ({k: parent[k] for k in ('ironwood', 'anchors', 'nullifiers')} if height == 600 else
                 json.loads((base / f'h{height}-ironwood.json').read_bytes()))
        balances[5] = pools['ironwood']['valueBalance']
        history = json.loads((base / f'h{height}-history.json').read_bytes())
        if pools['ironwood']['root'] != history['roots'][2]:
            raise ValueError('wrong candidate history pool root')
        parent = dict(pools, tip=history['blockHash'], balances=balances, coins=coins)
        if height == 601:
            yield 'unlinked', dict(req, tip='00' * 32), {'status': 'precondition', 'stage': 'link'}
            wrong = dict(req, ironwood=dict(req['ironwood'], root='00' * 32))
            yield 'wrong-tree', wrong, {'status': 'precondition', 'stage': 'frontier'}
        if height == 602:
            missing = dict(req, coins=[coin for coin in req['coins'] if coin['payload']['kind'] != 'pq'])
            yield 'missing-pq', missing, {'status': 'precondition', 'stage': 'missing-coin'}
        yield f'mixed-{height}', req, dict(parent, status='ok', rows=rows, fees=fees,
                                           subsidy=104166666 + additional, minerClaim=True)
