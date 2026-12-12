"""Independent, byte-derived ZIP 219 component oracle (not a validator)."""
import re

import v5_cases
import v6_reference
import v7_reference
import v7_shielded_reference

MAX_MONEY = 2100000000000000
U32 = (1 << 32) - 1


def _decimal(value, signed=False):
    pattern = r'-?(0|[1-9][0-9]*)' if signed else r'(0|[1-9][0-9]*)'
    if not isinstance(value, str) or not re.fullmatch(pattern, value):
        raise ValueError('noncanonical decimal')
    return int(value)


def _facts(source):
    rawhex = source['bytes']
    if not isinstance(rawhex, str) or not re.fullmatch(r'(?:[0-9a-f]{2})*', rawhex):
        return 'malformed'
    data = bytes.fromhex(rawhex)
    try:
        start, limit = _decimal(source['start']), _decimal(source['limit'])
    except (KeyError, ValueError, TypeError):
        return 'malformed'
    if not 0 <= start <= limit <= len(data) or limit - start < 4:
        return 'malformed'
    word = int.from_bytes(data[start:start+4], 'little')
    if word not in (0x80000005, 0x80000006, 0x80000007):
        return 'unsupportedFormat'
    if limit - start < 8:
        return 'malformed'
    group = int.from_bytes(data[start+4:start+8], 'little')
    if group != {0x80000005: 0x26a7270a, 0x80000006: 0xd884b698, 0x80000007: 0x8787a320}[word]:
        return 'malformed'
    if word != 0x80000007:
        try:
            view = (v5_cases.parse_v5 if word == 0x80000005 else v6_reference.parse_v6)(data, start, limit)
        except (ValueError, v6_reference.ReferenceError):
            return 'malformed'
        if view['stop'] != limit:
            return 'malformed'
        sap = view['sapling']; inputs = view['transparent']['inputs']
        coinbase = len(inputs) == 1 and inputs[0]['previousHash']['wireHex'] == '00' * 32 and inputs[0]['previousIndex']['value'] == U32
        physical = sap['valueBalance']['value'] if sap['valueBalance'] is not None else None
        return {'version': str(word & 0x7fffffff), 'branch': str(view['branchId']['value']),
                'present': physical is not None, 'physical': None if physical is None else str(physical),
                'balance': str(physical if physical is not None else 0), 'spends': str(sap['spendCount']['value']),
                'outputs': str(sap['outputCount']['value']), 'coinbase': coinbase, 'legacyInputs': str(len(inputs))}
    # Budgets derived from the bounded cursor: no count or payload can exceed it.
    size = limit - start
    budget = {k: str(size) for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')}
    req = {**source, 'op': 'exact', 'queries': [], 'budget': budget}
    env = v7_reference.observe(req)
    if 'error' in env:
        return 'resource' if env['error'] == 'resourceRefused' else 'malformed'
    value = env['value']
    selected = [[entry for entry in value[k] if entry[0] == '2'] for k in ('deltas', 'effects', 'auths')]
    if any(entry[1] != '0' for entries in selected for entry in entries):
        return 'unsupportedSapling'
    coinbase = any(entry[0] == '1' for entry in value['effects'])
    # Non-target payloads are intentionally opaque. Run the independent shielded
    # payload reader on a canonical target-only envelope, retaining exact payloads.
    filtered = {'header': value['header'], 'deltas': selected[0], 'effects': selected[1], 'auths': selected[2]}
    target = v7_reference.encode(filtered)
    checked = v7_shielded_reference.observe({'bytes': target.hex(), 'start': '0', 'limit': str(len(target)), 'budget': budget})
    if 'error' in checked:
        return 'resource' if checked['error'] == 'resourceRefused' else 'malformed'
    pool = checked['pools'][0]
    present = pool['status'] == 'projected'
    physical = selected[0][0][2] if selected[0] else None
    return {'version': '7', 'branch': value['header'][2], 'present': present,
            'physical': physical, 'balance': physical if physical is not None else '0',
            'spends': str(len(pool['spends'])) if present else '0',
            'outputs': str(len(pool['outputs'])) if present else '0',
            'coinbase': coinbase, 'legacyInputs': None}


def observe(req):
    try:
        activation = None if req['activation'] is None else _decimal(req['activation'])
        if activation is not None and not 480 < activation <= U32:
            return {'error': 'invalidDeployment'}
    except (KeyError, ValueError, TypeError):
        return {'error': 'invalidDeployment'}
    try:
        parent, candidate = _decimal(req['parent']), _decimal(req['candidate'])
        if not (0 <= parent <= U32 and 0 <= candidate <= U32 and candidate == parent + 1):
            return {'error': 'unresolvedCandidate'}
    except (KeyError, ValueError, TypeError):
        return {'error': 'unresolvedCandidate'}
    active = activation is not None and candidate >= activation
    rows = []
    for ordinal, source in enumerate(req['transactions']):
        facts = _facts(source)
        row = {'ordinal': str(ordinal), 'source': source}
        if isinstance(facts, str):
            row['error'] = facts
        else:
            b = int(facts['balance'])
            decision = ('inactive' if not active else 'negative' if b < 0 else
                        'coinbaseOutputs' if facts['coinbase'] and int(facts['outputs']) else 'allowed')
            row.update(facts=facts, decision=decision, delta=str(-b))
        rows.append(row)
    amount = None
    if all('facts' in row and row['decision'] not in ('negative', 'coinbaseOutputs') for row in rows):
        balance = _decimal(req['balance'], signed=True)
        if not 0 <= balance <= MAX_MONEY:
            amount = {'error': 'parentRange'}
        else:
            amounts = []
            for row in rows:
                delta = int(row['delta'])
                if not -MAX_MONEY <= delta <= MAX_MONEY:
                    amount = {'error': 'operandRange', 'ordinal': row['ordinal']}; break
                balance += delta
                if not 0 <= balance <= MAX_MONEY:
                    amount = {'error': 'poolRange', 'ordinal': row['ordinal']}; break
                amounts.append(str(balance))
            else:
                amount = {'balances': amounts}
    return {'active': active, 'transactions': rows, 'amount': amount}
