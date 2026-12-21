"""Independent bounded ZIP 248/2002/233 accounting reference, not a validator.

The envelope reader is the neutral, independently authored ZIP 248 reader. No
candidate extractor, candidate result, or native V7 implementation is used.
"""
from __future__ import annotations

import re

import v7_reference as wire
import v7_shielded_reference as shielded
import v5_cases
import v6_reference as legacy

MAX_MONEY = 2_100_000_000_000_000


class Invalid(ValueError):
    pass


def coinbase(payload, maximum=MAX_MONEY):
    """Read the complete economic payload, including the uninterpreted tail."""
    data = bytes.fromhex(payload)
    pos = 0

    def take(n):
        nonlocal pos
        if n > len(data) - pos:
            raise Invalid('coinbase framing')
        result = data[pos:pos+n]
        pos += n
        return result

    def compact():
        tag = take(1)[0]
        if tag < 253:
            return tag
        width, minimum = {253: (2, 253), 254: (4, 65536), 255: (8, 4294967296)}[tag]
        n = int.from_bytes(take(width), 'little')
        if n < minimum:
            raise Invalid('coinbase noncanonical compact')
        return n

    height = int.from_bytes(take(4), 'little')
    subsidy = int.from_bytes(take(8), 'little')
    count = compact()
    if count > (len(data) - pos) // 9:
        raise Invalid('coinbase framing')
    deposits = []
    for _ in range(count):
        key = compact()
        amount = int.from_bytes(take(8), 'little')
        if key not in (0, 1) or (deposits and key <= deposits[-1][0]) or not 1 <= amount <= maximum:
            raise Invalid('coinbase deposit')
        deposits.append((key, amount))
    length = compact()
    if length > 94:
        raise Invalid('coinbase data length')
    miner_data = take(length).hex()
    count = compact()
    if count > 256 or count > (len(data) - pos) // 2:
        raise Invalid('coinbase signals')
    signals = [tuple(take(2)) for _ in range(count)]
    if any(a[0] >= b[0] for a, b in zip(signals, signals[1:])):
        raise Invalid('coinbase signals')
    digest = take(16).hex() if count else None
    if pos != len(data) or not height or subsidy > maximum or sum(v for _, v in deposits) > subsidy:
        raise Invalid('coinbase fields')
    return {'height': height, 'subsidy': subsidy, 'deposits': deposits,
            'data': miner_data, 'signals': signals, 'pollDigest': digest}


def declared(source, maximum=MAX_MONEY, *, check_balance=True):
    """Parse an exact source cursor and check the owned declared-map rules.

    This is deliberately not a source-flow certificate or complete validation.
    """
    size = int(source['limit']) - int(source['start'])
    budget = {k: str(max(0, size)) for k in ('perMap', 'entries', 'payload', 'totalPayload')}
    parsed = wire.observe({**source, 'op': 'exact', 'queries': [], 'budget': budget})
    if 'error' in parsed:
        raise Invalid('envelope ' + parsed['error'])
    value = parsed['value']
    maps = [[(int(t), int(v), body) for t, v, body in value[k]]
            for k in ('deltas', 'effects', 'auths')]
    for role, entries in enumerate(maps):
        for typ, variant, _ in entries:
            if typ > 6 or variant != 0:
                raise Invalid('unavailable bundle')
            if (typ in (5, 6) and role != 0) or (typ == 1 and role == 2):
                raise Invalid('forbidden bundle map')
    deltas = {t: int(body) for t, _, body in maps[0]}
    effects = {t: body for t, _, body in maps[1]}
    auths = {t: body for t, _, body in maps[2]}
    for typ in deltas:
        if typ <= 4 and typ not in effects:
            raise Invalid('missing effect')
    is_coinbase = 1 in effects
    fee_delta, removal_delta = deltas.get(5, 0), deltas.get(6, 0)
    if (fee_delta < 0 if is_coinbase else fee_delta > 0) or abs(fee_delta) > maximum:
        raise Invalid('fee sign or amount')
    if removal_delta > 0 or -removal_delta > maximum:
        raise Invalid('removal sign or amount')
    if check_balance and sum(deltas.values()) != 0:
        raise Invalid('transaction balance')
    return {'coinbase': is_coinbase, 'deltas': deltas,
            'feeDelta': fee_delta, 'fee': 0 if is_coinbase else -fee_delta,
            'removal': -removal_delta, 'effects': effects, 'auths': auths, 'maps': parsed['maps']}


def _number(text, signed=False, bits=64):
    if not isinstance(text, str) or not re.fullmatch(r'0|-?[1-9][0-9]{0,19}', text):
        raise Invalid('transport')
    bound = 1 << (bits - signed)
    if not (-bound if signed else 0) <= int(text) < bound:
        raise Invalid('transport')


def _object(value, keys):
    if not isinstance(value, dict) or value.keys() != keys:
        raise Invalid('transport')


def _array(value, size=None):
    if not isinstance(value, list) or (size is not None and len(value) != size):
        raise Invalid('transport')
    return value


def _hex(value, *, identifier=False):
    if (not isinstance(value, str) or (identifier and len(value) != 64)
            or not re.fullmatch(r'(?:[0-9a-f]{2})*', value)):
        raise Invalid('transport')


def _source(source):
    _object(source, {'bytes', 'start', 'limit'})
    _hex(source['bytes'])
    _number(source['start'])
    _number(source['limit'])


def _previous(previous):
    for prev in _array(previous):
        _object(prev, {'txid', 'index', 'value', 'script', 'created'})
        _hex(prev['txid'], identifier=True)
        _hex(prev['script'])
        _number(prev['created'], bits=32)
        _number(prev['index'], bits=32)
        _number(prev['value'], signed=True)


def _cut(co):
    _object(co, {'profile', 'revision', 'activation', 'maxSubsidy', 'parentId', 'parent', 'height'})
    if not isinstance(co['profile'], str) or not isinstance(co['revision'], str):
        raise Invalid('transport')
    _hex(co['parentId'], identifier=True)
    if co['activation'] is not None:
        _number(co['activation'])
    _number(co['parent'])
    _number(co['height'])
    _number(co['maxSubsidy'], signed=True)


def _transport(request):
    if not isinstance(request, dict) or request.get('mode') not in ('declared', 'legacy', 'bound'):
        raise Invalid('transport')
    if request['mode'] == 'declared':
        _object(request, {'mode', 'source'})
        return _source(request['source'])
    if request['mode'] == 'legacy':
        _object(request, {'mode', 'height', 'source', 'previous'})
        _number(request['height'], bits=32)
        _source(request['source'])
        return _previous(request['previous'])
    _object(request, {'mode', 'context', 'reserve', 'balances', 'funding', 'transactions'})
    _cut(request['context'])
    _number(request['reserve'], signed=True)
    for amount in _array(request['balances'], 7):
        _number(amount, signed=True)
    funding = request['funding']
    if funding is not None:
        _object(funding, {'cut', 'subsidy', 'deposits', 'mechanisms'})
        if not isinstance(funding['mechanisms'], str):
            raise Invalid('transport')
        # An unknown mechanism is unresolved; its fields aren't interpreted.
        if funding['mechanisms'] == 'fees-and-fields-only':
            _cut(funding['cut'])
            _number(funding['subsidy'], signed=True)
            for pair in _array(funding['deposits']):
                key, amount = _array(pair, 2)
                _number(key)
                _number(amount, signed=True)
    for tx in _array(request['transactions']):
        _object(tx, {'ordinal', 'source', 'previous'})
        _source(tx['source'])
        _number(tx['ordinal'])
        _previous(tx['previous'])


def observe(request, *, check_balance=True):
    """Validate transport before interpreting any source or monetary stage."""
    try:
        _transport(request)
    except Invalid:
        return {'error': 'transport'}
    if request['mode'] == 'bound':
        return observe_bound(request)
    if request['mode'] == 'legacy':
        try:
            row = legacy_facts(request['source'], request['previous'], int(request['height']), bound=False)
        except Invalid as exc:
            return {'error': str(exc)}
        return {'scope': 'legacy-observation', 'request': request, **_legacy_fields(row)}
    try:
        value = declared(request['source'], check_balance=check_balance)
    except Invalid as exc:
        reason = str(exc)
        if reason.startswith('envelope '):
            stage = 'framing'
        elif reason in ('unavailable bundle', 'forbidden bundle map', 'missing effect'):
            stage = 'registry'
        elif reason == 'fee sign or amount':
            stage = 'fee'
        elif reason == 'removal sign or amount':
            stage = 'removal'
        else:
            stage = 'balance'
        return {'error': stage}
    records = value['maps'][0]['records']
    entries = list(value['deltas'].items())
    deltas = [[str(t), '0', str(amount), *record['span']]
              for (t, amount), record in zip(entries, records)]
    return {'scope': 'declared-only', 'request': request, 'coinbase': value['coinbase'],
            'deltas': deltas, 'fee': str(value['feeDelta'] if value['coinbase'] else value['fee']),
            'voluntary': str(value['removal'])}


def _legacy_fields(row):
    return {'version': row['version'], 'coinbase': row['coinbase'], 'fee': str(row['fee']),
            'flows': [[str(a), str(b)] for a, b in row['flows']],
            'grossIn': str(row['grossIn']), 'grossOut': str(row['grossOut'])}


def _coinbase_spends(view, version):
    pools = ('orchard', 'ironwood') if version == 6 else ('orchard',)
    return view['sapling']['spendCount']['value'] != 0 or any(
        view[k]['flags'] is not None and view[k]['flags']['value'] & 1 for k in pools)


def legacy_facts(source, previous, height, *, bound):
    """Project legacy source and ordered previous outputs without authenticating them."""
    data = bytes.fromhex(source['bytes'])
    start, limit = int(source['start']), int(source['limit'])
    version = int.from_bytes(data[start:start+4], 'little') & 0x7fffffff
    if version not in (5,6):
        raise Invalid('framing')
    try:
        view = (v5_cases.parse_v5 if version == 5 else legacy.parse_v6)(data,start,limit)
        if view['stop'] != limit:
            raise Invalid('framing')
    except (ValueError, legacy.ReferenceError):
        raise Invalid('framing')
    inputs = view['transparent']['inputs']
    cb = (len(inputs) == 1 and inputs[0]['previousHash']['wireHex'] == '00'*32
          and inputs[0]['previousIndex']['value'] == (1 << 32)-1)
    if len(previous) != (0 if cb else len(inputs)) or (cb and _coinbase_spends(view, version)):
        raise Invalid('previous')
    for inp, prev in zip(inputs,previous):
        if (inp['previousHash']['wireHex'] != prev['txid'] or
                inp['previousIndex']['value'] != int(prev['index']) or int(prev['created']) >= height):
            raise Invalid('previous')
    if len(set((p['txid'], p['index']) for p in previous)) != len(previous):
        raise Invalid('previous')
    amounts = [int(p['value']) for p in previous]
    outputs = [int(p['value']['value']) for p in view['transparent']['outputs']]
    if any(not 0 <= v <= MAX_MONEY for v in amounts + outputs):
        raise Invalid('legacyAmounts')
    release, deposit = sum(amounts), sum(outputs)
    balances = [0 if view[k]['valueBalance'] is None else int(view[k]['valueBalance']['value'])
                for k in ('sapling','orchard')]
    balances.append(0 if version == 5 or view['ironwood']['valueBalance'] is None
                    else int(view['ironwood']['valueBalance']['value']))
    flows = [[release,deposit],[0,0]] + [[max(b,0),max(-b,0)] for b in balances]
    gross_in, gross_out = sum(x[0] for x in flows), sum(x[1] for x in flows)
    fee = 0 if cb else gross_in-gross_out
    if any(not 0 <= x <= MAX_MONEY for x in (gross_in, gross_out, fee)):
        raise Invalid('legacyAmounts')
    if bound and (balances[0] < 0 or cb and view['sapling']['outputCount']['value']):
        raise Invalid('zip219')
    return {'version':str(version),'coinbase':cb,'fee':fee,'flows':flows,
            'grossIn':gross_in,'grossOut':gross_out}


def observe_bound(request, *, changed_rule=None):
    """Independently interpret the configured mixed accounting slice."""
    def error(name):
        return {'error':name}
    co = request['context']
    height = int(co['height'])
    activation = co['activation']
    if not 0 <= int(co['maxSubsidy']) <= MAX_MONEY or (activation is not None and
            not 480 < int(activation) <= 0xffffffff):
        return error('invalidDeployment')
    if int(co['parent']) + 1 != height or height >= 1 << 32:
        return error('unresolvedCandidate')
    if activation is None or height < int(activation):
        return error('inactive')
    funding = request['funding']
    if (co['profile'] != 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
            or co['revision'] != wire.SOURCE or funding is None
            or funding['cut'] != co or funding['mechanisms'] != 'fees-and-fields-only'):
        return error('context')
    if not request['transactions']:
        return error('shape')
    rows, values = [], []
    for index, tx in enumerate(request['transactions']):
        if tx['ordinal'] != str(index):
            return error('ordinal')
        source = tx['source']
        raw = bytes.fromhex(source['bytes'])
        version = int.from_bytes(raw[int(source['start']):int(source['start'])+4], 'little') & 0x7fffffff
        if version in (5,6):
            try:
                legacy_row = legacy_facts(source, tx['previous'], height, bound=True)
            except Invalid as exc:
                return error(str(exc))
            if legacy_row['coinbase'] != (index == 0):
                return error('shape')
            if legacy_row['grossIn'] > MAX_MONEY or legacy_row['grossOut'] > MAX_MONEY:
                return error('gross')
            rows.append({'ordinal': str(index), **_legacy_fields(legacy_row),
                         'voluntary': '0', 'deltas': None, 'economics': None})
            values.append({'fee':legacy_row['fee'],'removal':0, 'legacy':True})
            continue
        check_balance = changed_rule != 'block-only'
        result = observe({'mode':'declared', 'source':source}, check_balance=check_balance)
        if 'error' in result:
            return result
        if tx['previous']:
            return error('previous')
        value = declared(source, check_balance=check_balance)
        if changed_rule != 'invented-transparent' and (
                0 in value['effects'] or 0 in value['auths'] or 0 in value['deltas']):
            return error('transparent')
        size = int(source['limit']) - int(source['start'])
        budget = {k:str(size) for k in ('perMap','entries','payload','totalPayload','items')}
        projection = shielded.observe({**source, 'budget':budget})
        if 'error' in projection:
            return error('shielded')
        pools = projection['pools']
        if any(int(p.get('balance','0')) != value['deltas'].get(int(p['type']),0) for p in pools):
            return error('shielded')
        sap = pools[0]
        if sap['status'] == 'projected' and (int(sap['balance']) < 0 or value['coinbase'] and sap['outputs']):
            return error('zip219')
        if any(abs(int(p.get('balance','0'))) > MAX_MONEY for p in pools) or int(pools[1].get('balance','0')) < 0:
            return error('bundleRange')
        # Protocol 14102–14105 applies separately to each nonempty bundle.
        # The ZIP 248 transaction-wide alternatives cannot discharge this.
        if changed_rule != 'coupled-direction' and any(
                p['status'] == 'projected' and not (p['enableSpends'] or p['enableOutputs'])
                for p in pools[1:]):
            return error('direction')
        if ((int(sap.get('balance','0')) > 0 and not sap.get('spends')) or
                (int(sap.get('balance','0')) < 0 and not sap.get('outputs')) or
                any((int(p.get('balance','0')) > 0 and not p.get('enableSpends',False)) or
                    (int(p.get('balance','0')) < 0 and not p.get('enableOutputs',False)) for p in pools[1:])):
            return error('direction')
        if value['coinbase'] and (sap.get('spends') or any(p.get('enableSpends',False) for p in pools[1:])):
            return error('direction')
        if not (value['coinbase'] or sap.get('spends') or any(p.get('enableSpends',False) for p in pools[1:])):
            return error('direction')
        if not (sap.get('outputs') or any(p.get('enableOutputs',False) for p in pools[1:]) or value['removal']):
            return error('direction')
        economics = None
        if value['coinbase']:
            try:
                fields = coinbase(value['effects'][1])
            except Invalid:
                return error('coinbasePayload')
            effects = value['maps'][1]['records']
            types = list(value['effects'])
            span = effects[types.index(1)]['payloadSpan']
            economics = {'height':str(fields['height']), 'subsidy':str(fields['subsidy']),
                         'deposits':[[str(k),str(v)] for k,v in fields['deposits']], 'span':span}
        if value['coinbase'] != (index == 0):
            return error('shape')
        balances = [0,0] + [int(p.get('balance','0')) for p in pools]
        flows = [[str(max(b,0)),str(max(-b,0))] for b in balances]
        gross_in = sum(max(b,0) for b in balances)
        gross_out = sum(max(-b,0) for b in balances)
        if gross_in > MAX_MONEY or gross_out > MAX_MONEY:
            return error('gross')
        values.append(value)
        rows.append({'ordinal':str(index),'version':'7','coinbase':value['coinbase'],
                     'fee':str(value['fee']),'voluntary':str(value['removal']),
                     'deltas':result['deltas'],'flows':flows,'grossIn':str(gross_in),
                     'grossOut':str(gross_out),'economics':economics})

    if changed_rule == 'block-only' and sum(sum(v['deltas'].values()) for v in values):
        return error('balance')
    parent = int(request['reserve'])
    fees = sum(v['fee'] for v in values)
    voluntary = sum(v['removal'] for v in values)
    # The scaled regtest schedule is selected by the configured source profile.
    maximum_subsidy = int(co['maxSubsidy'])
    halvings = (1458 + height - 480) // 864
    scheduled = 0 if halvings >= 64 else (maximum_subsidy // 2 // 3) // (1 << halvings)
    additional = 0 if height < 600 else (parent * (6931680000 // 864) + 10_000_000_000 - 1) // 10_000_000_000
    try:
        account = _reserve(fees, voluntary, parent, additional, scheduled)
    except Invalid:
        return error('reserve')
    if funding['subsidy'] != str(account['subsidy']):
        return error('funding')
    economics = rows[0]['economics']
    if values[0].get('legacy'):
        if funding['deposits'] or int(rows[0]['grossOut']) - int(rows[0]['grossIn']) != account['subsidy'] + account['miner']:
            return error('legacyClaim')
    else:
        if (economics['height'] != co['height'] or
                (changed_rule != 'self-subsidy' and economics['subsidy'] != funding['subsidy'])
                or economics['deposits'] != funding['deposits']):
            return error('funding')
        if changed_rule != 'bypass-collection' and values[0]['feeDelta'] != fees:
            return error('collection')
        deposits = sum(int(amount) for _, amount in economics['deposits'])
        if values[0]['deltas'].get(1,0) != account['subsidy'] - deposits - account['mandatory']:
            return error('coinbaseDelta')
    if account['subsidy'] + account['miner'] > MAX_MONEY:
        return error('claimRange')
    balances = list(map(int,request['balances']))
    if any(not 0 <= x <= MAX_MONEY for x in balances) or sum(balances) > MAX_MONEY:
        return error('pools')
    initial = balances[:]
    # Zebra sums transaction signs from zero, then negates once at installation.
    prefix = [0] * 5
    for row in rows:
        for i, (release, deposit) in enumerate(row['flows']):
            prefix[i] += int(release) - int(deposit)
            if abs(prefix[i]) > MAX_MONEY:
                return error('pools')
        row['after'] = [str(initial[i] - v) for i, v in enumerate(prefix)]
    balances[:5] = [initial[i] - v for i, v in enumerate(prefix)]
    for key, amount in funding['deposits']:
        balances[5+int(key)] += int(amount)
    if any(not 0 <= x <= MAX_MONEY for x in balances) or sum(balances) > MAX_MONEY:
        return error('pools')
    physical = sum(balances[:5]) - sum(initial[:5])
    issued = sum(balances) - sum(initial)
    return {'scope':'conditional-accounting','request':request,
            'obligations':['parent-and-resolutions','funding-and-other-mechanisms',
                           'authorization-and-digests','block-framing-and-acceptance'],
            'rows':rows,'grossFees':str(fees),'voluntary':str(voluntary),
            'coinbaseVoluntary':str(values[0]['removal']),'mandatory':str(account['mandatory']),
            'miner':str(account['miner']),'scheduled':str(scheduled),'additional':str(additional),
            'subsidy':str(account['subsidy']),'deposits':str(sum(int(x[1]) for x in funding['deposits'])),
            'afterPayout':str(parent-additional),'afterFees':str(parent-additional+account['mandatory']),
            'childReserve':str(account['reserve']),'physicalDelta':str(physical),'issuedDelta':str(issued),
            'reserveDelta':str(account['reserve']-parent),'balances':list(map(str,balances))}


def _reserve(gross, voluntary, parent, additional, scheduled, maximum=MAX_MONEY):
    """The expected lockbox map is not an input to reserve reissuance."""
    if any(not 0 <= x <= maximum for x in (parent, additional, scheduled)):
        raise Invalid('operand range')
    if not 0 <= gross <= maximum or voluntary < 0 or additional > parent:
        raise Invalid('aggregate range')
    subsidy = scheduled + additional
    contribution = 6 * gross // 10
    successor = parent - additional + contribution + voluntary
    if subsidy > maximum or successor > maximum:
        raise Invalid('result range')
    return {'gross': gross, 'mandatory': contribution, 'miner': gross - contribution,
            'voluntary': voluntary, 'subsidy': subsidy, 'reserve': successor}


def accounting(fees, removals, parent, additional, scheduled, deposits, *, maximum=MAX_MONEY):
    """Standalone arithmetic models also supply a decoded deposit total."""
    if any(not 0 <= x <= maximum for x in [*fees, *removals, deposits]):
        raise Invalid('operand range')
    account = _reserve(sum(fees), sum(removals), parent, additional, scheduled, maximum)
    if deposits > account['subsidy']:
        raise Invalid('result range')
    account['coinbaseDelta'] = account['subsidy'] - deposits - account['mandatory']
    return account
