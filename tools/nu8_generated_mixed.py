"""Expired-profile H603 siblings with original mixed-format authorization.

The retained H600--602 prefix is not rebuilt. Only the four H603 siblings are
mined; their transparent dependencies and signing sites are derived from bytes.
"""
from hashlib import sha256
import json
from pathlib import Path

import fees_reference as fees
from nu8_acceptance_exact import exact
import nu8_generated_blocks as blocks
import nu8_suffix as suffix
import nu8_suffix_cases as recipes
import nu8_transition_isolates as base
from review_transport import load, require
import script_sigops_reference as sigops
import typed_coin_cases as coin_cases
import typed_coin_reference as coins
import v7_digest_reference as signing
import v7_legacy_cases as push
import v7_legacy_reference as legacy
import v7_pq_bonsai as bonsai
import v7_pq_reference as pq
import v7_reference as wire
import v7_transparent_cases as transparent
import zip229_reference as v6
import zip244_reference as v5

REVISION = 'nu8-mixed-chain-v1'
HEIGHT, HEADER, MAX_SUBSIDY = 603, 1487, 1_250_000_000
PREFIX = ('h600', 'h601', 'h602')
CHAIN, BAD, LIMIT, EXCESS = PRODUCTS = ('h603-chain', 'h603-chain-bad',
                                       'h603-chain-limit', 'h603-chain-excess')
BRANCH = legacy.EPOCH
LEGACY_KEY = REVISION  # Public deterministic fixture key, never for real funds.
TRUE = b'\x51'
FEES, REMOVALS = (7, 11, 13, 17, 19), (3, 5)
VERSIONS = [6, 7, 5, 6, 5, 7]
# Ordered spends, expressed as (height, transaction ordinal, shared index, kind).
SPENDS = [[], [(601, 3, 0, 'legacy')], [(603, 1, 0, 'legacy'), (603, 1, 1, 'legacy')],
          [(603, 2, 0, 'legacy'), (602, 1, 0, 'legacy')],
          [(603, 2, 1, 'legacy'), (603, 3, 1, 'legacy')],
          [(603, 3, 0, 'legacy'), (603, 4, 0, 'legacy'),
           (603, 1, 2, 'pq'), (603, 1, 3, 'pq')]]
STATIC = {CHAIN: 3, BAD: 3, LIMIT: 19998, EXCESS: 19999}


def _hash(raw):
    return sha256(raw).hexdigest()


def _header_id(raw):
    return sha256(sha256(raw[:HEADER]).digest()).digest()


def _source(inputs):
    originals = {}
    for name in (*PREFIX, 'h603'):
        raw = (inputs / 'MixedFixtures' / (name + '.raw')).read_bytes()
        exact(_hash(raw), blocks.ORIGINALS[name], 'foreign mixed source ' + name)
        if originals:
            exact(raw[4:36], _header_id(previous), 'mixed ancestor link')
        originals[name], previous = raw, raw
    a, b = (base.txs(originals[name]) for name in PREFIX[1:])
    first, second = (_created(group[ordinal], height, ordinal, 0, parent=True)
                     for group, height, ordinal in ((a, 601, 3), (b, 602, 1)))
    for group, start in ((a, 4), (b, 0)):
        for ordinal in range(start, len(group)):
            require(_point(first) not in _frame(group[ordinal], ordinal)[3], 'intervening source spent H601 output')
    # Use the expired H600 fixture's construction reserve (nu8_suffix_mixed),
    # not a candidate result. Roll it forward from the original declared V7
    # fees/removals and the original V5 same-block input and output.
    old_fee = _value(_created(a[1], 601, 1, 0)) - _value(_created(a[2], 601, 2, 0))
    split, ironwood, pq_spend = (fees.declared(coin_cases._source(tx)) for tx in (a[1], a[3], b[1]))
    h601 = suffix.configured_economics(601, MAX_SUBSIDY, 25981,
        [split['fee'], old_fee, ironwood['fee']], [split['removal'], ironwood['removal']])
    exact(_value(_created(a[0], 601, 0, 0)), h601['subsidy'] + h601['minerFees'], 'H601 source reward')
    h602 = suffix.configured_economics(602, MAX_SUBSIDY, h601['reserve'],
                                     [pq_spend['fee']], [pq_spend['removal']])
    cb602 = fees.declared(coin_cases._source(b[0]))
    economic_payload = fees.coinbase(cb602['effects'][1])
    exact((economic_payload['subsidy'], cb602['feeDelta']), (h602['subsidy'], h602['grossFees']),
          'H602 source subsidy and fees')
    return originals, [first, second], h602['reserve']


def _frame(raw, ordinal):
    return recipes._frame(raw, BRANCH, ordinal)


def _value(coin):
    return int(coin['value'])


def _point(coin):
    return coin['hash'], int(coin['index']), coin['kind']


def _created(raw, height, ordinal, index, *, parent=False):
    coin = recipes._created(raw, BRANCH, height, ordinal, index)
    if parent:
        require(coin['kind'] == 'legacy' and coin['script'] == TRUE.hex() and not coin['coinbase']
                and _value(coin) > 0 and coins._eligible(coin), 'ineligible ancestor input')
        coin['creator'] = None
    return coin


def _choices(seed):
    require(type(seed) is int and 0 <= seed < 2**64, 'seed must be uint64')
    draw = sha256(REVISION.encode() + b'\0' + seed.to_bytes(8, 'big')).digest()
    return {'split': 101_003 + int.from_bytes(draw[:2], 'big') % 997,
            'v5Change': 45_031 + int.from_bytes(draw[2:4], 'big') % 521,
            'v6Change': 123_457 + int.from_bytes(draw[4:6], 'big') % 503}


def _legacy_unlock(message, public, version, ordinal):
    signature = legacy.sign(message, label=LEGACY_KEY)
    receipt = {'request': {'publicTestKey': LEGACY_KEY, 'version': version, 'occurrence': ordinal,
                           'input': 0, 'hashType': 1, 'message': message.hex()},
               'key': public.hex(), 'signature': signature.hex()}
    return push.push(signature) + push.push(public), receipt


def _old_transaction(version, ordinal, spent, outputs, public=None):
    def build(unlock):
        inputs = [suffix.old_input(bytes.fromhex(c['hash']), int(c['index']), unlock if i == 0 else b'')
                  for i, c in enumerate(spent)]
        return suffix.old_transaction(version, BRANCH, HEIGHT, inputs, outputs)

    raw = build(b'')
    if public is None:
        return raw, None
    ref = v5 if version == 5 else v6
    context = {'target': 'transparent', 'inputIndex': 0, 'hashType': 1,
               'previousOutputs': [{'value': _value(c), 'scriptPubKey': c['script']} for c in spent]}
    message = ref.signature_tree(ref.parse(raw), context)['digest']
    script, receipt = _legacy_unlock(bytes.fromhex(message), public, version, ordinal)
    signed = build(script)
    exact(ref.signature_tree(ref.parse(signed), context)['digest'], message, 'old authorization changed digest')
    return signed, receipt


def _v7_inputs(spent):
    return [(recipes._v7_input(c), _value(c)) for c in spent]


def _v7_messages(raw, ordinal, spent):
    q = {'id': REVISION, 'epoch': str(BRANCH), 'job': '1', 'budget': '2000000'}
    tx = {'source': coin_cases._source(raw), 'ordinal': str(ordinal), 'selection': None}
    result = signing.expected(coins._digest_request(q, tx, 'all', spent))
    exact(result['status'], 'ok', 'invalid mixed signing inputs')
    sites = [(s['kind'], s['index']) for s in result['signatures']]
    exact(sites, [('legacy', 0), ('legacy', 1), ('pq', 0), ('pq', 1)], 'mixed signing inventory')
    return {(s['kind'], s['index']): bytes.fromhex(s['digest']) for s in result['signatures']}


def _prepare(seed, parent_coins, key):
    """Construct and authorize the old-format segment; return the late V7 builder."""
    option = _choices(seed)
    first, second = parent_coins
    public = legacy.public_key(LEGACY_KEY)
    lock = b'\x76\xa9\x14' + legacy.digest('hash160', public) + b'\x88\xac'
    body = push.push(key) + b'\xba'
    commitment = pq.commitment(body)
    pq_values = [190_001, 240_007]
    main = _value(first) - option['split'] - sum(pq_values) - FEES[0] - REMOVALS[0]
    a = suffix.v7_transaction(BRANCH, legacy_inputs=_v7_inputs([first]),
        legacy_outputs=[transparent.legacy(main, lock), transparent.legacy(option['split'], TRUE)],
        pq_outputs=[value.to_bytes(8, 'little') + b'\x00\x01' + commitment for value in pq_values],
        unlocks=[b''], fee=FEES[0], removal=REMOVALS[0])
    a0, a1, a2, a3 = [_created(a, HEIGHT, 1, i) for i in range(4)]
    change = option['v5Change']
    b, b_signed = _old_transaction(5, 2, [a0, a1],
        [transparent.legacy(_value(a0) + _value(a1) - FEES[1] - change, lock),
         transparent.legacy(change, TRUE)], public)
    b0, b1 = [_created(b, HEIGHT, 2, i) for i in range(2)]
    change = option['v6Change']
    c, c_signed = _old_transaction(6, 3, [b0, second],
        [transparent.legacy(_value(b0) + _value(second) - FEES[2] - change, lock),
         transparent.legacy(change, TRUE)], public)
    c0, c1 = [_created(c, HEIGHT, 3, i) for i in range(2)]
    d, _ = _old_transaction(5, 4, [b1, c1],
        [transparent.legacy(_value(b1) + _value(c1) - FEES[3], TRUE)])
    d0 = _created(d, HEIGHT, 4, 0)
    spent = [c0, d0, a2, a3]
    output = transparent.legacy(sum(map(_value, spent)) - FEES[4] - REMOVALS[1], TRUE)

    def merge(script, pq0, pq1):
        return suffix.v7_transaction(BRANCH, legacy_inputs=_v7_inputs(spent[:2]),
            pq_inputs=_v7_inputs(spent[2:]), legacy_outputs=[output],
            unlocks=[script, b'', pq0, pq1], fee=FEES[4], removal=REMOVALS[1])

    return [a, b, c, d], [b_signed, c_signed], merge, spent, body, public


def _pad(extra):
    multi, single = divmod(extra, 20)
    return b'\xae' * multi + b'\xac' * single


def _obligations(group, parent_coins, name, legacy_receipts, messages):
    projected = suffix.transparent_projection([recipes._entry(c) for c in parent_coins], group, BRANCH, HEIGHT)
    rows = projected['rows']
    exact([r['version'] for r in rows], VERSIONS, 'mixed format sequence')
    parent_ordinal = {c['hash']: n for c, n in zip(parent_coins, (3, 1), strict=True)}
    for row, expected in zip(rows, SPENDS, strict=True):
        actual = [(int(c['created']), parent_ordinal[c['hash']] if c['creator'] is None else int(c['creator']),
                   int(c['index']), c['kind']) for c in row['spent']]
        exact(actual, expected, 'mixed source dependency')
    exact([sum(map(_value, r['spent'])) - sum(map(_value, r['created'])) for r in rows[1:]],
          [FEES[0] + REMOVALS[0], *FEES[1:4], FEES[4] + REMOVALS[1]], 'mixed value flow')
    legacy_sites, pq_sites = [], []
    receipt_by_ordinal = {r['request']['occurrence']: r for r in legacy_receipts}
    static, covered = 0, 0
    for ordinal, (raw, row) in enumerate(zip(group, rows, strict=True)):
        version, _, cb, _, outputs, detail = _frame(raw, ordinal)
        if version == 7:
            sources = detail['inputs']
            unlocks = [x['auth']['scriptSig'][2] for x in sources]
        else:
            sources = detail['transparent']['inputs']
            unlocks = [x['scriptSig']['wireHex'] for x in sources]
        static += sum(sigops.count(bytes.fromhex(s), False) for s in unlocks)
        static += sum(sigops.count(bytes.fromhex(o['script']), False) for o in outputs if o['kind'] == 'legacy')
        if cb:
            continue
        legacy_coins = [c for c in row['spent'] if c['kind'] == 'legacy']
        for index, (script, source, prev) in enumerate(zip(unlocks, sources, legacy_coins, strict=True)):
            require(sigops.redeem(bytes.fromhex(script), bytes.fromhex(prev['script'])) is None, 'unexpected P2SH')
            signed = receipt_by_ordinal.get(ordinal) if index == 0 else None
            message = signed['request']['message'] if signed else None
            sequence = int(source['sequence'][0] if version == 7 else source['sequence']['value'])
            result = legacy.execute({'unlock': script, 'lock': prev['script'], 'lockTime': 0, 'sequence': sequence,
                                     'inputIndex': index, 'outputCount': len(outputs), 'message': message})
            exact(result['status'], 'ok', 'invalid mixed legacy VM trajectory')
            trials = [e for e in result['events'] if e['kind'] == 'verify']
            exact([e['result'] for e in trials], [True] if signed else [], 'mixed ECDSA trial coverage')
            if signed:
                exact(trials[0]['digest'], message, 'mixed legacy callback message')
                legacy_sites.append([ordinal, index])
        if version == 7:
            pq_coins = [c for c in row['spent'] if c['kind'] == 'pq']
            for index, (source, prev) in enumerate(zip(detail['pqInputs'], pq_coins, strict=True)):
                script = bytes.fromhex(source['auth']['scriptSig'][2])
                args, body = pq.parse(script, bytes.fromhex(prev['commitment']))
                exact(len(script), 7858, 'mixed PQ charge width')
                covered += len(script)
                status, events, reason = pq.execute(args, body, len(script), 0, int(source['sequence'][0]),
                                                    messages['pq', index])
                verdict = not (name == BAD and index == 1)
                exact((status, [e['accepted'] for e in events if e['operation'] == 'verify']),
                      ('ok' if verdict else 'rejected', [verdict]), 'mixed PQ VM trajectory')
                exact(None if reason is None else reason['reason'], None if verdict else 'verify',
                      'mixed PQ rejection stage')
                pq_sites.append([ordinal, index, verdict])
    exact(static, STATIC[name], 'mixed static legacy charge')
    exact(legacy_sites, [[2, 0], [3, 0], [5, 0]], 'mixed legacy site inventory')
    exact(pq_sites, [[5, 0, True], [5, 1, name != BAD]], 'mixed PQ site inventory')
    return {'versions': VERSIONS, 'spent': [r['spent'] for r in rows], 'inventory': projected['inventory'],
            'legacySites': legacy_sites, 'pqSites': pq_sites, 'plannedCharges':
                {'legacy': static, 'p2sh': 0, 'pq': 2, 'dynamic': 2, 'covered': covered, 'total': static + 2}}


def _templates(inputs, seed, signer):
    originals, parent_coins, reserve = _source(inputs)
    key, bootstrap = signer.sign(b'')
    require(bonsai.verify(key, b'', pq.CONTEXT, bootstrap), 'invalid fixture-key receipt')
    stem, receipts, merge, spent, body, public = _prepare(seed, parent_coins, key)

    def wrap(signature):
        return push.push(signature) + push.push(body)

    messages = _v7_messages(merge(b'', wrap(b''), wrap(b'')), 5, spent)
    require(len(set(messages.values())) == len(messages), 'mixed signing messages are not distinct')
    legacy_script, receipt = _legacy_unlock(messages['legacy', 0], public, 7, 5)
    receipts.append(receipt)
    signed_messages = [r['request']['message'] for r in receipts] + [messages['pq', i].hex() for i in range(2)]
    require(len(set(signed_messages)) == len(signed_messages), 'reused message across signed mixed sites')
    signatures = []
    for index in range(2):
        actual, signature = signer.sign(messages['pq', index])
        exact(actual, key, 'mixed factory key changed')
        signatures.append(signature)
    require(signatures[0] != signatures[1], 'mixed PQ signature bytes are not distinct')
    healthy = merge(legacy_script, *map(wrap, signatures))
    bad = merge(legacy_script, wrap(signatures[0]), wrap(signatures[0]))
    for raw in (healthy, bad):
        exact(_v7_messages(raw, 5, spent), messages, 'modified authorization moved mixed message')
    exact(_frame(healthy, 5)[1], _frame(bad, 5)[1], 'wrong signature changed late TxID')

    econ = suffix.configured_economics(HEIGHT, MAX_SUBSIDY, reserve, FEES, REMOVALS)
    reward = econ['subsidy'] + econ['minerFees']
    header = originals['h603'][:HEADER]
    cut = {'profile': base.PROFILE, 'revision': wire.SOURCE, 'activation': '600',
           'maxSubsidy': str(MAX_SUBSIDY), 'parentId': header[4:36].hex(), 'parent': '602', 'height': str(HEIGHT)}
    templates, products = {}, {}
    for name in PRODUCTS:
        script = TRUE if name in (CHAIN, BAD) else _pad(STATIC[name] - STATIC[CHAIN])
        cb = suffix.old_coinbase(6, BRANCH, HEIGHT, [transparent.legacy(reward, script)])
        group = [cb, *stem, bad if name == BAD else healthy]
        template, roots = suffix.block_candidate(header, group, base.HISTORY[HEIGHT], BRANCH, cut)
        templates[name] = template
        products[name] = _obligations(group, parent_coins, name, receipts, messages) | {
            'templateSha256': _hash(template), 'transactionSha256': list(map(_hash, group)),
            'roots': {k: roots[k] for k in ('transactionRoot', 'authorizationRoot', 'combinedCommitment')},
            'signing': {'fresh': {'legacy': 3, 'pq': 2, 'bootstrap': 1} if name == CHAIN else
                                 {'legacy': 0, 'pq': 0, 'bootstrap': 0},
                        'legacyReceipts': [0, 1, 2],
                        'pqReceipts': [1, 1 if name == BAD else 2],
                        'pqSiteMessages': [messages['pq', i].hex() for i in range(2)]}}
    good, wrong = (products[n]['roots'] for n in (CHAIN, BAD))
    exact(good['transactionRoot'], wrong['transactionRoot'], 'wrong signature changed block transaction root')
    require(all(good[k] != wrong[k] for k in ('authorizationRoot', 'combinedCommitment')),
            'wrong signature did not change block commitments')
    return templates, {'revision': REVISION, 'seed': seed, 'choices': _choices(seed),
        'scope': 'original-bytes-signing-and-cost-obligations-not-acceptance',
        'sources': {n: _hash(raw) for n, raw in originals.items()}, 'cut': cut,
        'parentHistoryRoot': base.HISTORY[HEIGHT], 'parentReserve': reserve, 'economics': econ,
        'legacySigning': receipts, 'pqSigning': signer.rows, 'products': products}


def construct(inputs: Path, seed: int, folder: Path, programs: dict[str, Path] | None, mine) -> dict[str, bytes]:
    """Issue new originals or verify a detached reconstruction using the caller's miner reader."""
    path = folder / 'mixed.json'
    if programs is None:
        retained = load(path)
        exact(retained['seed'], seed, 'mixed seed')
        exact(len(retained['pqSigning']), 3, 'mixed factory request count')
        templates, provenance = _templates(inputs, seed, blocks.Signing(rows=retained['pqSigning']))
    else:
        with suffix.BonsaiFactory(programs['factory']) as factory:
            templates, provenance = _templates(inputs, seed, blocks.Signing(factory))
    results = {}
    seen = set(provenance['sources'].values())
    for name, template in templates.items():
        raw = mine(name, template)
        require(raw[:108] == template[:108] and raw[HEADER:] == template[HEADER:], 'foreign mixed mined block')
        digest = _hash(raw)
        require(digest not in seen, 'duplicate mixed original')
        seen.add(digest)
        provenance['products'][name]['sourceSha256'] = digest
        results[name] = raw
    if programs is None:
        exact(provenance, retained, 'mixed generation provenance')
    else:
        path.write_text(json.dumps(provenance, sort_keys=True) + '\n')
    return results


def scenarios(inputs, originals):
    """Two failed-sibling then continuation trajectories on the same expired prefix."""
    def lane(name, bad, good, reason):
        require(bad in originals and good in originals, 'missing mixed generated originals')
        ok = {'status': 'ok', 'reason': ''}
        return dict(name=name, prefix='Prefix-complete', activation=600, funded=False,
                    steps=[*((p, ok.copy()) for p in PREFIX), (bad, {'status': 'rejected', 'reason': reason}),
                           (good, ok)])
    return [lane('chain', BAD, CHAIN, 'pqScript'), lane('limits', EXCESS, LIMIT, 'sigops')]
