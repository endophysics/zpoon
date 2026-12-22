"""Independent integer oracle for the supported no-fee, coinbase-only cases.

This predicts money only. It neither authenticates a supplied parent nor decides
block validity, primitive availability, or deployment support.
"""


def wire_representable(c):
    """Integer part of the consensus DTO contract, independent of policy."""
    def u32(x):
        return type(x) is int and 0 <= x < 2**32
    def i64(x):
        return type(x) is int and -(2**63) <= x < 2**63
    def optional(value, predicate):
        return value is None or predicate(value)

    a, p, s, e = (c[k] for k in ('activations', 'pow', 'subsidy', 'exceptions'))
    schedule = ('overwinter', 'sapling', 'blossom', 'heartwood', 'canopy', 'nu5',
                'nu6', 'nu6_1', 'nu6_2', 'nu6_3', 'nu7', 'nu8')
    pow_fields = ('equihashN', 'equihashK', 'averagingWindow', 'maxAdjustUp',
                  'maxAdjustDown', 'preBlossomSpacing', 'postBlossomSpacing')
    subsidy_fields = ('slowStartInterval', 'preBlossomHalvingInterval',
                      'postBlossomHalvingInterval', 'coinbaseMaturity', 'fundingPeriodLength')
    stream_fields = ('id', 'startHeight', 'endHeight', 'numerator', 'denominator')
    checkpoint = e['sproutBalanceCheckpoint']
    nu7 = c.get('nu7')
    target = p['powLimit']
    return (len(target) == 64 and all(ch in '0123456789abcdef' for ch in target)
            and all(optional(a.get(k), u32) for k in schedule)
            and all(u32(p[k]) for k in pow_fields)
            and optional(p['minDifficultyAfterParentHeight'], u32)
            and all(i64(s[k]) for k in ('maxMoney', 'maxSubsidy'))
            and all(u32(s[k]) for k in subsidy_fields)
            and all(all(u32(stream[k]) for k in stream_fields) for stream in s['fundingStreams'])
            and all(i64(d['value']) for d in s.get('lockboxDisbursements', []))
            and all(u32(e[k]) for k in ('localFutureSeconds', 'mtpFutureSeconds'))
            and optional(e['mtpFutureFirstHeight'], u32)
            and (checkpoint is None or (u32(checkpoint['height']) and i64(checkpoint['value'])))
            and optional(c.get('orchardRestrictionStart'), u32)
            and (nu7 is None or (i64(nu7['initialNsmValueBalance']) and u32(nu7['nsmReissuanceHeight'])))
            and optional(c.get('nu8Stop'), u32))


def issuance(consensus, height, reserve):
    s = consensus['subsidy']
    a = consensus['activations']
    if height < a['nu7'] or reserve < 0:
        raise ValueError('outside NU7 oracle domain')
    slow = s['slowStartInterval']
    elapsed = 2 * (a['blossom'] - slow // 2) + a['nu7'] - a['blossom']
    interval = s['postBlossomHalvingInterval']
    if interval <= 0:
        raise ValueError('invalid halving interval')
    halving = (3 * elapsed + height - a['nu7']) // (3 * interval)
    scheduled = 0 if halving >= 64 else (s['maxSubsidy'] // 2 // 3) // (1 << halving)
    reissuance = consensus['nu7']['nsmReissuanceHeight']
    numerator = 6_931_680_000 // (3 * interval)
    additional = (reserve * numerator + 9_999_999_999) // 10_000_000_000 if height >= reissuance else 0
    if additional > reserve:
        raise ValueError('reissuance exceeds reserve')
    return scheduled, additional


def rewards(consensus, height, reserve):
    if height < consensus['activations']['nu8']:
        raise ValueError('outside modern oracle domain')
    s = consensus['subsidy']
    scheduled, additional = issuance(consensus, height, reserve)
    total = scheduled + additional
    deposits = {0: 0, 1: 0}
    for stream in s['fundingStreams']:
        if stream['startHeight'] <= height < stream['endHeight']:
            if stream['id'] not in (2, 3) or stream['denominator'] <= 0:
                raise ValueError('unsupported active funding stream')
            value = total * stream['numerator'] // stream['denominator']
            deposits[0 if stream['id'] == 3 else 1] += value
    claim = total - sum(deposits.values())
    if claim < 0:
        raise ValueError('funding exceeds subsidy')
    return {'scheduled': scheduled, 'additional': additional, 'subsidy': total,
            'deposits': [(k, v) for k, v in deposits.items() if v],
            'claim': claim, 'reserve': reserve - additional}


def historical_rewards(consensus, height, reserve):
    if height >= consensus['activations']['nu8']:
        raise ValueError('not historical')
    scheduled, additional = issuance(consensus, height, reserve)
    total = scheduled + additional
    s, a = consensus['subsidy'], consensus['activations']
    shift = s['slowStartInterval'] // 2
    first = s['preBlossomHalvingInterval'] + shift
    blossom_first = a['blossom'] + 2 * (first - a['blossom']) if a['blossom'] < first else first
    first = a['nu7'] + 3 * (blossom_first - a['nu7']) if a['nu7'] < blossom_first else blossom_first
    period = s['fundingPeriodLength']
    if period <= 0:
        raise ValueError('invalid funding period')
    phase = s['postBlossomHalvingInterval'] - first
    def index(h):
        if h < a['nu7']:
            return (h + phase) // period
        return (3 * (a['nu7'] + phase) + h - a['nu7']) // (3 * period)
    deferred, direct = 0, []
    for stream in s['fundingStreams']:
        if not stream['startHeight'] <= height < stream['endHeight']:
            continue
        amount = total * stream['numerator'] // stream['denominator']
        recipients = stream['recipients']
        if recipients[0]['kind'] == 'deferred':
            deferred += amount
        else:
            at = index(height) - index(stream['startHeight'])
            if not 0 <= at < len(recipients):
                raise ValueError('funding recipient unavailable')
            direct.append((amount, recipients[at]['scriptPubKey']))
    claim = total - deferred - sum(amount for amount, _ in direct)
    if claim < 0:
        raise ValueError('funding exceeds subsidy')
    return {'scheduled': scheduled, 'additional': additional, 'subsidy': total,
            'deferred': deferred, 'direct': direct, 'claim': claim,
            'reserve': reserve - additional}
