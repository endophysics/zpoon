"""Read back per-occurrence native and executed local NU8 signature decisions."""
from collections import Counter
from hashlib import sha256
import json


class Discrepancy(ValueError):
    """The observation does not establish the requested qualification claim."""


def require(ok, label):
    if not ok:
        raise Discrepancy(label)


def wire(obj):
    return (json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False) + '\n').encode()


def digest(value):
    return sha256(wire(value)).hexdigest()


def hex_bytes(text, width=None):
    require(isinstance(text, str), 'expected encoded bytes')
    raw = bytes.fromhex(text)
    require(raw.hex() == text and (width is None or len(raw) == width), 'noncanonical byte encoding')
    return raw


def nat(n):
    if isinstance(n, str) and n.isascii() and n.isdecimal() and str(int(n)) == n:
        n = int(n)
    require(type(n) is int and n >= 0, 'noncanonical natural number')
    return n


def header(raw):
    require(len(raw) >= 1487, 'missing original block header')
    return sha256(sha256(raw[:1487]).digest()).digest()[::-1].hex()


def site(row):
    return {k: row[k] for k in ('transaction', 'pool', 'role', 'index')}


def source_fields(request, raw, generation):
    scope = request['scope']
    require(nat(scope['job']) == generation, 'native request generation')
    modern = 'key' in scope
    start, stop = map(nat, scope['source'] if modern else (scope['start'], scope['stop']))
    require(1488 <= start < stop <= len(raw) and start + 4 <= stop, 'source interval')
    version = int.from_bytes(raw[start:start + 4], 'little') & 0x7fffffff
    tx = nat(scope['ordinal'])
    if modern:
        pool_type = {'sapling': 2, 'orchard': 3, 'ironwood': 4}[request['pool']]
        require(version == 7 and list(map(nat, scope['key'])) == [pool_type, 0], 'modern version / map key')
    else:
        require(version in (5, 6) and hex_bytes(scope['source']) == raw[start:stop], 'older source readback')
    return tx, version, modern


def bundle_calls(request, response, raw, generation, job):
    """Check every original native row against the owning request and signed source spans.

    This is not a second signature or binding-key evaluator. The local trace must
    independently return the same key as the native derivation on these inputs.
    """
    require(response['request'] == request, 'uncorrupted native echo')
    tx, version, modern = source_fields(request, raw, generation)
    pool = request['pool']
    if pool == 'sapling':
        return None, []
    require(pool in ('orchard', 'ironwood'), 'Action pool')
    b = request['bundle']
    calls = response['calls']
    roles = [('aggregateProof', None), *[('actionSignature', i) for i in range(len(b['actions']))], ('binding', None)]
    require(b['actions'] and [(c['role'], c['index']) for c in calls] == roles, 'native Action/binding inventory')
    require(all(set(c) == {'role', 'index', 'args', 'accepted'} and type(c['accepted']) is bool and
                (c['index'] is None or type(c['index']) is int) for c in calls), 'native call shape')
    proof = calls[0]['args']
    require(proof['kind'] == 'proof' and proof['proof'] == b['proof'], 'native aggregate operand')
    if modern:
        start, stop = map(nat, request['scope']['source'])
        records = request['scope']['records']
        require(len(records) == len(calls) - 1, 'source signature spans')
    pairs = [(a['rk'], a['auth']) for a in b['actions']] + [(response['derived'], b['binding'])]
    signatures = []
    for i, (call, (key, auth)) in enumerate(zip(calls[1:], pairs, strict=True)):
        sig = hex_bytes(auth['signature'], 64)
        hex_bytes(auth['message'], 32)
        hex_bytes(key, 32)
        require(call['args'] == {'kind': 'signature', 'key': key, **auth}, 'native signature operands')
        if modern:
            (info_start, info_stop), (sig_start, sig_stop) = [tuple(map(nat, span)) for span in records[i]]
            require(start <= info_start < info_stop == sig_start < sig_stop <= stop and
                    raw[sig_start:sig_stop] == sig, 'original signed payload/occurrence')
        signatures.append(dict(job=job, transaction=tx, pool=pool, version=version,
                               variant=0 if modern else None, role=call['role'], index=call['index'],
                               key=key, message=auth['message'], signature=auth['signature'],
                               accepted=call['accepted'], native=call['accepted']))
    if not modern:
        require(len({s['message'] for s in signatures}) == 1, 'older bundle common signing message')
    return calls[0]['accepted'], signatures


def exact_trace(observed, expected):
    require(isinstance(observed, list), 'missing invocation trace')
    require(len(observed) == len(expected), 'invocation inventory')
    for ordinal, (a, b) in enumerate(zip(observed, expected, strict=True)):
        require(isinstance(a, dict) and a.keys() == b.keys(), f'invocation fields at {ordinal}')
        require(all(type(a[k]) is type(v) for k, v in b.items()), f'invocation types at {ordinal}')
        require(a == b, f'invocation operands or decision at {ordinal}: {site(b)}')


def receipt_key(request):
    return digest(request)


def fully_shielded(attempt, signatures):
    """Distinguish a wholly shielded signer from one with only shielded inputs."""
    require({s['pool'] for s in signatures} == {'orchard', 'ironwood'} and
            len({s['transaction'] for s in signatures}) == 1 and
            all(s['version'] == 7 for s in signatures), 'fully shielded V7 signer inventory')
    ordinal = signatures[0]['transaction']
    signer, = [r for r in attempt['resolution']['rows'] if nat(r['ordinal']) == ordinal]
    require(signer['spent'] == [] and signer['created'] == [], 'fully shielded signer has transparent inputs or outputs')
    txid = signer['signing']['txid']
    reversed_txid = hex_bytes(txid, 32)[::-1].hex()
    source_txids = {r['request']['scope']['txid'] for r in attempt['shielded']
                    if nat(r['request']['scope']['ordinal']) == ordinal}
    require(source_txids == {txid}, 'fully shielded signer transaction identity')
    messages = {s['message'] for s in signatures}
    require(len(messages) == len(signatures) and not messages.intersection((txid, reversed_txid)),
            'fully shielded site used a common or TxID message')
    return {'transaction': ordinal, 'txid': txid, 'transparentSpent': 0, 'transparentCreated': 0,
            'sites': len(signatures)}


def compare_attempt(attempt, raw, received_at, generation, exchanges=None, *, enabled,
                    expected='ok', fault=None, failed_site=None, postconstruction=False):
    """Bind one attempt to candidate bytes, process exchanges and verifier invocations.

    Offline prerequisite readback passes exchanges=None and enabled=False; it
    cannot qualify the new worker or any fault. In live use every shielded row
    must be attributable to exactly one recorded byte exchange.
    """
    require(attempt['generation'] == generation and attempt['parent'] == raw[4:36][::-1].hex() and
            attempt['receivedAt'] == received_at, 'attempt source/owner')
    if 'scope' in attempt:
        require(attempt['scope']['block'] == header(raw) and attempt['scope']['generation'] == generation,
                'attempt block identity')
    else:
        require(not attempt.get('shielded'), 'shielded evidence without prepared scope')
    stages = attempt['stages']
    require(attempt['status'] == expected, f"attempt status {attempt['status']} != {expected}: {attempt.get('reason')}")
    if postconstruction:
        require(expected != 'ok' and 'authorized' in stages and 'constructed' in stages and
                stages.index('authorized') < stages.index('constructed'), 'late failure did not cross construction')
    elif expected == 'ok':
        require('authorized' in stages and stages[-1] == 'constructed', 'no authorization before construction')
    else:
        require('authorized' not in stages and 'constructed' not in stages, 'failed candidate crossed authorization')
    if not enabled:
        require('redpallas' not in attempt and fault is None, 'opt-in trace in default path')
    pairs = attempt.get('shielded', [])
    if exchanges is not None:
        match = {receipt_key(row['request']): row for row in exchanges}
        require(len(match) == len(exchanges) == len(pairs), 'physical/canonical shielded inventory')
    changed = []
    canonical = []
    all_native = []
    foreign = any(p['request'] != p['response']['request'] for p in pairs)
    first = ('stale', None) if foreign else None
    last = (-1, -1)
    pool_order = {'sapling': 0, 'orchard': 1, 'ironwood': 2}
    for j, pair in enumerate(pairs):
        q, sent = pair['request'], pair['response']
        tx, _, _ = source_fields(q, raw, generation)
        pool = q['pool']
        position = tx, pool_order[pool]
        require(position > last, 'native job source order or duplicate')
        last = position
        packet = match.get(receipt_key(q)) if exchanges is not None else None
        if exchanges is not None:
            require(packet is not None and packet['request'] == q and packet['delivered'] == sent,
                    'worker did not consume the recorded native exchange')
        original = packet['original'] if packet is not None else sent
        _, sites = bundle_calls(q, original, raw, generation, j)
        all_native.extend(sites)
        if sent != original:
            changed.append((q, original, sent, packet))
        if first is not None:
            continue
        if not sites:
            continue
        if sent['calls'][0]['accepted'] is False:
            first = ('proof', dict(transaction=tx, pool=pool, role='aggregateProof', index=None))
            continue
        for i, s in enumerate(sites, 1):
            if i >= len(sent['calls']) or sent['calls'][i]['args'] != original['calls'][i]['args']:
                canonical = [row for row in canonical if row['job'] != j]
                first = ('association', site(s))
                break
            require({k: v for k, v in original['calls'][i].items() if k != 'accepted'} ==
                    {k: v for k, v in sent['calls'][i].items() if k != 'accepted'}, 'unplanned call relabeling')
            observed = dict(s, native=sent['calls'][i]['accepted'])
            canonical.append(observed)
            if observed['accepted'] != observed['native']:
                first = ('disagreement', site(s))
                break
            if not observed['accepted']:
                first = ('signature', site(s))
                break
        if first is None and len(sent['calls']) > len(original['calls']):
            canonical = [row for row in canonical if row['job'] != j]
            first = ('association', site(sites[-1]))
    if fault is None:
        require(not changed, 'unexpected native intervention')
    else:
        require(len(changed) == 1 and changed[0][3]['fault'] == fault, 'fault not realized exactly once')
        check_intervention(fault, *changed[0][:3])
    wanted = {None: 'proof' if failed_site and failed_site['role'] == 'aggregateProof' else 'signature' if failed_site else None,
              'false-to-true': 'disagreement', 'true-to-false': 'disagreement',
              'replay-labels': 'association', 'missing-binding': 'association', 'surplus-call': 'association',
              'stale-reply': 'stale', 'later-mismatch': 'signature'}[fault]
    require((first and first[0]) == wanted, f'canonical first failure not {wanted}: {first}')
    if failed_site is not None:
        require(first is not None and first[1] == failed_site, 'wrong canonical failure occurrence')
    if enabled:
        exact_trace(attempt.get('redpallas'), canonical)
        reason = {'proof': 'shielded aggregate proof', 'signature': 'RedPallas signature',
                  'disagreement': 'RedPallas disagreement', 'association': 'shielded concrete correspondence'}
        if wanted in reason:
            require(attempt.get('reason') == reason[wanted], 'failure diagnostic class')
        if wanted == 'stale':
            require(not attempt.get('redpallas'), 'stale result entered local verifier')
    local = attempt.get('redpallas', [])
    return {'native': all_native, 'redpallas': local, 'jobs': len(pairs),
            'nativeMessageBytes': dict(Counter(len(s['message']) // 2 for s in all_native)),
            'localMessageBytes': dict(Counter(len(s['message']) // 2 for s in local)),
            'failure': first, 'stages': stages, 'reason': attempt.get('reason'),
            'ownership': [{'request': receipt_key(p['request']), 'delivered': digest(p['response'])} for p in pairs]}


def check_intervention(fault, request, original, sent):
    if fault == 'stale-reply':
        before = original['request']
        old = sent['request']
        after = dict(old, scope=dict(old['scope'], job=before['scope']['job']))
        require(nat(old['scope']['job']) < nat(before['scope']['job']) and before == after and
                dict(sent, request=before) == original, 'stale replay is not the previous same source receipt')
        return
    require(original['request'] == sent['request'] == request, 'intervention changed the echoed job')
    old, new = original['calls'], sent['calls']
    require(dict(sent, calls=old) == original, 'intervention outside the exact call ledger')
    if fault == 'missing-binding':
        require(old[-1]['role'] == 'binding' and new == old[:-1], 'not a binding omission')
        return
    if fault == 'surplus-call':
        require(old[-1]['role'] == 'binding' and new == [*old, old[-1]], 'not a surplus duplicate binding call')
        return
    require(len(old) == len(new), 'intervention changed count')
    differences = [i for i, (a, b) in enumerate(zip(old, new, strict=True)) if a != b]
    require(len(differences) == 1, 'intervention changed multiple calls or no call')
    changed = differences[0]
    a, b = old[changed], new[changed]
    require(a['role'] == 'actionSignature', 'intervention did not reach an Action')
    if fault == 'replay-labels':
        require(request['pool'] == 'ironwood' and dict(b, args=a['args']) == a and b['args'] != a['args'],
                'not a same-count Orchard-to-Ironwood replay')
    else:
        negative = fault == 'false-to-true'
        require(a['accepted'] is not negative and b == dict(a, accepted=negative), 'not the intended decision flip')
        require(request['pool'] == ('ironwood' if fault == 'later-mismatch' else 'orchard'), 'decision at wrong pool')
