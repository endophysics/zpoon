"""Independent original-byte V1--V7 block framing and commitment oracle.

This is construction evidence only: neither authorization validity nor state
installation is asserted. All hash inputs are reconstructed from the supplied
bounded source, never from a candidate observation.
"""
from copy import deepcopy
import hashlib

import mixed_block_reference as old
import v7_reference as wire
import v7_transparent_reference as transparent
import v7_shielded_reference as shielded
import v7_digest_reference as digest
import typed_coin_reference as coins
import orchard_action_reference as action
import sapling_reference as sapling
from v7_authorization_qualification import scope
from v7_legacy_reference import EPOCH
import zip244_reference
import zip229_reference

V7_WORD, V7_GROUP = 0x80000007, 0x8787a320
compare = wire.compare


class ProcessError(ValueError):
    """The probe exits without producing a block observation."""


class TransportError(ProcessError):
    """Malformed or foreign request."""


class PreparationError(ProcessError):
    """Authorization or scheduling failed before reading any answers."""


class EvidenceError(ProcessError):
    """Shielded answer decoding or request echo failed."""


def _fail(kind, code, ordinal=None):
    raise old.ReferenceError(kind, code, ordinal=ordinal)


def _v7_request(source, start, limit, budget, op='exact'):
    b = str(budget)
    return {'bytes': source.hex(), 'start': str(start), 'limit': str(limit),
            'budget': {k: b for k in ('perMap', 'entries', 'payload', 'totalPayload', 'items')},
            'op': op, 'queries': []}


def _v7_plan(source, start, limit, budget, ordinal, framing_only=False):
    req = _v7_request(source, start, limit, budget, 'prefix')
    env = wire.observe(req)
    if 'error' in env:
        if env['error'] == 'resourceRefused' and not framing_only:
            _fail('v7', 'budget', ordinal)
        _fail('wire', 'unsupported' if env['error'] == 'unsupported' else 'transaction', ordinal)
    stop = int(env['stop'])
    req = _v7_request(source, start, stop, budget)
    env = wire.observe(req)
    if framing_only:
        return stop, env, None, None
    for role in ('effects', 'auths'):
        for typ, variant, _ in env['value'][role]:
            if int(variant) != 0 or int(typ) not in range(5) or (role == 'auths' and int(typ) == 1):
                _fail('v7', 'unsupported', ordinal)
    tr, sh = transparent.observe(req), shielded.observe(req)
    for item in (tr, sh):
        if 'error' in item:
            _fail('v7', 'budget' if item['error'] == 'resourceRefused' else 'payload', ordinal)
    for typ, _, body in env['value']['effects']:
        if int(typ) == 1:
            raw = bytes.fromhex(body)
            reader = transparent.Reader(raw, (0, len(raw)))
            try:
                reader.take(12)
                n, _ = reader.number()
                reader.feasible(n, 9)
                for _ in range(n):
                    reader.number()
                    reader.take(8)
                n, _ = reader.number()
                reader.take(n)
                n, _ = reader.number()
                reader.feasible(n, 2)
                reader.take(2*n)
                if n:
                    reader.take(16)
                reader.done()
            except transparent.Failure:
                _fail('v7', 'payload', ordinal)
    return stop, env, tr, sh


def _validate_request(q):
    if not isinstance(q, dict) or not {'id','job','sourceHex','start','limit','countBudget','budget'} <= q.keys() or set(q) - {'id','job','sourceHex','start','limit','countBudget','budget','context','resolver','prefix','framingOnly','interpreted'}:
        _fail('request', 'shape')
    if not isinstance(q['id'], str) or any(type(q[k]) is not int or q[k] < 0 for k in ('job','start','limit','countBudget','budget')):
        _fail('request', 'scalar')
    text = q['sourceHex']
    if not isinstance(text, str):
        _fail('request', 'source-hex')
    try:
        source = bytes.fromhex(text)
    except ValueError:
        _fail('request', 'source-hex')
    if source.hex() != text:
        _fail('request', 'source-hex')
    if q['start'] > q['limit'] or q['limit'] > len(source):
        _fail('request', 'interval')
    if any(k in q and type(q[k]) is not bool for k in ('prefix', 'framingOnly')):
        _fail('request', 'shape')
    return source


def _decode_context(context):
    if not isinstance(context, dict) or set(context) != {'history', 'epoch', 'mode', 'cut'}:
        raise TransportError('invalid context fields')
    if context['mode'] not in ('historyAuthorization', 'other'):
        raise TransportError('invalid commitment mode')
    if type(context['epoch']) is not int or context['epoch'] < 0:
        raise TransportError('transport')
    history = context['history']
    if (not isinstance(history, str) or len(history) != 64 or
        any(c not in '0123456789abcdef' for c in history)):
        raise TransportError('invalid history root')
    try:
        coins.fees._cut(context['cut'])
    except (coins.fees.Invalid, KeyError, TypeError, ValueError) as exc:
        raise TransportError('transport') from exc
    return context


def manifest(q, occurrences):
    return [{'ordinal': str(o['ordinal']), 'selection': None,
             'source': {'bytes': q['sourceHex'], 'start': str(o['span'][0]), 'limit': str(o['span'][1])}}
            for o in occurrences]


def _inspect(request, occurrences, interpreted):
    """Inspect one original cursor at a time, before authorization or coin lookup."""
    error = 'Zcash.Experimental.NU8.Block.Resolver.Error.'
    for i, (row, tx) in enumerate(zip(occurrences, request['transactions'], strict=True)):
        if row['format'] not in ('v5', 'v6', 'v7'):
            return f'{error}unsupported {i}' if interpreted else f'unsupported:{i}'
        if row['ordinal'] != i:
            return f'{error}order {i}'
        if row['format'] == 'v7':
            roots = digest.expected(coins._digest_request(request, tx, 'roots'))
            if roots['status'] != 'ok':
                reason = 'framing' if roots['error'] == 'envelope' else roots['error']
                return f'{error}frame {i} "{reason}"'
            txid = roots['txid']
            if old._display(bytes.fromhex(roots['auth'])) != row['authorizationLeaf']:
                return f'{error}identity {i}'
        else:
            try:
                version, txid, *_ = coins._frame(request, tx)
            except coins.fees.Invalid as exc:
                return f'{error}frame {i} "{exc}"'
            if version == 7:
                return f'{error}identity {i}'
        if old._display(bytes.fromhex(txid)) != row['txid']:
            return f'{error}identity {i}'
    return None


def _job(request, signing, pool, messages):
    """Project the wire request without admitting any field or point."""
    typ = int(pool['type'])
    def signed(record, kind, index):
        site = next(messages, None)
        if site is None or (site['type'], site['kind'], site['index']) != (typ, kind, index):
            raise PreparationError('inventory')
        return {'message': site['digest'], 'signature': record['signature'][2]}

    body = {'balance': int(pool['balance']), 'anchor': pool['anchor'][2] if pool['anchor'] else None}
    if typ == 2:
        name, revision = 'sapling', 'Sapling'
        spends, outputs = [], []
        for i, (_, fields) in enumerate(pool['spends']):
            cv, nf, rk = (field[2] for field in fields)
            spends.append(dict(cv=cv, nf=nf, rk=rk, proof=pool['spendProofs'][i][2],
                               auth=signed(pool['signatures'][i], 'spend', i)))
        for i, (_, fields) in enumerate(pool['outputs']):
            cv, cmu, epk = (field[2] for field in fields[:3])
            outputs.append(dict(cv=cv, cmu=cmu, epk=epk, proof=pool['outputProofs'][i][2]))
        body.update(spends=spends, outputs=outputs)
    else:
        name, revision = ('orchard' if typ == 3 else 'ironwood'), 'PostNu6_3'
        actions = []
        for i, (_, fields) in enumerate(pool['actions']):
            cv, nf, rk, cmx, epk = (field[2] for field in fields[:5])
            actions.append(dict(cv=cv, nf=nf, rk=rk, cmx=cmx, epk=epk,
                                auth=signed(pool['signatures'][i], 'action', i)))
        body.update(flags=int(pool['flags'][2], 16), actions=actions, proof=pool['proof'][2])
    body['binding'] = signed(pool['binding'], 'binding', None)
    return dict(pool=name, revision=revision, scope=scope(request, signing, name), bundle=body)


def schedule(request, proposal, occurrences):
    """Flatten the required owners in transaction and then pool order."""
    if 'error' in proposal:
        raise PreparationError(proposal['error'])
    jobs = []
    for row, occurrence in zip(proposal['rows'], occurrences, strict=True):
        signing = row['signing']
        if signing is None:
            raise PreparationError('notV7')
        pools = [p for p in occurrence['shielded']['pools'] if p['status'] == 'projected']
        if row['coinbase'] and (row['spent'] or any(p['type'] != '4' or p['enableSpends'] for p in pools)):
            raise PreparationError('coinbaseShielded')
        if any(len(p.get(field, ())) >= 65536 for p in pools for field in ('spends', 'outputs', 'actions')):
            raise PreparationError('count')
        messages = (s for s in signing['signatures'] if s['type'] in (2, 3, 4))
        jobs.extend(_job(request, signing, pool, messages) for pool in pools)
        if next(messages, None) is not None:
            raise PreparationError('inventory')
    return jobs


def _field(obj, key):
    if not isinstance(obj, dict):
        raise EvidenceError('object expected')
    if key not in obj:
        raise EvidenceError('property not found: ' + key)
    return obj[key]


def _size(obj, size):
    if not isinstance(obj, dict):
        raise EvidenceError('object expected')
    if len(obj) != size:
        raise EvidenceError('object')


def _array(value):
    if not isinstance(value, list):
        raise EvidenceError('array expected')
    return value


def _string(value):
    if not isinstance(value, str):
        raise EvidenceError('String expected')
    return value


def _hex(value, width_error=None):
    text = _string(value)
    if len(text) % 2:
        raise EvidenceError('odd hex length')
    if any(c not in '0123456789abcdef' for c in text):
        raise EvidenceError('expected lowercase hex')
    if width_error and len(text) != 64:
        raise EvidenceError(width_error)


def _decode_receipt(call):
    _size(call, 4)
    index = _field(call, 'index')
    role = _string(_field(call, 'role'))
    if role in ('spendProof', 'outputProof', 'spendSignature', 'actionSignature'):
        if type(index) is not int or index < 0:
            raise EvidenceError('Natural number expected')
    elif role in ('aggregateProof', 'binding'):
        if index is not None:
            raise EvidenceError('index')
    else:
        raise EvidenceError('role')
    args = _field(call, 'args')
    kind = _string(_field(args, 'kind'))
    if kind == 'proof':
        _size(args, 3)
        for row in _array(_field(args, 'instances')):
            for word in _array(row):
                _hex(word, 'word')
        _hex(_field(args, 'proof'))
    elif kind == 'signature':
        _size(args, 4)
        _hex(_field(args, 'message'), 'message')
        _hex(_field(args, 'key'), 'word')
        _hex(_field(args, 'signature'))
    else:
        raise EvidenceError('kind')
    if type(_field(call, 'accepted')) is not bool:
        raise EvidenceError('Bool expected')


def _refusal(request, failure):
    _size(failure, 5)
    kind, code, _ = (_string(_field(failure, key)) for key in ('kind', 'code', 'detail'))
    site, index = (_field(failure, key) for key in ('site', 'index'))
    if kind != 'invalid':
        if site is not None or index is not None:
            raise EvidenceError('failure location')
        if (kind, code) not in {('unsupported', 'capability'), ('operational', 'unavailable'),
                                ('provider', 'malformed')}:
            raise EvidenceError('failure category')
        raise EvidenceError(kind)
    site = _string(site)
    if request['pool'] == 'sapling':
        points = ('spends.cv', 'spends.rk', 'outputs.cv', 'outputs.epk')
        allowed = {'field-encoding': ('anchor', 'outputs.cmu'), 'point-encoding': points,
                   'small-order': points, 'proof-encoding': ('spends.proof', 'outputs.proof')}
    else:
        allowed = {'field-encoding': ('anchor', 'actions.nf', 'actions.cmx'),
                   'point-encoding': ('actions.cv', 'actions.rk', 'actions.epk'),
                   'identity': ('actions.rk', 'actions.epk'), 'proof-length': ('proof',),
                   'flags': ('flags',)}
    if site not in allowed.get(code, ()):
        raise EvidenceError('failure code or site')
    name, dot, field = site.partition('.')
    value = _field(request['bundle'], name)
    if dot:
        if type(index) is not int or not 0 <= index < len(_array(value)):
            raise EvidenceError('failure index')
        value = _field(value[index], field)
    elif index is not None:
        raise EvidenceError('failure index')
    if site == 'flags':
        if type(value) is not int or value < 0:
            raise EvidenceError('Natural number expected')
    else:
        _hex(value, None)
        if site != 'proof' and len(value) != (384 if code == 'proof-encoding' else 64):
            raise EvidenceError('failure input')
    raise EvidenceError('representation')


def _decode_answers(scheduled, supplied):
    """Decode the entire exchange before applying any completion checks."""
    if len(_array(supplied)) != len(scheduled):
        raise EvidenceError('cardinality')
    for expected, answer in zip(scheduled, supplied, strict=True):
        if not compare(_field(answer, 'request'), expected):
            raise EvidenceError('echo')
        if 'failure' in answer:
            _size(answer, 2)
            _refusal(expected, answer['failure'])
        _size(answer, 3)
        _hex(_field(answer, 'derived'), 'word')
        for call in _array(_field(answer, 'calls')):
            _decode_receipt(call)
    if not scheduled:
        raise EvidenceError('expected nonempty shielded jobs')


def _word(text):
    return int.from_bytes(bytes.fromhex(text), 'little')


def _coordinates(encoded, x, y):
    raw = _word(encoded)
    if not raw:
        return x == y == 0
    q = action.PALLAS_Q
    return (0 < x < q and 0 < y < q and raw == x + ((y & 1) << 255)
            and (y*y - x*x*x - 5) % q == 0)


def _action_row(body, item, row):
    # The EPK is in the request, not in this revision's proof instance.
    if len(row) != 10:
        return False
    anchor, cx, cy, nf, rx, ry, cmx, spends, outputs, cross = map(_word, row)
    flags = body['flags']
    return (anchor == _word(body['anchor']) < action.PALLAS_Q
            and nf == _word(item['nf']) < action.PALLAS_Q
            and cmx == _word(item['cmx']) < action.PALLAS_Q
            and (spends, outputs, cross) == (flags & 1, (flags >> 1) & 1, int(not flags & 4))
            and _coordinates(item['cv'], cx, cy)
            and _word(item['rk']) != 0 and _coordinates(item['rk'], rx, ry))


def _signature(role, index, key, signed):
    return role, index, dict(kind='signature', key=key, **signed)


def _sapling_calls(body):
    """Admit source points and fields and compute the key from the original CVs."""
    calls = []
    for i, s in enumerate(body['spends']):
        row = sapling.spend_inputs(bytes.fromhex(s['cv']), bytes.fromhex(s['rk']),
                                   bytes.fromhex(body['anchor']), bytes.fromhex(s['nf']))
        calls.append(('spendProof', i, dict(kind='proof', instances=[row], proof=s['proof'])))
        calls.append(_signature('spendSignature', i, s['rk'], s['auth']))
    for i, o in enumerate(body['outputs']):
        row = sapling.output_inputs(bytes.fromhex(o['cv']), bytes.fromhex(o['cmu']), bytes.fromhex(o['epk']))
        calls.append(('outputProof', i, dict(kind='proof', instances=[row], proof=o['proof'])))
    def commitments(items):
        return [sapling.point(bytes.fromhex(item['cv'])) for item in items]
    key = sapling.binding_key(commitments(body['spends']), commitments(body['outputs']), body['balance'])
    return calls, key


def _checked(job, answer):
    body, calls, key = job['bundle'], answer['calls'], answer['derived']
    if job['pool'] == 'sapling':
        try:
            expected, computed = _sapling_calls(body)
        except sapling.ReferenceError:
            return False
        if key != computed:
            return False
    else:
        # Shape and pool-specific flag bits were checked in the wire projection.
        # Check the proof rows, but use the *reported* key, not a Pallas fold.
        if not calls or calls[0]['args']['kind'] != 'proof':
            return False
        rows, actions = calls[0]['args']['instances'], body['actions']
        if len(rows) != len(actions) or not all(_action_row(body, a, r) for a, r in zip(actions, rows, strict=True)):
            return False
        expected = [('aggregateProof', None, dict(kind='proof', instances=rows, proof=body['proof']))]
        expected.extend(_signature('actionSignature', i, a['rk'], a['auth']) for i, a in enumerate(actions))
    expected.append(_signature('binding', None, key, body['binding']))
    return len(calls) == len(expected) and all(
        (call['role'], call['index'], call['args']) == wanted
        for call, wanted in zip(calls, expected, strict=True))


def _completion(jobs, supplied):
    _decode_answers(jobs, supplied)
    scheduled = [job['scope'] for job in jobs]
    checked = all(_checked(job, answer) for job, answer in zip(jobs, supplied, strict=True))
    accepted = all(call['accepted'] for answer in supplied for call in answer['calls'])
    variants = [('original', scheduled)]
    if len(scheduled) > 1:
        a, b, *rest = scheduled
        variants.extend([('missing', [a, *rest]),
                         ('foreign-job', [dict(a, job=str(int(a['job']) + 1)), b, *rest]),
                         ('wrong-ordinal', [dict(a, ordinal=b['ordinal']), b, *rest]),
                         ('duplicate', [a, a, *rest]), ('reordered', [b, a, *rest])])
    def outcome(jobs):
        if jobs != scheduled or not checked:
            return 'association'
        return 'covered' if accepted else 'invalid'
    return {'interpreted': supplied, 'attempts': [
        {'name': name, 'jobs': jobs, 'outcome': outcome(jobs)} for name, jobs in variants]}


def _evaluate(q):
    source = _validate_request(q)
    start, limit, budget = q['start'], q['limit'], q['budget']
    if q.get('prefix', False) and not q.get('framingOnly', False):
        _fail('request', 'prefix')
    if not q.get('framingOnly', False) and limit - start > 2_000_000:
        _fail('plan', 'rawLimit')
    header_stop, header = old._header(source, start, limit)
    reader = old._Reader(source, header_stop, limit)
    count, count_start, count_stop = reader.compact('block transaction')
    if count * 10 > limit - reader.at:
        _fail('wire', 'block')
    if count > q['countBudget']:
        _fail('wire', 'countBudget')
    plan, at = [], count_stop
    for ordinal in range(count):
        txstart = at
        try:
            word = int.from_bytes(source[at:at+4], 'little')
            if word == V7_WORD:
                at, env, tr, sh = _v7_plan(source, at, limit, max(budget, limit-at), ordinal, True)
                plan.append((ordinal, 'v7', txstart, at, None, None, None, env, tr, sh))
            else:
                fmt, at, dto, amounts, v5, v6 = old._transaction(source, at, limit)
                plan.append((ordinal, fmt, txstart, at, dto, v5, v6, None, None, None))
        except old.ReferenceError as exc:
            if exc.ordinal is not None: raise
            if exc.kind == 'dto': _fail('plan', 'oldAdmission', ordinal)
            _fail('wire', 'unsupported' if exc.code == 'unsupported-version' else 'transaction', ordinal)
    if not q.get('prefix', False) and at != limit:
        _fail('source', 'trailing-bytes')
    if q.get('framingOnly', False):
        return {'id':q['id'], 'job':q['job'], 'status':'ok', 'span':[start,at],
                'headerSpan':[start,header_stop], 'countSpan':[count_start,count_stop],
                'headerRawHex':source[start:header_stop].hex(), 'count':count,
                'occurrences':[{'ordinal':n, 'format':fmt, 'span':[a,b], 'rawHex':source[a:b].hex(),
                                'rawVersionWord':int.from_bytes(source[a:a+4], 'little'),
                                'envelope':None if env is None else {k:env[k] for k in ('value','intrinsic','headerSpans','maps','stop','effectEnd','joins','reconstructed')}}
                               for n, fmt, a, b, _, _, _, env, _, _ in plan]}
    if count == 0:
        _fail('plan', 'empty')
    if (1 << (count - 1).bit_length()) > 262144:
        _fail('plan', 'paddedLimit')
    # Finish the complete wire inventory before checking any digest domain.
    checked = []
    for ordinal, fmt, a, b, dto, v5, v6, env, tr, sh in plan:
        if fmt == 'v7':
            if b - a > min(budget, 16 * 1024 * 1024):
                _fail('v7', 'budget', ordinal)
            _, env, tr, sh = _v7_plan(source, a, b, budget, ordinal)
        else:
            try:
                if v5 is not None: old._admit_v5(v5)
                if v6 is not None: old._admit_v6(v6)
            except old.ReferenceError:
                _fail('plan', 'oldAdmission', ordinal)
        checked.append((ordinal, fmt, a, b, dto, v5, v6, env, tr, sh))
    plan = checked
    txids, auths, occurrences = [], [], []
    for ordinal, fmt, a, b, dto, v5, v6, env, tr, sh in plan:
        if fmt == 'v7':
            r = digest.expected({'id':q['id'], 'op':'roots', 'route':'pure', 'fault':None,
                                 'job':q['job'], 'occurrence':ordinal, 'source':source.hex(),
                                 'start':a, 'limit':b, 'branch':None, 'budget':budget,
                                 'coins':None, 'site':None, 'signature':None})
            if r['status'] != 'ok': _fail('v7', r['error'], ordinal)
            if any(len(bytes.fromhex(node['input'])) > min(budget, 16 * 1024 * 1024)
                   for node in r['trace']):
                _fail('v7', 'budget', ordinal)
            txid, auth = bytes.fromhex(r['txid']), bytes.fromhex(r['auth'])
            envelope = {k: env[k] for k in ('value','intrinsic','headerSpans','maps','stop','effectEnd','joins','reconstructed')}
        elif v5 is not None or v6 is not None:
            lib, obj = (zip244_reference, v5) if v5 is not None else (zip229_reference, v6)
            txid = bytes.fromhex(lib.txid_tree(obj)['digest'])
            auth = bytes.fromhex(lib.authorization_tree(obj)['digest'])
            dto['hash'], dto['authDigest'] = old._display(txid), old._display(auth)
            envelope = None
        else:
            txid, auth = old._sha256d(source[a:b]), old.PRE_V5_AUTHORIZATION_LEAF
            dto['hash'] = old._display(txid)
            envelope = None
        txids.append(txid); auths.append(auth)
        occurrences.append({'ordinal':ordinal, 'format':fmt, 'span':[a,b], 'rawHex':source[a:b].hex(),
                            'rawVersionWord':int.from_bytes(source[a:a+4], 'little'), 'dto':dto,
                            'envelope':envelope, 'transparent':tr, 'shielded':sh,
                            'txid':old._display(txid), 'authorizationLeaf':old._display(auth)})
    txroot, mutated, txparents = old._transaction_tree(txids)
    authroot, padded, authparents = old._authorization_tree(auths)
    header['hash'] = old._display(old._sha256d(source[start:header_stop]))
    header['rawHex'] = source[start:header_stop].hex()
    header['rawSha256'] = hashlib.sha256(source[start:at]).hexdigest()
    context = _decode_context(q['context']) if 'context' in q else None
    combined = None
    check = None
    if context is not None and context['mode'] != 'historyAuthorization':
        check = 'mode'
    elif context is not None:
        parent = old._from_display(context['history'], 'history')
        message = parent + authroot + old.ZERO32
        combined = {'parentHistoryRoot':old._display(parent), 'authorizationRoot':old._display(authroot),
                    'terminator':old.ZERO32.hex(), 'personalization':'ZcashBlockCommit',
                    'input':message.hex(), 'digest':old._display(old._blake(old.COMMITMENT_PERSONALIZATION, message))}
        parent_id = context['cut']['parentId']
        branch_ok = context['epoch'] != 0 and all(fmt not in ('v5','v6','v7') or int.from_bytes(source[a+8:a+12], 'little') == context['epoch']
                        for _, fmt, a, _, *_ in plan)
        checks = [('mode', context['mode'] == 'historyAuthorization'),
                  ('parentHash', source[start+4:start+36].hex() == parent_id),
                  ('branch', branch_ok), ('merkle', header['merkleRoot'] == old._display(txroot)),
                  ('combined', header['commitment'] == combined['digest'])]
        check = next((name for name, valid in checks if not valid), 'ok')
    resolver = None
    if 'resolver' in q:
        if context is None:
            raise TransportError('resolver requires context')
        if check != 'ok':
            resolver = {'error':'header'}
        else:
            resolver_request = deepcopy(q['resolver'])
            if isinstance(resolver_request, dict) and 'transactions' in resolver_request:
                raise TransportError('transactions must be derived from the block')
            if not isinstance(resolver_request, dict):
                raise TransportError('transport')
            resolver_request['transactions'] = []
            try:
                coins._transport(resolver_request)
            except (coins.fees.Invalid, KeyError, TypeError, ValueError) as exc:
                raise TransportError('transport') from exc
            if (resolver_request['id'] != q['id'] or
                int(resolver_request['job']) != q['job'] or
                int(resolver_request['budget']) != q['budget'] or
                int(resolver_request['epoch']) != context['epoch']):
                raise TransportError('foreign resolver request')
            resolver_request['transactions'] = manifest(q, occurrences)
            parent = {k:deepcopy(resolver_request[k]) for k in ('context','balances','reserve','entries')}
            over_limit = (len(resolver_request['entries']) > 4096 or len(occurrences) > 256 or
                          q['budget'] > 2000000 or sum(o['span'][1]-o['span'][0] for o in occurrences) > 256*1024)
            if over_limit:
                resolver = {'id':q['id'], 'parent':parent, 'error':'limit'}
            elif resolver_request['context'] != context['cut']:
                resolver = {'id':q['id'], 'parent':parent,
                            'error':'Zcash.Experimental.NU8.Block.Resolver.Error.context'}
            elif failure := _inspect(resolver_request, occurrences, 'interpreted' in q):
                resolver = {'id':q['id'], 'parent':parent, 'error':failure}
            else:
                resolver = (coins.expected(resolver_request) if context['epoch'] == EPOCH else
                            {'id':q['id'], 'parent':parent, 'error':'epoch'})
                if 'interpreted' in q:
                    jobs = schedule(resolver_request, resolver, occurrences)
                    resolver['shielded'] = _completion(jobs, q['interpreted'])
    return {'id':q['id'], 'job':q['job'], 'status':'ok', 'span':[start,at],
            'headerSpan':[start,header_stop], 'countSpan':[count_start,count_stop], 'header':header,
            'count':count, 'occurrences':occurrences, 'transactionRoot':old._display(txroot),
            'authorizationRoot':old._display(authroot), 'legacyTailMutated':mutated,
            'duplicateTxids':len(set(txids)) != len(txids),
            'combinedCommitment':None if combined is None else combined['digest'],
            'contextCheck':check, 'resolver':resolver,
            'referenceLayers':{'transactionMerkle':{'leaves':[old._display(x) for x in txids], 'parents':txparents},
                               'authorizationTree':{'leaves':[old._display(x) for x in auths],
                                  'paddedLeaves':[old._display(x) for x in padded], 'parents':authparents},
                               'combinedCommitment':combined}}


def expected(request):
    """Return a deterministic complete observation or an attributed refusal."""
    try:
        return _evaluate(request)
    except old.ReferenceError as exc:
        kind, code = exc.kind, exc.code
        if kind == 'source':
            kind, code = 'wire', 'block'
        return {'id':request.get('id'), 'job':request.get('job'), 'status':'error',
                'error':{'kind':kind, 'code':code, 'ordinal':exc.ordinal}}


def sha_rows(request):
    """Finite SHA256 interpretation for the independently parsed source."""
    # The SHA interpretation is consumed before resolver decoding/refusal.
    result = expected({k:v for k, v in request.items() if k not in ('resolver', 'interpreted')})
    if result['status'] != 'ok' or request.get('framingOnly', False):
        return []
    source = bytes.fromhex(request['sourceHex'])
    rows, seen = [], set()
    def sha(message):
        value = hashlib.sha256(message).digest()
        if message not in seen:
            seen.add(message)
            rows.append({'input':message.hex(), 'digest':value.hex()})
        return value
    def double(message):
        return sha(sha(message))
    a, b = result['span']
    sha(source[a:b])
    a, b = result['headerSpan']
    double(source[a:b])
    for occurrence in result['occurrences']:
        if occurrence['format'] not in ('v5','v6','v7'):
            a, b = occurrence['span']
            double(source[a:b])
    for layer in result['referenceLayers']['transactionMerkle']['parents']:
        for node in layer['nodes']:
            double(bytes.fromhex(node['input']))
    return rows
