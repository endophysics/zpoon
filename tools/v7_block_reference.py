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
import v7_authorization_reference as authorization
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


def _answers(request, proposal):
    """Schedule only after successful coin analysis, in original row order."""
    if 'error' in proposal:
        raise PreparationError(proposal['error'])
    answers = []
    for i, row in enumerate(proposal['rows']):
        if row['signing'] is None:
            raise PreparationError('notV7')
        pools = [s['type'] for s in row['signing']['signatures'] if s['kind'] == 'binding']
        if not pools:
            continue
        if row['coinbase'] and (2 in pools or 3 in pools):
            raise PreparationError('coinbaseShielded')
        for bundle in authorization.inventory(request, i):
            calls = bundle.pop('calls')
            bundle['scope'] = scope(request, row['signing'], bundle['pool'])
            answers.append({'request': bundle, 'calls': calls, 'derived': calls[-1]['args']['key']})
    return answers


def interpreted_answers(q):
    block = expected(q)
    request = dict(q['resolver'], transactions=manifest(q, block['occurrences']))
    return _answers(request, block['resolver'])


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


def _decode_answers(scheduled, supplied):
    """Decode the entire exchange before applying any completion checks."""
    if len(_array(supplied)) != len(scheduled):
        raise EvidenceError('cardinality')
    for expected, answer in zip(scheduled, supplied, strict=True):
        if not compare(_field(answer, 'request'), expected['request']):
            raise EvidenceError('echo')
        if 'rejected' in answer:
            _size(answer, 2)
            raise EvidenceError('representation' if _string(answer['rejected']) else 'reason')
        _size(answer, 3)
        _hex(_field(answer, 'derived'), 'word')
        for call in _array(_field(answer, 'calls')):
            _decode_receipt(call)
    if not scheduled:
        raise EvidenceError('expected nonempty shielded jobs')


def _checked(expected, answer):
    # Compare every represented input in order, never using a truth bit as
    # a substitute for association. The echo was already checked at decode.
    calls = answer['calls']
    return (answer['derived'] == expected['derived'] and len(calls) == len(expected['calls'])
            and all(compare(wanted[k], actual[k])
                    for wanted, actual in zip(expected['calls'], calls, strict=True)
                    for k in ('role', 'index', 'args')))


def _completion(request, proposal, supplied):
    answers = _answers(request, proposal)
    _decode_answers(answers, supplied)
    scheduled = [item['request']['scope'] for item in answers]
    checked = all(_checked(wanted, actual) for wanted, actual in zip(answers, supplied, strict=True))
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
                    resolver['shielded'] = _completion(resolver_request, resolver, q['interpreted'])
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
