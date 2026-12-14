"""Independent ZIP 248/273 type-0 structural oracle (selected source pin).

The previously reviewed, independently authored envelope oracle is reused.
No Script, funding, authorization, or deployment validity is inferred.
"""
import v7_reference as outer

compare = outer.compare


class Failure(Exception):
    pass


class Reader:
    def __init__(self, source, bounds):
        self.source = source
        self.pos, self.end = map(int, bounds)

    def take(self, n):
        a = self.pos
        if n > self.end - a:
            raise Failure('truncated')
        self.pos += n
        return [str(a), str(self.pos), self.source[a:self.pos].hex()]

    def number(self):
        a = self.pos
        tag = int(self.take(1)[2], 16)
        n = tag
        if tag >= 253:
            width = {253: 2, 254: 4, 255: 8}[tag]
            n = int.from_bytes(bytes.fromhex(self.take(width)[2]), 'little')
            if n < {253: 253, 254: 65536, 255: 4294967296}[tag]:
                raise Failure('nonCanonical')
        return n, [str(a), str(self.pos), self.source[a:self.pos].hex()]

    def feasible(self, n, width):
        if n > (self.end - self.pos) // width:
            raise Failure('truncated')

    def done(self):
        if self.pos != self.end:
            raise Failure('trailingBytes')


def span(a, b):
    return [str(a), str(b)]


def encode_payloads(obj):
    """Rebuild from materialized fields, never from retained payload bytes."""
    def field(f, width=None):
        b = bytes.fromhex(f[2])
        if width is not None and len(b) != width:
            raise ValueError('invalid width')
        return b
    def word(v, width, signed=False):
        b = field(v[1], width)
        if int.from_bytes(b, 'little', signed=signed) != int(v[0]):
            raise ValueError('inconsistent scalar')
        return b
    def inp(x):
        return field(x['hash'], 32) + word(x['prevoutIndex'], 4) + word(x['sequence'], 4)
    def out(x):
        b = word(x['value'], 8, True)
        if x['kind'] == 'legacy':
            s = field(x['scriptPubKey'])
            return b + outer.compact(len(s)) + s
        if x['kind'] != 'pq':
            raise ValueError('invalid kind')
        return b + word(x['format'], 1) + word(x['scheme'], 1) + field(x['commitment'], 32)
    ins, pins = obj['inputs'], obj['pqInputs']
    outputs = obj['outputs']
    legacy = [x for x in outputs if x['kind'] == 'legacy']
    pq = [x for x in outputs if x['kind'] == 'pq']
    if outputs != legacy + pq or not (ins or pins or outputs):
        raise ValueError('invalid output order or empty bundle')
    for offset, xs in ((0, legacy), (len(legacy), pq)):
        for i, x in enumerate(xs):
            if x['index'] != str(i) or x['ordinal'] != str(offset + i):
                raise ValueError('invalid output association')
    effect = (outer.compact(len(ins)) + b''.join(map(inp, ins)) +
              outer.compact(len(legacy)) + b''.join(map(out, legacy)) +
              outer.compact(len(pins)) + b''.join(map(inp, pins)) +
              outer.compact(len(pq)) + b''.join(map(out, pq)))
    lock = obj['lockTime']
    if bool(ins or pins) != (lock is not None):
        raise ValueError('invalid lock presence')
    if lock is not None:
        effect += word(lock, 4)
    auth = b''
    for kind, xs in (('legacy', ins), ('pq', pins)):
        for i, x in enumerate(xs):
            if x['kind'] != kind or x['index'] != str(i):
                raise ValueError('invalid input association')
            a = x['auth']
            info, script = field(a['info']), field(a['scriptSig'])
            if not info or (info[0] == 0 and len(info) != 1) or int(a['variant']) != info[0] or field(a['associatedData']) != info[1:]:
                raise ValueError('invalid metadata')
            auth += outer.compact(len(info)) + info + outer.compact(len(script)) + script
    if bool(ins or pins) != (obj['auth'] is not None):
        raise ValueError('invalid auth presence')
    return effect, auth if ins or pins else None


def observe(request):
    source = bytes.fromhex(request['bytes'])
    env = outer.observe({**request, 'op': 'exact', 'queries': []})
    if 'error' in env:
        return {'stage': 'envelope', 'error': env['error']}
    values, maps = env['value'], env['maps']
    entries = [values[k] for k in ('deltas', 'effects', 'auths')]
    found = [next(((e, maps[r]['records'][i]) for i, e in enumerate(es) if e[0] == '0'), None)
             for r, es in enumerate(entries)]
    opaque = []
    for role, es in enumerate(entries):
        for i, e in enumerate(es):
            # Reassembly rewrites bodies only. Every physical delta stays in place.
            if role == 0 or e[:2] != ['0', '0']:
                rec = maps[role]['records'][i]
                a, b = map(int, rec['span'])
                opaque.append([('delta', 'effect', 'auth')[role], str(i), e[0], e[1], [str(a), str(b), source[a:b].hex()]])
    present = next((x for x in found if x is not None), None)
    base = {'start': request['start'], 'stop': env['stop'], 'opaque': opaque}
    if present is None or present[0][1] != '0':
        base.update(transparent={'type': '0', 'variant': None if present is None else present[0][1],
                                 'status': 'absent' if present is None else 'opaque'}, reconstructed=outer.encode(values).hex())
        return base
    if found[1] is None:
        return {'stage': 'pair', 'error': 'missingEffect'}
    effect = found[1][1]
    auth = found[2][1] if found[2] else None
    delta = found[0][1] if found[0] else None
    def entry(rec):
        return [rec['ordinal'], rec['span'], rec['lengthSpan'], rec['payloadSpan']]
    obj = {'type': '0', 'variant': '0', 'status': 'projected', 'effect': entry(effect),
           'auth': entry(auth) if auth else None,
           'delta': [delta['ordinal'], delta['span'], delta['valueSpan']] if delta else None,
           'balance': found[0][0][2] if delta else '0',
           'coinbase': any(e[0] == '1' for e in entries[1])}
    stage = 'effect'
    try:
        r = Reader(source, effect['payloadSpan'])
        remaining = int(request['budget']['items'])
        counts = []
        def items(width, parser):
            nonlocal remaining
            n, f = r.number(); counts.append(f)
            r.feasible(n, width)
            if n > remaining:
                raise Failure('resourceRefused')
            remaining -= n
            return [parser(i) for i in range(n)]
        def scalar(width, signed=False):
            f = r.take(width)
            return [str(int.from_bytes(bytes.fromhex(f[2]), 'little', signed=signed)), f]
        def input_record(kind, i):
            a = r.pos
            h, index, sequence = r.take(32), scalar(4), scalar(4)
            return {'kind': kind, 'index': str(i), 'span': span(a, r.pos), 'hash': h,
                    'prevoutIndex': index, 'sequence': sequence}
        def output_record(kind, i, offset):
            a = r.pos
            value = scalar(8, True)
            x = {'kind': kind, 'index': str(i), 'ordinal': str(offset+i), 'value': value}
            if kind == 'legacy':
                n, length = r.number(); x.update(scriptLength=length, scriptPubKey=r.take(n))
            else:
                x.update(format=scalar(1), scheme=scalar(1), commitment=r.take(32))
            x['span'] = span(a, r.pos)
            return x
        ins = items(40, lambda i: input_record('legacy', i))
        outs = items(9, lambda i: output_record('legacy', i, 0))
        pins = items(40, lambda i: input_record('pq', i))
        pouts = items(42, lambda i: output_record('pq', i, len(outs)))
        lock = scalar(4) if ins or pins else None
        r.done()
        stage = 'shape'
        if not (ins or outs or pins or pouts):
            raise Failure('empty')
        stage = 'pair'
        if (ins or pins) and auth is None:
            raise Failure('missingAuth')
        if not (ins or pins) and auth is not None:
            raise Failure('surplusAuth')
        stage = 'auth'
        if auth:
            r = Reader(source, auth['payloadSpan'])
            for xs in (ins, pins):
                r.feasible(len(xs), 3)
                for x in xs:
                    a = r.pos
                    n, length = r.number(); info = r.take(n)
                    m, slength = r.number(); script = r.take(m)
                    if not n or (info[2][:2] == '00' and n != 1):
                        raise Failure('nonCanonical')
                    associated = [str(int(info[0])+1), info[1], info[2][2:]]
                    x['auth'] = {'span': span(a, r.pos), 'infoLength': length, 'info': info,
                                 'variant': str(int(info[2][:2], 16)), 'associatedData': associated,
                                 'scriptLength': slength, 'scriptSig': script}
            r.done()
        money = 2100000000000000
        obj.update(counts=counts, lockTime=lock, inputs=ins, pqInputs=pins, outputs=outs+pouts,
                   checks={'legacyValues': all(0 <= int(x['value'][0]) <= money for x in outs),
                           'pqCreation': all(0 <= int(x['value'][0]) <= money and x['format'][0] == '0' and x['scheme'][0] == '1' for x in pouts),
                           'pqNonNull': all(not (x['hash'][2] == '00'*32 and x['prevoutIndex'][0] == '4294967295') for x in pins),
                           'coinbaseInputs': not obj['coinbase'] or not (ins or pins),
                           'pqVariants': all(x['auth']['variant'] == '0' for x in pins),
                           'legacyVariants': all(x['auth']['variant'] == '0' for x in ins)})
        eb, ab = encode_payloads(obj)
        entries[1][int(effect['ordinal'])][2] = eb.hex()
        if auth:
            entries[2][int(auth['ordinal'])][2] = ab.hex()
        base.update(transparent=obj, reconstructed=outer.encode(values).hex())
        return base
    except Failure as exc:
        return {'stage': stage, 'error': str(exc)}
