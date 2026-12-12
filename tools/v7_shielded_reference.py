"""Independent bounded ZIP 248 shielded payload oracle.

The reviewed outer-envelope oracle is a shared dependency; payload decoding,
key-based association and reconstruction below are independent of the candidate.
"""
import v7_reference as outer

compare = outer.compare


def span(a, b):
    return [str(a), str(b)]


class Failure(Exception):
    def __init__(self, reason):
        self.reason = reason


class Reader:
    def __init__(self, source, bounds):
        self.source = source
        self.pos, self.end = map(int, bounds)

    def take(self, n):
        a = self.pos
        if n > self.end - a:
            raise Failure('truncated')
        self.pos += n
        data = self.source[a:self.pos]
        return [str(a), str(self.pos), data.hex()]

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


def encode_payloads(pool):
    """Encode the materialized structure, never the source payload or its prefixes."""
    def field(value, width=None):
        data = bytes.fromhex(value[2])
        if width is not None and len(data) != width:
            raise ValueError('invalid field width')
        return data

    def item(value, widths):
        fields = value[1]
        if len(fields) != len(widths):
            raise ValueError('invalid item')
        return b''.join(field(f, w) for f, w in zip(fields, widths))

    def record(value, role, index, effect, proof):
        if (value['type'], value['variant'], value['role'], value['index'],
                value['effect'], value['proof']) != (
                pool['type'], '0', role, None if index is None else str(index), effect, proof):
            raise ValueError('invalid signature association')
        info = field(value['info'])
        return outer.compact(len(info)) + info + field(value['signature'], 64)

    if pool['type'] == '2':
        spends, outputs = pool['spends'], pool['outputs']
        effect = outer.compact(len(spends))
        effect += b''.join(item(x, [32, 32, 32]) for x in spends)
        effect += outer.compact(len(outputs))
        effect += b''.join(item(x, [32, 32, 32, 580, 80]) for x in outputs)
        proofs, outproofs, sigs = pool['spendProofs'], pool['outputProofs'], pool['signatures']
        if len(proofs) != len(spends) or len(sigs) != len(spends) or len(outproofs) != len(outputs):
            raise ValueError('invalid Sapling cardinality')
        auth = field(pool['anchor'], 32) if spends else b''
        auth += b''.join(field(p, 192) for p in proofs)
        auth += b''.join(record(s, 'spend', i, spends[i][0], proofs[i][:2]) for i, s in enumerate(sigs))
        auth += b''.join(field(p, 192) for p in outproofs)
    else:
        actions, sigs = pool['actions'], pool['signatures']
        if len(actions) != len(sigs):
            raise ValueError('invalid action cardinality')
        effect = outer.compact(len(actions))
        effect += b''.join(item(x, [32, 32, 32, 32, 32, 580, 80]) for x in actions)
        effect += field(pool['flags'], 1)
        proof = field(pool['proof'])
        if len(proof) != 2720 + 2272 * len(actions):
            raise ValueError('invalid aggregate proof size')
        auth = field(pool['anchor'], 32) + outer.compact(len(proof)) + proof
        auth += b''.join(record(s, 'action', i, actions[i][0], pool['proof'][:2]) for i, s in enumerate(sigs))
    auth += record(pool['binding'], 'binding', None, pool['effect'][3], None)
    return effect, auth


def observe(request):
    source = bytes.fromhex(request['bytes'])
    env = outer.observe({**request, 'op': 'exact', 'queries': []})
    if 'error' in env:
        return {'error': env['error'], 'pool': None, 'stage': 'envelope'}
    values = env['value']
    entries = [values[k] for k in ('deltas', 'effects', 'auths')]
    maps = env['maps']
    bykey = [{int(e[0]): (e, maps[r]['records'][i]) for i, e in enumerate(es)}
             for r, es in enumerate(entries)]
    opaque = []
    for r, es in enumerate(entries):
        for i, e in enumerate(es):
            if int(e[0]) not in (2, 3, 4) or int(e[1]) != 0:
                rec = maps[r]['records'][i]
                a, b = map(int, rec['span'])
                opaque.append([('delta', 'effect', 'auth')[r], str(i), e[0], e[1],
                               [str(a), str(b), source[a:b].hex()]])
    pools = []
    remaining = int(request['budget']['items'])
    for typ in (2, 3, 4):
        found = [m.get(typ) for m in bykey]
        present = next((x for x in found if x is not None), None)
        if present is None:
            pools.append({'type': str(typ), 'variant': None, 'status': 'absent'})
            continue
        variant = present[0][1]
        if variant != '0':
            pools.append({'type': str(typ), 'variant': variant, 'status': 'opaque'})
            continue
        if found[1] is None or found[2] is None:
            return {'error': 'missingCounterpart', 'pool': str(typ), 'stage': 'pair'}
        effect, auth = found[1][1], found[2][1]
        delta = found[0][1] if found[0] else None
        def entry(rec):
            return [rec['ordinal'], rec['span'], rec['lengthSpan'], rec['payloadSpan']]
        pool = {'type': str(typ), 'variant': '0', 'status': 'projected',
                'effect': entry(effect), 'auth': entry(auth),
                'delta': [delta['ordinal'], delta['span'], delta['valueSpan']] if delta else None,
                'balance': found[0][0][2] if delta else '0'}
        stage = 'effect'
        try:
            r = Reader(source, effect['payloadSpan'])
            def items(count, widths):
                nonlocal remaining
                r.feasible(count, sum(widths))
                if count > remaining:
                    raise Failure('resourceRefused')
                remaining -= count
                result = []
                for _ in range(count):
                    a = r.pos
                    fields = [r.take(w) for w in widths]
                    result.append([span(a, r.pos), fields])
                return result
            count, countfield = r.number()
            if typ == 2:
                spends = items(count, [32, 32, 32])
                count2, countfield2 = r.number()
                outputs = items(count2, [32, 32, 32, 580, 80])
                pool.update(spendCount=countfield, outputCount=countfield2, spends=spends, outputs=outputs)
                empty = count + count2 == 0
            else:
                actions = items(count, [32, 32, 32, 32, 32, 580, 80])
                flags = r.take(1) if count else None
                pool.update(actionCount=countfield, actions=actions, flags=flags)
                empty = count == 0
            r.done()
            stage = 'shape'
            if empty:
                raise Failure('empty')
            if typ != 2:
                f = int(flags[2], 16)
                if f & 0xf8 or typ == 3 and f & 4:
                    raise Failure('flags')
                pool.update(enableSpends=bool(f & 1), enableOutputs=bool(f & 2), enableCrossAddress=bool(f & 4))
            stage = 'auth'
            r = Reader(source, auth['payloadSpan'])
            def signatures(n, role, effects, proofs):
                r.feasible(n, 66)
                return [signature(role, i, effects[i][0], proofs[i] if proofs else None) for i in range(n)]
            def signature(role, index, effectspan, proofspan):
                a = r.pos
                size, length = r.number()
                info = r.take(size)
                sig = r.take(64)
                if not size or info[2][:2] == '00' and size != 1:
                    raise Failure('nonCanonical')
                variant_byte = int(info[2][:2], 16)
                associated = [str(int(info[0]) + 1), info[1], info[2][2:]]
                context = None if variant_byte or index is not None and index > 65535 else ('' if index is None else index.to_bytes(2, 'little').hex())
                return {'type': str(typ), 'variant': '0', 'role': role,
                        'index': None if index is None else str(index), 'context': context,
                        'record': span(a, r.pos), 'length': length, 'info': info,
                        'sighashVariant': str(variant_byte), 'associatedData': associated,
                        'signature': sig, 'effect': effectspan, 'proof': proofspan}
            if typ == 2:
                anchor = r.take(32) if count else None
                r.feasible(count, 192)
                spendproofs = [r.take(192) for _ in range(count)]
                sigs = signatures(count, 'spend', spends, [x[:2] for x in spendproofs])
                r.feasible(count2, 192)
                outputproofs = [r.take(192) for _ in range(count2)]
                pool.update(anchor=anchor, spendProofs=spendproofs, outputProofs=outputproofs, signatures=sigs)
            else:
                anchor = r.take(32)
                size, sizefield = r.number()
                proof = r.take(size)
                sigs = signatures(count, 'action', actions, [proof[:2]] * count)
                pool.update(anchor=anchor, proofSize=sizefield, proof=proof, signatures=sigs)
            pool['binding'] = signature('binding', None, effect['payloadSpan'], None)
            r.done()
            stage = 'shape'
            if typ != 2 and size != 2720 + 2272 * count:
                raise Failure('proofSize')
            # Rebuild known bodies from the materialized fields and derived lengths.
            effect_bytes, auth_bytes = encode_payloads(pool)
            entries[1][int(effect['ordinal'])][2] = effect_bytes.hex()
            entries[2][int(auth['ordinal'])][2] = auth_bytes.hex()
            pools.append(pool)
        except Failure as exc:
            return {'error': exc.reason, 'pool': str(typ), 'stage': stage}
    return {'start': request['start'], 'stop': env['stop'], 'pools': pools,
            'opaque': opaque, 'reconstructed': outer.encode(values).hex()}
