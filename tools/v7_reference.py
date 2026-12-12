"""Independent ZIP 248 V7 outer-wire oracle; no candidate code is imported."""
from __future__ import annotations

SOURCE = 'fe4349d6a619e05226c261a9b2517c86a5fe18bf'
ZIP = '4d381fe5c007aa77771d289c2918c835ddf96bb07f5b3ecebfea21b8d1181cbf'
MAX = (1 << 64) - 1

class Refusal(Exception):
    def __init__(self, error, position):
        self.error, self.position = error, position


def compact(n):
    if not 0 <= n <= MAX:
        raise ValueError('CompactSize out of range')
    if n < 253:
        return bytes([n])
    width, tag = (2, 253) if n <= 0xffff else (4, 254) if n <= 0xffffffff else (8, 255)
    return bytes([tag]) + n.to_bytes(width, 'little')


def canonical(value):
    maps = [value['deltas'], value['effects'], value['auths']]
    seen = {}
    for entries in maps:
        previous = -1
        for typ, variant, _ in entries:
            typ, variant = int(typ), int(variant)
            if not (0 <= typ <= MAX and 0 <= variant <= MAX and typ > previous):
                return False
            if typ in seen and seen[typ] != variant:
                return False
            previous = typ
            seen[typ] = variant
    effects = {int(t): int(v) for t, v, _ in maps[1]}
    return (all(effects.get(int(t)) == int(v) for t, v, _ in maps[2]) and
            all(-(1 << 63) <= int(n) < (1 << 63) and int(n) != 0 for _, _, n in maps[0]))


def encode(value):
    h = [int(x) for x in value['header']]
    if len(h) != 4 or h[:2] != [0x80000007, 0x8787a320] or any(not 0 <= x < (1 << 32) for x in h) or not canonical(value):
        raise ValueError('nonCanonical')
    out = bytearray().join(x.to_bytes(4, 'little') for x in h)
    for role, entries in enumerate((value['deltas'], value['effects'], value['auths'])):
        out.extend(compact(len(entries)))
        for typ, variant, body in entries:
            out.extend(compact(int(typ))); out.extend(compact(int(variant)))
            if role == 0:
                out.extend(int(body).to_bytes(8, 'little', signed=True))
            else:
                b = bytes.fromhex(body)
                out.extend(compact(len(b))); out.extend(b)
    return bytes(out)


def compare(expected, actual):
    """Strict typed comparison, including all keys and every list element."""
    if type(expected) is not type(actual):
        return False
    if isinstance(expected, dict):
        return expected.keys() == actual.keys() and all(compare(v, actual[k]) for k, v in expected.items())
    if isinstance(expected, list):
        return len(expected) == len(actual) and all(compare(a, b) for a, b in zip(expected, actual))
    return expected == actual


def observe(request):
    op = request['op']; budget = request['budget']
    result = {'source': SOURCE, 'zip': ZIP, 'op': op, 'budget': budget}
    if op == 'write':
        try:
            encoded = encode(request['value'])
        except (ValueError, OverflowError):
            result.update(error='nonCanonical', position=None); return result
        leading = bytes.fromhex(request['leading'])
        if len(leading) + len(encoded) > int(budget['output']):
            result.update(error='resourceRefused', position=None)
        else:
            result['encoded'] = (leading + encoded).hex()
        return result
    source = bytes.fromhex(request['bytes']); start = int(request['start']); limit = int(request['limit'])
    result.update(start=request['start'], limit=request['limit'])
    pos = start
    def take(n):
        nonlocal pos
        p = pos
        if n > limit - pos:
            raise Refusal('truncated', p)
        pos += n
        return source[p:pos]
    def number():
        nonlocal pos
        p = pos
        tag = take(1)[0]
        if tag < 253: return tag
        width = {253: 2, 254: 4, 255: 8}[tag]
        try: n = int.from_bytes(take(width), 'little')
        except Refusal: raise Refusal('truncated', p)
        if n < {253: 253, 254: 65536, 255: 4294967296}[tag]:
            raise Refusal('nonCanonical', p)
        return n
    def span(a, b): return [str(a), str(b)]
    try:
        if start < 0 or limit < start or limit > len(source): raise Refusal('invalidCursor', start)
        header = []; header_spans = []
        for i in range(4):
            p = pos; header.append(int.from_bytes(take(4), 'little')); header_spans.append(span(p, pos))
            if i == 1 and header != [0x80000007, 0x8787a320]: raise Refusal('unsupported', start)
        values = []; maps = []; total_entries = 0; total_payload = 0; payload_refused = False
        effect_end = None
        for role, name in enumerate(('delta', 'effect', 'auth')):
            map_start = pos; count = number(); count_end = pos
            if count > (limit - pos) // (10 if role == 0 else 3): raise Refusal('truncated', map_start)
            if count > min(int(budget['perMap']), int(budget['entries']) - total_entries): raise Refusal('resourceRefused', map_start)
            total_entries += count; entries = []; records = []
            for ordinal in range(count):
                p = pos; typ = number(); type_end = pos; variant = number(); variant_end = pos
                record = {'ordinal': str(ordinal), 'span': None, 'typeSpan': span(p, type_end), 'variantSpan': span(type_end, variant_end)}
                if role == 0:
                    body_start = pos; body = int.from_bytes(take(8), 'little', signed=True)
                    record['valueSpan'] = span(body_start, pos); body = str(body)
                else:
                    length_start = pos; length = number(); payload_start = pos
                    body = take(length).hex(); total_payload += length
                    payload_refused |= length > int(budget['payload']) or total_payload > int(budget['totalPayload'])
                    record.update(lengthSpan=span(length_start, payload_start), payloadSpan=span(payload_start, pos), length=str(length), scope={'start': str(payload_start), 'limit': str(pos), 'exact': True, 'under': length == 0, 'over': False, 'wrongSource': False, 'wrongLimit': False})
                record['span'] = span(p, pos); records.append(record); entries.append([str(typ), str(variant), body])
            values.append(entries); maps.append({'role': name, 'span': span(map_start, pos), 'countSpan': span(map_start, count_end), 'records': records})
            if role == 1: effect_end = pos
        value = {'header': list(map(str, header)), 'deltas': values[0], 'effects': values[1], 'auths': values[2]}
        if payload_refused: raise Refusal('resourceRefused', pos)
        if not canonical(value): raise Refusal('nonCanonical', pos)
        if op != 'prefix' and pos != limit: raise Refusal('trailingBytes', pos)
        intrinsic = header[2] != 0 and header[3] <= 499999999
        if op == 'checked' and not intrinsic: raise Refusal('intrinsic', start)
        joins = []
        for query in request['queries']:
            found = [next(((i, e) for i, e in enumerate(es) if int(e[0]) == int(query)), None) for es in values]
            entry = next((x[1] for x in found if x is not None), None)
            joins.append({'typeId': query, 'variant': entry[1] if entry else None, 'delta': str(found[0][0]) if found[0] else None, 'effect': str(found[1][0]) if found[1] else None, 'auth': str(found[2][0]) if found[2] else None, 'deltaValue': found[0][1][2] if found[0] else '0'})
        result.update(value=value, intrinsic=intrinsic, headerSpans=header_spans, maps=maps, stop=str(pos), effectEnd=str(effect_end), joins=joins, reconstructed=source[start:pos].hex())
    except Refusal as e:
        result.update(error=e.error, position=str(e.position))
    return result
