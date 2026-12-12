"""Deterministic source-authored V7 corpus and evidence-consumer controls."""
from copy import deepcopy
import v7_reference as ref

HEADER = '0700008020a387875b16a53700000000'
EMPTY = HEADER + '000000'
BUDGET = {'perMap': '1000', 'entries': '2000', 'payload': '100000', 'totalPayload': '200000'}

# Frozen independently of the generated case list; positives are mandatory too.
REQUIRED = {
    'header': {'empty', 'wrong-flag', 'wrong-version', 'wrong-group', 'cross-v5', 'cross-v6', 'short-word', 'short-group', 'raw-branch-zero', 'checked-branch-zero', 'checked-expiry'},
    'framing': {'missing-auth', 'nonzero-start', 'bounded', 'invalid-cursor', 'five-word', 'prefix-suffix', 'exact-suffix', 'two-first', 'two-second'},
    'maps': {'sparse', 'delta-only', 'effect-only', 'orphan', 'variant-mismatch', 'delta-zero', 'numeric-order', 'duplicate-delta', 'duplicate-effect', 'duplicate-auth', 'descending-delta', 'descending-effect', 'descending-auth', 'duplicate-variant'},
    'compact': {'widths', 'count-252', 'count-253', 'overlong-count', 'overlong-type', 'overlong-variant', 'overlong-length', 'short-compact', 'huge-count', 'huge-length'},
    'payload': {'empty-payload', 'opaque', 'truncated-payload', 'length-252', 'length-253', 'length-65535', 'length-65536'},
    'budget': {'budget-fit', 'budget-entries', 'budget-per-map', 'budget-payload', 'budget-total', 'budget-roomy'},
    'writer': {'write-valid', 'write-prefix', 'write-budget', 'write-zero', 'write-duplicate', 'write-orphan', 'write-variant', 'write-overflow'},
    'generated': {'generated-0', 'generated-1', 'generated-2', 'generated-3', 'generated-4', 'generated-5', 'generated-6', 'generated-7'},
}

REQUIRED['header'].update({
    'checked-unknown-branch', 'raw-high-expiry', 'checked-expiry-edge',
    'truncated-branch', 'truncated-expiry', 'v5-word-v7-group', 'v6-word-v7-group',
})
REQUIRED['maps'].update({
    'effect-auth-variant', 'duplicate-variant-delta', 'duplicate-variant-auth',
    'numeric-order-delta', 'numeric-order-auth',
})
REQUIRED['payload'].update({
    'equal-width-distinct', 'known-empty-transparent', 'forbidden-effect-placement',
    'altered-length-valid',
})
REQUIRED['framing'].update({'nested-first-prefix', 'nested-first-exact', 'nested-second-exact', 'bounded-truncation'})
REQUIRED['budget'].update({'aggregate-maps', 'zero-budgets', 'identifier-not-index', 'payload-before-canonical'})
REQUIRED['compact'].update({
    'count-32-huge', 'count-64-huge', 'count-32-short', 'count-64-short',
    'length-32-huge', 'length-64-huge', 'length-32-short', 'length-64-short',
})
REQUIRED['writer'].update({
    'write-signed-underflow', 'write-signed-overflow', 'write-header-overflow',
    'write-variant-overflow', 'write-bad-order', 'write-cap-exact',
    'write-cap-one-under',
})

# Literal result categories and failure positions are independent of the oracle.
POSITIVE = {
    'empty', 'raw-branch-zero', 'checked-unknown-branch', 'raw-high-expiry',
    'checked-expiry-edge', 'nonzero-start', 'bounded', 'prefix-suffix',
    'two-first', 'two-second', 'nested-first-prefix', 'nested-first-exact', 'nested-second-exact',
    'identifier-not-index',
    'sparse', 'delta-only', 'effect-only', 'numeric-order', 'numeric-order-delta',
    'numeric-order-auth', 'widths', 'count-252', 'count-253', 'empty-payload',
    'opaque', 'equal-width-distinct', 'known-empty-transparent',
    'forbidden-effect-placement', 'altered-length-valid', 'length-252',
    'length-253', 'length-65535', 'length-65536', 'budget-fit', 'budget-roomy',
    'zero-budgets', 'write-valid', 'write-prefix', 'write-cap-exact',
    'generated-0', 'generated-1', 'generated-2', 'generated-3',
    'generated-4', 'generated-5', 'generated-6', 'generated-7',
}
FAILURES = {
    'wrong-flag': ('unsupported', '0'), 'wrong-version': ('unsupported', '0'),
    'wrong-group': ('unsupported', '0'), 'cross-v5': ('unsupported', '0'),
    'cross-v6': ('unsupported', '0'), 'v5-word-v7-group': ('unsupported', '0'),
    'v6-word-v7-group': ('unsupported', '0'), 'short-word': ('truncated', '0'),
    'short-group': ('truncated', '4'), 'truncated-branch': ('truncated', '8'),
    'truncated-expiry': ('truncated', '12'), 'checked-branch-zero': ('intrinsic', '0'),
    'checked-expiry': ('intrinsic', '0'), 'missing-auth': ('truncated', '18'),
    'invalid-cursor': ('invalidCursor', '20'), 'five-word': ('trailingBytes', '19'),
    'exact-suffix': ('trailingBytes', '19'), 'orphan': ('nonCanonical', '22'),
    'variant-mismatch': ('nonCanonical', '32'), 'delta-zero': ('nonCanonical', '29'),
    'duplicate-delta': ('nonCanonical', '39'), 'descending-delta': ('nonCanonical', '39'),
    'duplicate-effect': ('nonCanonical', '25'), 'descending-effect': ('nonCanonical', '25'),
    'duplicate-auth': ('nonCanonical', '31'), 'descending-auth': ('nonCanonical', '31'),
    'duplicate-variant': ('nonCanonical', '25'),
    'effect-auth-variant': ('nonCanonical', '25'),
    'duplicate-variant-delta': ('nonCanonical', '39'),
    'duplicate-variant-auth': ('nonCanonical', '28'),
    'overlong-count': ('nonCanonical', '16'), 'overlong-type': ('nonCanonical', '18'),
    'overlong-variant': ('nonCanonical', '19'), 'overlong-length': ('nonCanonical', '20'),
    'short-compact': ('truncated', '16'), 'huge-count': ('truncated', '16'),
    'huge-length': ('truncated', '29'), 'truncated-payload': ('truncated', '21'),
    'bounded-truncation': ('truncated', '21'), 'payload-before-canonical': ('resourceRefused', '23'),
    'count-32-huge': ('truncated', '16'), 'count-64-huge': ('truncated', '16'),
    'count-32-short': ('truncated', '16'), 'count-64-short': ('truncated', '16'),
    'length-32-huge': ('truncated', '25'), 'length-64-huge': ('truncated', '29'),
    'length-32-short': ('truncated', '20'), 'length-64-short': ('truncated', '20'),
    'budget-entries': ('resourceRefused', '17'), 'budget-per-map': ('resourceRefused', '17'),
    'budget-payload': ('resourceRefused', '28'), 'budget-total': ('resourceRefused', '28'),
    'aggregate-maps': ('resourceRefused', '27'), 'write-budget': ('resourceRefused', None),
    'write-cap-one-under': ('resourceRefused', None), 'write-zero': ('nonCanonical', None),
    'write-duplicate': ('nonCanonical', None), 'write-orphan': ('nonCanonical', None),
    'write-variant': ('nonCanonical', None), 'write-overflow': ('nonCanonical', None),
    'write-signed-underflow': ('nonCanonical', None), 'write-signed-overflow': ('nonCanonical', None),
    'write-header-overflow': ('nonCanonical', None), 'write-variant-overflow': ('nonCanonical', None),
    'write-bad-order': ('nonCanonical', None),
}

def value(ds=(), es=(), aus=(), header=None):
    return {'header': header or ['2147483655', '2273813280', '933566043', '0'],
            'deltas': [list(x) for x in ds], 'effects': [list(x) for x in es], 'auths': [list(x) for x in aus]}


def request(data, op='exact', start=0, limit=None, budget=None, queries=('0', '1', '2', '255', '256', '18446744073709551615')):
    data = bytes.fromhex(data) if isinstance(data, str) else data
    return {'op': op, 'bytes': data.hex(), 'start': str(start), 'limit': str(len(data) if limit is None else limit), 'budget': dict(budget or BUDGET), 'queries': list(queries)}


def wire(v):
    return ref.encode(v)


def unchecked(ds=(), es=(), aus=()):
    out = bytearray.fromhex(HEADER)
    for role, entries in enumerate((ds, es, aus)):
        out.extend(ref.compact(len(entries)))
        for t, v, b in entries:
            out.extend(ref.compact(int(t)) + ref.compact(int(v)))
            if role == 0:
                out.extend(int(b).to_bytes(8, 'little', signed=True))
            else:
                payload = bytes.fromhex(b)
                out.extend(ref.compact(len(payload)) + payload)
    return bytes(out)


def cases():
    rows = []
    def add(family, ident, req):
        rows.append({'id': ident, 'family': family, 'request': req})

    def dec(family, ident, data, **kw):
        add(family, ident, request(data, **kw))

    dec('header', 'empty', EMPTY)
    for name, prefix in [('wrong-flag','07000000'), ('wrong-version','08000080'), ('wrong-group','00000000'), ('cross-v5','0a27a726'), ('cross-v6','98b684d8')]:
        raw = bytearray.fromhex(EMPTY)
        offset = 0 if name in ('wrong-flag', 'wrong-version') else 4
        raw[offset:offset+4] = bytes.fromhex(prefix)
        dec('header', name, raw)
    dec('header', 'short-word', '0700')
    dec('header', 'short-group', '0700008020a3')
    zero = bytearray.fromhex(EMPTY)
    zero[8:12] = bytes(4)
    dec('header', 'raw-branch-zero', zero)
    dec('header', 'checked-branch-zero', zero, op='checked')
    high = bytearray.fromhex(EMPTY)
    high[12:16] = (500000000).to_bytes(4, 'little')
    dec('header', 'checked-expiry', high, op='checked')
    dec('framing', 'missing-auth', EMPTY[:-2])
    dec('framing', 'nonzero-start', 'aabb' + EMPTY, start=2)
    dec('framing', 'bounded', 'aabb' + EMPTY + 'cc', start=2, limit=21)
    dec('framing', 'invalid-cursor', EMPTY, start=20)
    dec('framing', 'five-word', HEADER + '00000000000000')
    dec('framing', 'prefix-suffix', EMPTY + 'ff', op='prefix')
    dec('framing', 'exact-suffix', EMPTY + 'ff')
    other = wire(value(es=[('9','3','abcd')]))
    both = bytes.fromhex(EMPTY) + other
    dec('framing', 'two-first', both, op='prefix')
    dec('framing', 'two-second', both, start=19)
    sparse = value([('1','2','-9223372036854775808'),('256','4','9223372036854775807')], [('2','9','aa'),('256','4','bbcc')], [('256','4','dd')])
    dec('maps', 'sparse', wire(sparse))
    dec('maps', 'delta-only', wire(value([('1','0','1')])))
    dec('maps', 'effect-only', wire(value(es=[('9','99','00')])))
    dec('maps', 'orphan', unchecked(aus=[('1','0','')]))
    dec('maps', 'variant-mismatch', unchecked([('1','1','1')],[('1','2','')]))
    dec('maps', 'delta-zero', unchecked([('1','0','0')]))
    dec('maps','numeric-order',wire(value(es=[('255','0',''),('256','0','')])))
    for role in range(3):
        for label, keys in [('duplicate', (1,1)), ('descending', (2,1))]:
            maps = [[], [], []]
            maps[role] = [(str(k), '0', '1' if role == 0 else '') for k in keys]
            if role == 2:
                maps[1] = [('1', '0', ''), ('2', '0', '')]
            dec('maps',label+'-'+('delta','effect','auth')[role],unchecked(*maps))
    dec('maps','duplicate-variant',unchecked(es=[('1','0',''),('1','1','')]))
    widths = ['252','253','65535','65536','4294967295','4294967296','18446744073709551615']
    dec('compact','widths',wire(value(es=[(x,x,'') for x in widths])))
    for n in (252, 253):
        dec('compact',f'count-{n}',wire(value(es=[(str(k),'0','') for k in range(n)])))
    dec('compact','overlong-count',HEADER+'fd00000000')
    dec('compact','overlong-type',HEADER+'0001fd0100000000')
    dec('compact','overlong-variant',HEADER+'000101fd00000000')
    dec('compact','overlong-length',HEADER+'00010100fd000000')
    dec('compact', 'short-compact', HEADER + 'fd01')
    dec('compact', 'huge-count', HEADER + 'ffffffffffffffffff')
    dec('compact','huge-length',HEADER+'00010100ffffffffffffffffff00')
    dec('payload','empty-payload',wire(value(es=[('10','4','')],aus=[('10','4','')])) )
    dec('payload','opaque',wire(value(es=[('42','99','0700008020a38787000000'),('43','1','0102')],aus=[('42','99','0102'),('43','1','0102')])))
    dec('payload','truncated-payload',HEADER+'0001010004aabb')
    for n in (252, 253, 65535, 65536):
        dec('payload',f'length-{n}',wire(value(es=[('7','0','a5' * n)])))
    budget_value = wire(value(es=[('1','0','aabb'),('2','0','cc')]))
    for ident, changes in [('budget-fit',{'perMap':'2','entries':'2','payload':'2','totalPayload':'3'}),('budget-entries',{'entries':'1'}),('budget-per-map',{'perMap':'1'}),('budget-payload',{'payload':'1'}),('budget-total',{'totalPayload':'2'}),('budget-roomy',{})]:
        b = dict(BUDGET)
        b.update(changes)
        dec('budget', ident, budget_value, budget=b)
    def wr(ident, v, leading='', output='10000'):
        add('writer',ident,{'op':'write','value':v,'leading':leading,'budget':{'output':output}})
    wr('write-valid', sparse)
    wr('write-prefix', sparse, 'aabb')
    wr('write-budget', sparse, output='1')
    wr('write-zero', value([('1','0','0')]))
    wr('write-duplicate', value(es=[('1','0',''),('1','0','')]))
    wr('write-orphan', value(aus=[('1','0','')]))
    wr('write-variant', value([('1','1','1')],[('1','2','')]))
    wr('write-overflow', value(es=[(str(1<<64),'0','')]))
    for i in range(8):
        bases = (1, 253, 65536)
        ds = [(str(k + 3*i), str(i+j), str((-1 if j % 2 else 1)*(i+j+1)))
              for j, k in enumerate(bases)]
        es = [(str(k + 3*i + 1), str(i+j), bytes([i,j]).hex())
              for j, k in enumerate(bases)]
        aus = [es[j] for j in range(3) if (j+i) % 2 == 0]
        dec('generated', f'generated-{i}', wire(value(ds, es, aus)))
    extend_cases(dec, wr)
    return rows


def extend_cases(dec, wr):
    unknown = bytearray.fromhex(EMPTY)
    unknown[8:12] = (0xfedcba98).to_bytes(4, 'little')
    dec('header', 'checked-unknown-branch', unknown, op='checked')
    high = bytearray.fromhex(EMPTY)
    high[12:16] = (500000000).to_bytes(4, 'little')
    dec('header', 'raw-high-expiry', high)
    edge = bytearray.fromhex(EMPTY)
    edge[12:16] = (499999999).to_bytes(4, 'little')
    dec('header', 'checked-expiry-edge', edge, op='checked')
    dec('header', 'truncated-branch', HEADER[:20])
    dec('header', 'truncated-expiry', HEADER[:28])
    for version in (5, 6):
        wrong = bytearray.fromhex(EMPTY)
        wrong[0:4] = (0x80000000 + version).to_bytes(4, 'little')
        dec('header', f'v{version}-word-v7-group', wrong)

    dec('maps', 'effect-auth-variant',
        unchecked(es=[('1', '1', '')], aus=[('1', '2', '')]))
    dec('maps', 'duplicate-variant-delta',
        unchecked(ds=[('1', '0', '1'), ('1', '1', '1')]))
    dec('maps', 'duplicate-variant-auth',
        unchecked(es=[('1', '0', '')], aus=[('1', '0', ''), ('1', '1', '')]))
    ordered_delta = [('255', '0', '1'), ('256', '1', '-1')]
    ordered_bundles = [('255', '0', ''), ('256', '1', '')]
    dec('maps', 'numeric-order-delta', wire(value(ds=ordered_delta)))
    dec('maps', 'numeric-order-auth', wire(value(es=ordered_bundles, aus=ordered_bundles)))

    dec('payload', 'equal-width-distinct',
        wire(value(es=[('1', '0', 'aabb'), ('2', '0', 'ccdd')])))
    dec('payload', 'known-empty-transparent', wire(value(es=[('0', '0', '')])))
    dec('payload', 'forbidden-effect-placement', wire(value(es=[('5', '0', 'abcd')])))
    # Shortening the payload consumes the original zero payload as the auth count;
    # the original auth count becomes a suffix, yielding a different valid prefix.
    altered = bytearray(wire(value(es=[('1', '0', '00')])))
    altered[20] = 0
    dec('payload', 'altered-length-valid', altered, op='prefix')
    first = wire(value(es=[('42', '7', EMPTY)]))
    second = wire(value(ds=[('3', '4', '-7')]))
    combined = first + second
    dec('framing', 'nested-first-prefix', combined, op='prefix')
    dec('framing', 'bounded-truncation', combined, limit=39)
    dec('framing', 'nested-first-exact', combined, limit=len(first))
    dec('framing', 'nested-second-exact', combined, start=len(first))

    cross = wire(value(ds=[('1', '0', '1')], es=[('2', '0', '')]))
    one = dict(BUDGET, entries='1')
    dec('budget', 'aggregate-maps', cross, budget=one)
    zero = dict(BUDGET, perMap='0', entries='0', payload='0', totalPayload='0')
    dec('budget', 'zero-budgets', EMPTY, budget=zero)
    largest = str((1 << 64) - 1)
    dec('budget', 'identifier-not-index', wire(value(es=[(largest, largest, '')])),
        budget=dict(zero, perMap='1', entries='1'))
    dec('budget', 'payload-before-canonical', unchecked(aus=[('1', '0', 'aa')]),
        budget=dict(BUDGET, totalPayload='0'))

    count_fields = {
        'count-32-huge': 'fe00000100', 'count-64-huge': 'ff0000000001000000',
        'count-32-short': 'fe0102', 'count-64-short': 'ff01020304',
    }
    for name, field in count_fields.items():
        dec('compact', name, HEADER + field)
    length_fields = {
        'length-32-huge': 'fe00000100', 'length-64-huge': 'ff0000000001000000',
        'length-32-short': 'fe0102', 'length-64-short': 'ff01020304',
    }
    for name, field in length_fields.items():
        dec('compact', name, HEADER + '00010100' + field)

    wr('write-signed-underflow', value(ds=[('1', '0', str(-(1 << 63) - 1))]))
    wr('write-signed-overflow', value(ds=[('1', '0', str(1 << 63))]))
    header = ['2147483655', '2273813280', str(1 << 32), '0']
    wr('write-header-overflow', value(header=header))
    wr('write-variant-overflow', value(es=[('1', str(1 << 64), '')]))
    wr('write-bad-order', value(es=[('2', '0', ''), ('1', '0', '')]))
    cap_value = value(es=[('9', '4', 'aabb')])
    exact = len(bytes.fromhex('aabb')) + len(wire(cap_value))
    wr('write-cap-exact', cap_value, leading='aabb', output=str(exact))
    wr('write-cap-one-under', cap_value, leading='aabb', output=str(exact - 1))


def validate_inventory(rows):
    if not rows: raise ValueError('zero executions')
    ids = [row['id'] for row in rows]
    if len(ids) != len(set(ids)): raise ValueError('duplicate case identity')
    actual = {(row['family'],row['id']) for row in rows}
    required = {(family, ident) for family, ids in REQUIRED.items() for ident in ids}
    if actual != required: raise ValueError(f'inventory mismatch: missing={sorted(required-actual)}, unexpected={sorted(actual-required)}')
    if ref.SOURCE != 'fe4349d6a619e05226c261a9b2517c86a5fe18bf' or ref.ZIP != '4d381fe5c007aa77771d289c2918c835ddf96bb07f5b3ecebfea21b8d1181cbf':
        raise ValueError('stale source pin')
    if POSITIVE & FAILURES.keys() or POSITIVE | FAILURES.keys() != set(ids):
        raise ValueError('incomplete or conflicting literal outcome inventory')
    frozen_requests = {row['id']: row['request'] for row in cases()}
    for row in rows:
        ident = row['id']
        if not ref.compare(row['request'], frozen_requests[ident]):
            raise ValueError('request identity mismatch: ' + ident)
        expected = ref.observe(row['request'])
        if expected['source'] != ref.SOURCE or expected['zip'] != ref.ZIP:
            raise ValueError('stale source observation')
        if ident in POSITIVE:
            if 'error' in expected:
                raise ValueError('expected positive: ' + ident)
        elif (expected.get('error'), expected.get('position')) != FAILURES[ident]:
            raise ValueError('literal failure mismatch: ' + ident)
    by_id = {row['id']: row for row in rows}
    literal_sparse = (HEADER + '0201020000000000000080fd000104ffffffffffffff7f'
                      + '02020901aafd00010402bbcc01fd00010401dd')
    if by_id['empty']['request']['bytes'] != EMPTY or by_id['sparse']['request']['bytes'] != literal_sparse:
        raise ValueError('literal wire witness mismatch')
    empty = ref.observe(by_id['empty']['request'])
    if (empty.get('stop'), empty.get('effectEnd'), empty.get('reconstructed'),
        [m['span'] for m in empty.get('maps', [])]) != ('19', '18', EMPTY, [['16','17'],['17','18'],['18','19']]):
        raise ValueError('literal empty framing mismatch')
    sparse = ref.observe(by_id['sparse']['request'])
    spans = [[r['span'] for r in m['records']] for m in sparse['maps']]
    fields = [[r['typeSpan'], r['variantSpan']] for m in sparse['maps'] for r in m['records']]
    if (sparse['stop'], sparse['effectEnd'], spans, fields) != (
        '58', '51', [[['17','27'],['27','39']], [['40','44'],['44','51']], [['52','58']]],
        [[['17','18'],['18','19']], [['27','30'],['30','31']], [['40','41'],['41','42']],
         [['44','47'],['47','48']], [['52','55'],['55','56']]]):
        raise ValueError('literal sparse layout mismatch')
    if sparse['value'] != value([('1','2','-9223372036854775808'),('256','4','9223372036854775807')],
                                [('2','9','aa'),('256','4','bbcc')], [('256','4','dd')]):
        raise ValueError('literal sparse values mismatch')
    if [m['records'][0]['payloadSpan'] for m in sparse['maps'][1:]] != [['43','44'], ['57','58']]:
        raise ValueError('literal payload mismatch')


def run_controls():
    rows = cases(); validate_inventory(rows)
    target = next(x for x in rows if x['id'] == 'sparse')
    expected = ref.observe(target['request'])
    assert 'value' in expected and len(expected['maps'][1]['records']) == 2
    poisons = {}
    for mode in ('copied','swapped','dropped'):
        bad = deepcopy(expected); records = bad['maps'][1]['records']
        if mode == 'copied': records[1] = deepcopy(records[0])
        elif mode == 'swapped': records.reverse()
        else: records.pop()
        poisons[mode] = not ref.compare(expected,bad)
    for mode, badrows in [('missing',rows[1:]),('duplicate',rows+[rows[0]]),('zero',[])]:
        try: validate_inventory(badrows)
        except ValueError: poisons[mode] = True
        else: poisons[mode] = False
    substituted = deepcopy(rows)
    sparse_row = next(row for row in substituted if row['id'] == 'sparse')
    opaque_row = next(row for row in substituted if row['id'] == 'opaque')
    sparse_row['request'] = deepcopy(opaque_row['request'])
    try:
        validate_inventory(substituted)
    except ValueError:
        poisons['substituted_request'] = True
    else:
        poisons['substituted_request'] = False
    stale = deepcopy(expected); stale['source'] = '0'*40
    poisons['stale'] = not ref.compare(expected,stale)
    original = ref.canonical
    try:
        ref.canonical = lambda value: True
        try: validate_inventory(rows)
        except ValueError: poisons['weakened_reference'] = True
        else: poisons['weakened_reference'] = False
    finally:
        ref.canonical = original
    original_pin = ref.SOURCE
    try:
        ref.SOURCE = '0' * 40
        try: validate_inventory(rows)
        except ValueError: poisons['stale_reference'] = True
        else: poisons['stale_reference'] = False
    finally:
        ref.SOURCE = original_pin
    if not all(poisons.values()): raise AssertionError(poisons)
    return poisons
