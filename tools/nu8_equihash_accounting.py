"""Price reached NU8 header operations separately from native transport."""

HEADER_FLAGS = {'native': (), 'local': ('--local-equihash',), 'comparison': ('--compare-equihash',)}

AXES = ('decodedIndices', 'decodedBits', 'leafHashes', 'compressions', 'xorBits',
        'duplicateComparisons', 'orderComparisons')


def require(ok, label):
    if not ok:
        raise ValueError(label)


def equal(actual, expected, label):
    # Python otherwise treats JSON booleans as integer coordinates.
    if type(actual) is type(expected):
        if isinstance(expected, dict) and actual.keys() == expected.keys():
            for k, v in expected.items():
                equal(actual[k], v, f'{label}.{k}')
            return
        if isinstance(expected, list) and len(actual) == len(expected):
            for i, (a, v) in enumerate(zip(actual, expected)):
                equal(a, v, f'{label}[{i}]')
            return
        if not isinstance(expected, (dict, list)) and actual == expected:
            return
    raise ValueError(label)


def request(raw, generation, n, k):
    profile = {(48, 5): (36, b'\x24'), (200, 9): (1344, b'\xfd\x40\x05')}
    require((n,k) in profile and type(n) is type(k) is type(generation) is int and generation >= 0,
            'invalid profile or header job')
    length, compact = profile[n,k]
    end = 140 + len(compact) + length
    require(len(raw) >= end and raw[140:140+len(compact)] == compact, 'candidate header framing')
    return dict(job=generation,n=n,k=k,raw=raw[:end].hex())


def costs(work, n, k, valid):
    count = 1 << k
    bounds = (count, count * (n // (k + 1) + 1), count, 2 * count,
              (count - 1) * n, count * (count - 1) // 2, count - 1)
    require(type(work) is dict and work.keys() == set(AXES), 'Equihash work axes')
    for key, bound in zip(AXES, bounds):
        require(type(work[key]) is int and 0 <= work[key] <= bound, 'Equihash work: ' + key)
    if valid:
        equal(work, dict(zip(AXES,bounds)), 'completed Equihash work')
    else:
        equal(work['compressions'], 2 * work['leafHashes'], 'reached Equihash compressions')
        equal([work['decodedIndices'], work['decodedBits']], list(bounds[:2]), 'reached Equihash decoding')


def local(attempt, expected, valid, session):
    row = attempt['localEquihash']
    require(type(row) is dict and row.keys() == {'implementation','session','request','profile','result','work'},
            'local Equihash observation shape')
    n, k = expected['n'], expected['k']
    equal(row['implementation'],'lean-equihash-counted','local Equihash implementation')
    equal(row['session'],session,'local Equihash session')
    equal(row['request'],expected,'local Equihash request')
    equal(row['profile'],[n,k],'local Equihash profile')
    equal(row['result'],dict(request=expected,valid=valid),'local Equihash result')
    costs(row['work'],n,k,valid)
    return row
