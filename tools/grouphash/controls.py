"""Deterministic fault injections at the observed interfaces, not Lean source mutants."""

from . import cases as plan, compare as check, reference as ref


def changed_extraction(row, byteorder, modulus):
    u0, u1 = (int.from_bytes(bytes.fromhex(row[k]), byteorder) % modulus for k in ('b1', 'b2'))
    q0, q1 = ref.map_point(u0), ref.map_point(u1)
    return dict(row, u0=str(u0), u1=str(u1), q0=ref.coords(q0), q1=ref.coords(q1),
                encoding=ref.encoding(ref.isogeny(ref.add(q0, q1))))


def changed_xmd(which, request):
    domain = bytes.fromhex(request['domain'])
    message = bytes.fromhex(request['message'])
    dst = (b'' if which == 'omit-domain' else domain) + ref.SUFFIX
    if which == 'wrong-curve':
        dst = dst.replace(b'-pallas_', b'-vesta_')
    if which == 'omit-separator':
        dst = domain + ref.SUFFIX[1:]
    tag = dst if which == 'omit-dst-length' else dst + bytes([len(dst)])
    padding = b'' if which == 'omit-zero-block' else bytes(128)
    output = b'\x80\x00' if which == 'little-endian-output-length' else b'\x00\x80'
    delim = b'' if which == 'omit-zero-counter' else b'\x00'
    b0 = ref.digest(padding + message + output + delim + tag)
    b1 = ref.digest(b0 + (b'\x02' if which == 'wrong-b1-counter' else b'\x01') + tag)
    mixed = b1 if which == 'omit-xor' else ref.xor(b0, b1)
    b2 = ref.digest(mixed + (b'\x01' if which == 'wrong-b2-counter' else b'\x02') + tag)
    return ref.from_expansion(dst, b0, b1, b2)


def run(cases, observed, expected, ledger):
    """Use actual unchanged observations around isolated faults, then challenge inventory."""
    found = {c.name: (c, row) for c, row in zip(cases, observed, strict=True)}
    report = []

    def reject(name, lane, case, stage, attempt, positive=None):
        try:
            attempt()
        except check.Mismatch as error:
            ref.require((error.lane, error.case, error.stage) == (lane, case, stage),
                        f'{name}: reached the wrong failure: {error}')
        else:
            raise ValueError(f'{name}: fault not separated')
        report.append({'control': name, 'classification': 'semantic-mismatch' if lane == 'lean' and
                       stage != 'inventory' else 'inventory-mismatch', 'case': case, 'stage': stage,
                       'unchangedPositive': positive})

    def variant(name, case, stage, mutated, positive):
        before, good = found[case], found[positive]
        pair = (before[0], good[0])
        check.compare_stream(pair, check.jsonl((before[1], good[1])), expected, ledger, 'lean')
        # Also compare the independent positive, since a first mismatch stops a reader.
        check.compare_stream((good[0],), check.jsonl((good[1],)), expected, ledger, 'lean')
        reject(name, 'lean', case, stage,
               lambda: check.compare_stream(pair, check.jsonl((mutated, good[1])), expected, ledger, 'lean'), positive)

    probe = 'hash-binary-message'
    request, positive = found[probe][0].request, 'hash-published'
    for name, stage in (
        ('omit-domain', 'dst'), ('omit-separator', 'dst'), ('wrong-curve', 'dst'),
        ('omit-dst-length', 'b0'), ('omit-zero-block', 'b0'), ('little-endian-output-length', 'b0'),
        ('omit-zero-counter', 'b0'), ('wrong-b1-counter', 'b1'), ('wrong-b2-counter', 'b2'),
        ('omit-xor', 'b2'),
    ):
        variant(name, probe, stage, changed_xmd(name, request), positive)
    variant('little-endian-field', probe, 'u0', changed_extraction(found[probe][1], 'little', ref.Q), positive)
    variant('scalar-for-base-modulus', probe, 'u0', changed_extraction(found[probe][1], 'big', ref.R), positive)
    variant('oversize-fallback', 'hash-domain-228', 'error', found['hash-domain-227'][1], positive)

    x, y, _, _ = ref.map_components(ref.Q - 1)
    variant('omit-sign-normalization', 'map-opposite-sign', 'q', {'q': ref.coords((x, y))}, 'map-one')
    # Model inv0 on the denominator that should have used the ta=0 exception.
    variant('zero-denominator-to-inv0', 'map-zero', 'q', {'q': ['0', '0']}, 'map-one')
    retry = ref.evaluate(plan.hash_request(b'z.cash:GroupHash-control', b'component retry'), ledger)['encoding']
    variant('retry-after-component-cancellation', 'combine-cancel', 'encoding',
            {'encoding': retry}, 'combine-distinct')
    variant('identity-to-affine-output', 'combine-identity-both', 'encoding',
            found['combine-published-isogeny'][1], 'combine-identity-left')
    variant('wrong-fixed-role', 'fixed-value', 'encoding', found['fixed-randomness'][1], 'fixed-spend-auth')
    variant('wrong-fixed-role-hash', 'hash-value', 'b0', found['hash-randomness'][1], 'hash-spend-auth')
    variant('utf8-numeral-index', 'hash-s-1023', 'b0',
            ref.evaluate(plan.hash_request(b'z.cash:SinsemillaS', b'1023'), ledger), 'hash-s-1022')

    roster = [c.roster() for c in cases]
    check.require_roster(cases, check.jsonl(roster))
    non_table = [row for row in roster if row['family'] != 'sinsemilla-s']
    reject('omit-generator-family', 'roster', 'stream', 'inventory',
           lambda: check.require_roster(cases, check.jsonl(non_table)), positive='all-original-occurrences')
    # Replace one required family with equal-count valid rows from another case:
    # counts (including per-family) and JSON shape alone must not pass.
    sample = {row['request']['op']: row for row in roster if row['name'] in ('hash-s-0000', 'fixed-s-0000')}
    repeated = [sample[row['request']['op']] if row['family'] == 'sinsemilla-s' else row for row in roster]
    reject('equal-count-family-duplicates', 'roster', 'hash-s-0001', 'inventory',
           lambda: check.require_roster(cases, check.jsonl(repeated)), positive='all-original-occurrences')
    prefix = [c for c in cases if c.family != 'sinsemilla-s' or c.name.endswith('s-0000')]
    reject('sample-only-native-style-coverage', 'lean', 'stream', 'inventory',
           lambda: check.compare_stream(cases, check.jsonl(found[c.name][1] for c in prefix),
                                        expected, ledger, 'lean'), positive='all-original-occurrences')
    substituted = [found['fixed-s-0000'][1] if c.name == 'fixed-s-1023' else row
                   for c, row in zip(cases, observed, strict=True)]
    reject('same-count-last-generator-copy', 'lean', 'fixed-s-1023', 'encoding',
           lambda: check.compare_stream(cases, check.jsonl(substituted), expected, ledger, 'lean'),
           positive='all-original-occurrences')
    report.append({'control': 'unproved-isogeny-reordering', 'classification': 'proof-obligation-only',
                   'unchangedPositive': 'combine-distinct', 'reason':
                       'Both orderings are extensionally equal; SDK outputs check agreement, not the proof dependency.'})
    return report