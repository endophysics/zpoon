"""The selected protocol roster, independent of the worker and its receipts."""

from dataclasses import dataclass

from . import reference as ref

FIXED_CALLS = {
    'value': (b'z.cash:Orchard-cv', b'v'),
    'randomness': (b'z.cash:Orchard-cv', b'r'),
    'spend-auth': (b'z.cash:Orchard', b'G'),
    'nullifier': (b'z.cash:Orchard', b'K'),
    'note-r': (b'z.cash:Orchard-NoteCommit-r', b''),
    'ivk-r': (b'z.cash:Orchard-CommitIvk-r', b''),
    'merkle-q': (b'z.cash:SinsemillaQ', b'z.cash:Orchard-MerkleCRH'),
    'note-q': (b'z.cash:SinsemillaQ', b'z.cash:Orchard-NoteCommit-M'),
    'ivk-q': (b'z.cash:SinsemillaQ', b'z.cash:Orchard-CommitIvk-M'),
}


@dataclass(frozen=True)
class Case:
    name: str
    family: str
    request: dict
    independent: dict | None = None

    def roster(self):
        return {'name': self.name, 'family': self.family, 'request': self.request}


def hash_request(domain, message):
    return {'op': 'hash', 'domain': domain.hex(), 'message': message.hex()}


def build(vectors, ledger):
    def h(name, domain, message):
        return Case(name, 'hash-boundary', hash_request(domain, message))

    frozen = vectors['hash']
    published = ref.encoding(ref.jacobian_to_affine(frozen['jacobian']))
    cases = [
        h('hash-domain-228', b'x' * 228, b'after this, run unchanged published test'),
        Case('hash-published', 'published-hash',
             {'op': 'hash', 'domain': frozen['domain'], 'message': frozen['message']}, {'encoding': published}),
        h('hash-empty', b'', b''),
        h('hash-binary-message', b'z.cash:test', b'\x00\xff\x80\x00a\xc0\xfe\x00'),
        h('hash-binary-domain', b'\xc0\x80\x00\xffd', b'\x00\xff'),
        h('hash-embedded-null-domain', b'test\x00tail', b'm\x00'),
        h('hash-no-null-domain', b'testtail', b'm\x00'),
        h('hash-nfc-domain', 'é'.encode(), b'm'),
        h('hash-nfd-domain', 'e\u0301'.encode(), b'm'),
        h('hash-domain-227', b'x' * 227, b''),
        h('hash-domain-227-binary', bytes(range(227)), b'\xff'),
        h('hash-domain-228-utf8', ('é' * 114).encode(), b''),
        h('hash-domain-227-utf8', ('é' * 113 + 'a').encode(), b''),
    ]
    # XMD b0 span at empty-domain padding boundaries; separately cover raw message sizes.
    for n in (95, 96, 97, 127, 128, 129, 223, 224, 225, 255, 256, 257):
        cases.append(h(f'hash-message-{n}', b'', bytes(j % 256 for j in range(n))))
    # b1/b2 total input length is 94 + domain length.
    for n in (33, 34, 35):
        cases.append(h(f'hash-xmd-domain-{n}', b'q' * n, b''))

    a, b = (ref.jacobian_to_affine(vectors['map'][str(u)]) for u in (0, 1))
    cases.extend([
        Case('map-zero', 'published-map', {'op': 'map', 'u': '0'}, {'q': ref.coords(a)}),
        Case('map-one', 'published-map', {'op': 'map', 'u': '1'}, {'q': ref.coords(b)}),
        Case('map-opposite-sign', 'map-sign', {'op': 'map', 'u': str(ref.Q - 1)},
             {'q': ref.coords((b[0], -b[1] % ref.Q))}),
        Case('map-two', 'map-square', {'op': 'map', 'u': '2'}),
    ])

    iso = vectors['isogeny']
    iso_input = ref.jacobian_to_affine(iso['inputJacobian'])
    iso_output = ref.encoding(ref.jacobian_to_affine(iso['jacobian']))
    neg_b = b[0], -b[1] % ref.Q
    for name, left, right, known in (
        ('published-isogeny', iso_input, None, iso_output),
        ('identity-both', None, None, ref.IDENTITY),
        ('identity-left', None, iso_input, iso_output),
        ('cancel', b, neg_b, ref.IDENTITY),
        ('double', b, b, None),
        ('distinct', a, b, None),
    ):
        cases.append(Case('combine-' + name, 'combine-component',
                          {'op': 'combine', 'q0': ref.coords(left), 'q1': ref.coords(right)},
                          {'encoding': known} if known is not None else None))

    table_calls = {f's-{j:04d}': (b'z.cash:SinsemillaS', j.to_bytes(4, 'little')) for j in range(1024)}
    calls = FIXED_CALLS | table_calls
    ref.require(ledger.keys() == calls.keys(), 'independent fixed-base ledger differs from required inventory')
    for name, (domain, message) in calls.items():
        family = 'sinsemilla-s' if name in table_calls else 'orchard-fixed'
        pin = {'encoding': ref.encoding(ledger[name])}
        cases.extend([Case(f'hash-{name}', family, hash_request(domain, message), pin),
                      Case(f'fixed-{name}', family, {'op': 'fixed', 'name': name}, pin)])
    return tuple(cases)


def mathematical_cases(vectors):
    """Record component-only exceptions, without inventing hash preimages."""
    _, _, zero_ta, zero_square = ref.map_components(0)
    _, _, one_ta, one_square = ref.map_components(1)
    ref.require(zero_ta == 0 and zero_square and one_ta != 0 and not one_square, 'SWU branches not covered')
    minus_inverse_z = -pow(ref.Z, -1, ref.Q) % ref.Q
    ref.require(ref.sqrt(minus_inverse_z) is None, 'a second ta=0 input would be reachable')
    # In the ground field the only potential denominator root of both fractions
    # is the same x. The two denominators factor as (X-pole)^2 and (X-pole)^3.
    pole = -ref.ISO[4] * pow(2, -1, ref.Q) % ref.Q
    ref.require((pole**2 % ref.Q, -3*pole % ref.Q, 3*pole**2 % ref.Q, -pole**3 % ref.Q) ==
                (ref.ISO[5], *ref.ISO[10:]), 'isogeny pole factorization')
    pole_rhs = ref.cubic(pole)
    ref.require(ref.sqrt(pole_rhs) is None, 'an affine isogeny pole would be reachable')
    h = vectors['hash']
    stage = ref.evaluate({'op': 'hash', 'domain': h['domain'], 'message': h['message']}, {})
    branches = [ref.map_components(int(stage[key]))[-1] for key in ('u0', 'u1')]
    ref.require(branches == [True, False], 'published input does not cover both ordered SWU branches')
    return {'map0Ta': str(zero_ta), 'map0Square': zero_square, 'map1Ta': str(one_ta), 'map1Square': one_square,
            'publishedSquareBranches': branches, 'noSecondTaZero': str(minus_inverse_z),
            'affinePoleX': str(pole), 'affinePoleNonsquare': str(pole_rhs),
            'identityInputs': 'direct IsoPallas components, not hash preimages'}


def expected(cases, ledger):
    rows = {}
    for case in cases:
        response = ref.evaluate(case.request, ledger)
        if case.independent is not None:
            ref.require(all(response.get(key) == value for key, value in case.independent.items()),
                        f'{case.name}: reference disagrees with frozen SDK source')
        rows[case.name] = response
    return rows


def public_cases(cases):
    """The unmodified Pasta hasher accepts only &str domains, not byte domains."""
    for case in cases:
        op = case.request['op']
        if op == 'fixed':
            yield case
        elif op == 'hash':
            raw = bytes.fromhex(case.request['domain'])
            if len(raw) > ref.MAX_DOMAIN:
                continue  # Explicit domain rejection is at our observer boundary, not the SDK API.
            try:
                raw.decode('utf-8')
            except UnicodeDecodeError:
                continue
            yield case