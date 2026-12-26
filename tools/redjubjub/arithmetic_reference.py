"""Independent public-data RedJubjub qualification; no Lean or SDK answers as inputs.

Reuse the affine Python/Tonelli-Shanks reference and ZIP-244/229 message readers.
The fixture equations below use public small multiples, not a signing interface.
Only the four pinned source rows describe transactions. Other cases are component
observations, including intentionally small-order keys and commitments.
"""

from dataclasses import dataclass
from functools import lru_cache
from hashlib import blake2b, sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import sapling_reference as ref
from sapling_reference import Q, R, IDENTITY, VALUE_BASE, ReferenceError, add, encode, point, le32

# reddsa 0.6.1 constants.rs (the typed bases) and sapling-crypto 0.9.0
# constants.rs (proof-generation key generator). The latter's u is odd.
BASE = {
    'spend': point(bytes.fromhex('30b5f2aaad325630bcdddbce4d67656d05fd1cc2d037bb5375b6e96d9e01a1d7')),
    'binding': point(bytes.fromhex('8b6a0b38b9faae3c3b803b47b0f146ad50ab221e6e2afbe6dbde45cba9d381ed')),
    'value': VALUE_BASE,
    'proving': point(bytes.fromhex(le32(0xd4b6d10718df2a7adec901840f4948cc50df51eaf5a149d2467af9f7e05de8e7))),
}
PERSON = b'Zcash_RedJubjubH'
SDK_ROLE = {'spend': 'redjubjub::SpendAuth', 'binding': 'redjubjub::Binding'}
PROFILE = 'f6fa02bef8e0f9764d0ca1bc6aacca4fc0a8062cf509d1a8b8768834b25ff30e'
# Inputs are slices, never claimed to be the retained complete executions.
ISSUED = 'ecdd6ff1bad82f8d507f03bcbffe91a50a95690060dc5fa57c6885a4498c2ce4'
SOURCE_PINS = {
    'profile.json': PROFILE,
    'issued-412-425-429.jsonl': '865c113602e84116c1ecec3e5a33f4921a61006fa670186b9e1c683d0d94c87c',
    'v5-native.stdin.raw': '86938f4cf73da1c554c0b8a04b1e213ea58c5fa33a06f2a8a5ebc683527bd6fd',
    'v5-native.stdout.raw': '34cf3974b575675788176eb44337cb59e55101555ffa04a585edf5ac29f28c38',
}
SHAPES = {'coinbase': (412, 0, 5, 0, 1), 'output-only': (425, 1, 6, 0, 2),
          'v6': (429, 1, 6, 1, 2), 'v5': (429, 2, 5, 1, 2)}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def stage(directory, observed, fork):
    directory.mkdir()
    issued = (observed / 'issued-originals.jsonl').read_bytes()
    require(sha256(issued).hexdigest() == ISSUED, 'wrong issued history')
    lines = issued.splitlines(keepends=True)
    (directory / 'issued-412-425-429.jsonl').write_bytes(b''.join(lines[h-1] for h in (412, 425, 429)))
    (directory / 'profile.json').write_bytes((observed / 'profile.json').read_bytes())
    # The V5 comparison uses just hello/project/execute. A later unsupported
    # shutdown frame is outside this slice, not a successful execution claim.
    for name in ('v5-native.stdin.raw', 'v5-native.stdout.raw'):
        (directory / name).write_bytes(b''.join((fork / name).read_bytes().splitlines(keepends=True)[:3]))


def sources(directory):
    for name, pin in SOURCE_PINS.items():
        require(sha256((directory / name).read_bytes()).hexdigest() == pin, 'source pin: ' + name)
    profile = (directory / 'profile.json').read_bytes()
    issued = [json.loads(line) for line in (directory / 'issued-412-425-429.jsonl').read_bytes().splitlines()]
    hello, project, execute = map(json.loads, (directory / 'v5-native.stdin.raw').read_bytes().splitlines())
    ready, projection, reply = map(json.loads, (directory / 'v5-native.stdout.raw').read_bytes().splitlines())
    require([x['command'] for x in (hello, project, execute)] == ['hello', 'project', 'execute'] and
            ready['profileSha256'] == PROFILE and all(x['outcome'] == 'ok' for x in (ready, projection, reply)) and
            [r['job'] for r in reply['receipts']] == execute['jobs'], 'wrong V5 project/execute association')
    bundles = {}
    for label, (height, tx_index, version, ns, no) in SHAPES.items():
        if label == 'v5':
            raw, receipts = bytes.fromhex(project['rawBlock']), reply['receipts']
        else:
            row, = [r for r in issued if r['request']['id'] == f'original-{height}']
            raw, receipts = bytes.fromhex(row['request']['sourceHex']), row['finalize']['receipts']
        receipt, = [r for r in receipts if r['job']['kind'] == 6]
        job = receipt['job']
        bundle, = ref.read_block(raw, profile_bytes=profile, height=height,
                                 previous_outputs={tx_index: job['previousOutputs']})
        obs = bundle.observation
        require(all(job[k] == v for k, v in bundle.job.items()) and bundle.job['txIndex'] == tx_index and
                (obs['format'], len(obs['spends']), len(obs['outputs'])) == (version, ns, no) and
                receipt['ok'] is True and receipt['proofs'] == ns + no and receipt['spendSignatures'] == ns and
                receipt['bindingSignatures'] == 1 and obs == receipt['saplingAuthorization'], label + ': source or receipt')
        parser = ref.zip244_reference if version == 5 else ref.zip229_reference
        tx = parser.parse(raw, *bundle.source_spans['transaction'])
        is_coinbase = len(tx.inputs) == 1 and tx.inputs[0].outpoint == bytes(32) + b'\xff' * 4
        require(is_coinbase == (label == 'coinbase'), label + ': wrong coinbase classification')
        if label == 'v5':
            require(projection['block']['rawSha256'] == bundle.job['rawSha256'], 'V5 project source')
        bundles[label] = bundle
    require(bundles['v5'].job['parentHash'] == bundles['v6'].job['parentHash'], 'wrong sibling sources')
    return bundles


scale = lru_cache(maxsize=256)(ref.scale)


def unhex(s):
    return bytes.fromhex(s)


def decode(s):
    return point(unhex(s))


def witness(p):
    return f'{encode(p)}:{p[0]}:{p[1]}'


def boolean(b):
    return 'true' if b else 'false'


def digest(r, k, m, fault=''):
    data = unhex(k + r + m if fault == 'reordered-hash' else r + k + m)
    if fault == 'prefixed-person':
        return blake2b(PERSON + data).digest()
    return blake2b(data, person=PERSON).digest()


def challenge(r, k, m, fault=''):
    return int.from_bytes(digest(r, k, m, fault), 'little') % R


def verify(role, k, m, sig, fault=''):
    if len(k) != 64 or len(sig) != 128:
        return 'width'
    try:
        vk = decode(k)
    except ReferenceError:
        return 'key'
    try:
        nonce = decode(sig[:64])
    except ReferenceError:
        return 'R'
    s = int.from_bytes(unhex(sig[64:]), 'little')
    if fault == 'reduce-s':
        s %= R
    if s >= R:
        return 'scalar'
    if fault == 'swap-role':
        role = 'spend' if role == 'binding' else 'binding'
    base = BASE['value' if fault == 'value-base' else role]
    c = challenge(sig[:64], encode(vk), m, fault)
    # Independent equation, clearing each side after adding the right terms.
    lhs, rhs = scale(base, s), add(nonce, scale(vk, c))
    if fault != 'uncofactored':
        lhs, rhs = scale(lhs, 8), scale(rhs, 8)
    return 'ok' if lhs == rhs else 'equation'


@dataclass(frozen=True)
class Row:
    name: str
    fields: tuple
    lean: str | None
    sdk: str | None = None
    stage: str | None = None

    def request(self):
        return '\t'.join((self.name, *self.fields)) + '\n'


def signature(name, role, k, m, sig, stage='ok', faults=()):
    args = (role, k, m, sig)
    actual = verify(*args)
    require(actual == stage, f'{name}: independent stage {actual}, expected {stage}')
    sdk_role = SDK_ROLE[role]
    if actual == 'width':
        sdk = f'width\t{sdk_role}\t{len(k)//2}\t{len(sig)//2}'
    elif actual == 'key':
        sdk = f'try_from\t{sdk_role}\t{k}\tinvalid'
    else:
        sdk = f'verify\t{sdk_role}\t{k}\t{m}\t{sig}\t' + ('ok' if actual == 'ok' else 'invalid')
    plain = boolean(actual == 'ok')
    yield Row(name, args, plain, sdk, actual)
    if len(k) == 64 and len(sig) == 128:
        r = sig[:64]
        h = digest(r, k, m)
        yield Row(name + '/hstar', ('hstar', r, k, m), str(int.from_bytes(h, 'little') % R),
                  f'blake2b_simd\t{PERSON.decode()}\t{r+k+m}\t{h.hex()}')
    for fault in faults:
        altered = verify(*args, fault)
        require({actual, altered} == {'ok', 'equation'} or (actual, altered) == ('scalar', 'ok'),
                f'{name}: nonseparating mutation {fault}')
        yield mutation(name, args, plain, fault, boolean(altered == 'ok'))


def mutation(name, args, pristine, fault, changed):
    require(changed != pristine, f'{name}: no-op mutation {fault}')
    return Row(f'mutant/{fault}/{name}', ('mutate', fault, *args), pristine + '\t' + changed)


def fold(name, spends, outputs, balance, faults=()):
    args = ('fold', ','.join(map(encode, spends)), ','.join(map(encode, outputs)), str(balance))
    pristine = witness(decode(ref.binding_key(spends, outputs, balance)))
    yield Row(name, args, pristine)
    for fault in faults:
        if fault == 'positive-outputs':
            altered = ref.binding_key(spends + outputs, [], balance)
        elif fault == 'reversed-balance':
            altered = ref.binding_key(spends, outputs, -balance)
        elif fault == 'source-independent':
            altered = encode(IDENTITY)
        else:
            raise ValueError(fault)
        yield mutation(name, args, pristine, fault, witness(decode(altered)))


def original_rows(bundles):
    for label, bundle in bundles.items():
        obs = bundle.observation
        tag = 'original/' + label
        msg = obs['sighash']
        for i, spend in enumerate(obs['spends']):
            yield from signature(f'{tag}/spend-{i}', 'spend', spend['rk'], msg, spend['signature'])
        key, sig = obs['bindingKey'], obs['bindingSignature']
        yield from signature(tag + '/binding', 'binding', key, msg, sig)
        yield from fold(tag + '/fold', [decode(s['cv']) for s in obs['spends']],
                        [decode(o['cv']) for o in obs['outputs']], obs['balance'],
                        ('positive-outputs', 'reversed-balance', 'source-independent'))
        if label in ('v5', 'v6'):
            foreign = bundles['output-only'].observation['bindingKey']
            yield from signature(tag + '/copied-binding-key', 'binding', foreign, msg, sig, 'equation')


def multiple_rows(directory, bundles):
    """Two wire orders with equal zero-balance folds but different signing trees.

    Three distinct rk/nullifier/signature sites; A, B and repeated commitments
    cancel on opposite sides. Proofs/ciphertexts remain opaque source material:
    this synthetic component is NOT a valid transaction or native proof receipt.
    """
    from v5_cases import _v5_bytes
    raw = unhex(json.loads((directory / 'v5-native.stdin.raw').read_bytes().splitlines()[1])['rawBlock'])
    seed = ref.parse_v5(raw, *bundles['v5'].source_spans['transaction'])
    s = seed['sapling']
    a, b = [bundles[name].observation['spends'][0]['cv'] for name in ('v5', 'v6')]
    require(a != b, 'indistinguishable commitments')
    spends = [{**s['spends'][0], 'wireHex': cv + le32(i) + encode(scale(BASE['spend'], i))}
              for i, cv in enumerate((a, b, a), 1)]
    outputs = [{**o, 'wireHex': cv + le32(i) + encode(scale(BASE['binding'], i)) + o['wireHex'][192:]}
               for i, (cv, o) in enumerate(zip((b, a, a), [*s['outputs'], s['outputs'][0]], strict=True), 1)]
    binding = encode(BASE['binding']) + le32(1)

    def assemble(ss, os):
        tx = _v5_bytes(branch_id=seed['branchId']['value'], lock_time=0, expiry_height=0, inputs=[], outputs=[],
                       spends=ss, sapling_outputs=os, sapling_balance=0, sapling_anchor=s['sharedAnchor'],
                       sapling_binding={'wireHex': binding})
        view = ref.zip244_reference.parse(tx, 0, len(tx))
        msg = ref.zip244_reference.signature_tree(view, {'target': 'shielded', 'inputIndex': None, 'hashType': None,
                                                         'previousOutputs': []})['digest']
        return tx, view, msg

    messages = set()
    for name, order in [('ordered', (0, 1, 2)), ('swapped', (1, 0, 2))]:
        tag = 'component/v5/' + name
        ss, os = [spends[i] for i in order], [outputs[i] for i in order]
        _, initial, msg = assemble(ss, os)
        for i, entry in enumerate(initial.sapling_spends):
            # Public test coefficients 1,2,3 are stored in the synthetic nullifiers.
            coefficient = int.from_bytes(entry.nullifier, 'little')
            nonce = encode(scale(BASE['spend'], i + 4))
            scalar = (i + 4 + coefficient * challenge(nonce, entry.rk.hex(), msg)) % R
            ss[i] = {**ss[i], 'spendAuthSig': {'wireHex': nonce + le32(scalar)}}
        tx, view, digest_after = assemble(ss, os)
        require(msg == digest_after and msg not in messages, 'source order or authorizing-data digest')
        messages.add(msg)
        ordered_spends, ordered_outputs = [], []
        for i, item in enumerate(view.sapling_spends):
            rk, sig = item.rk.hex(), item.spend_auth_sig.hex()
            yield from signature(f'{tag}/spend-{i}', 'spend', rk, msg, sig)
            ordered_spends.append('/'.join((item.cv.hex(), rk, item.nullifier.hex(), sig)))
        for item in view.sapling_outputs:
            ordered_outputs.append('/'.join((item.cv.hex(), item.ephemeral_key.hex(), item.cmu.hex())))
        key = ref.binding_key([point(x.cv) for x in view.sapling_spends], [point(x.cv) for x in view.sapling_outputs], 0)
        require(key == encode(IDENTITY) and len(set(ordered_spends)) == len(set(ordered_outputs)) == 3,
                'standalone binding cancellation/multiplicity')
        yield from signature(tag + '/binding', 'binding', key, msg, view.sapling_binding_sig.hex())
        yield from signature(tag + '/wrong-index', 'spend', view.sapling_spends[0].rk.hex(), msg,
                             view.sapling_spends[1].spend_auth_sig.hex(), 'equation')
        # Successful full check, swapped signatures, missing last span, binding;
        # unchanged comparison, then spend/output order, coordinate, omissions,
        # missing binding signature and foreign binding key, respectively.
        controls = ['verified', 'invalid-0', 'arity', 'true', 'match', *(['discrepancy'] * 7)]
        result = '\t'.join([witness(decode(key)), msg, ','.join(ordered_spends), ','.join(ordered_outputs),
                            ','.join(controls)])
        yield Row(tag + '/source', ('multiple', tx.hex()), result)


def point_rows(torsion, mixed):
    sign = 1 << 255
    samples = {'identity': le32(1), 'order-two': le32(Q - 1), 'order-four': le32(0),
               'opposite-order-four': le32(sign), 'order-eight': encode(torsion), 'mixed': encode(mixed),
               'opposite-mixed': encode(scale(mixed, -1)), 'mixed-v11': le32(11), 'nonsquare': le32(2),
               'negative-zero-identity': le32(sign + 1), 'negative-zero-order-two': le32(sign + Q - 1),
               'q': le32(Q), 'q-plus-one': le32(Q + 1), 'max-v': le32(sign - 1), 'max-word': 'ff' * 32,
               'short': '00' * 31, 'long': '00' * 33, 'empty': ''}
    for name, p in BASE.items():
        require(p != IDENTITY and scale(p, R) == IDENTITY, name + ': subgroup')
        yield Row('base/' + name, ('base', name), witness(p))
        samples[name] = encode(p)
    for name, raw in samples.items():
        try:
            p = decode(raw)
        except ReferenceError:
            p = None
        if p is None:
            plain, sdk = 'invalid', 'invalid'
        else:
            small, subgroup = boolean(scale(p, 8) == IDENTITY), boolean(scale(p, R) == IDENTITY)
            plain, sdk = f'{witness(p)}:{small}:{subgroup}', f'{encode(p)}:{small}:{subgroup}'
        observed = f'decode\t{raw}\t{sdk}' if len(raw) == 64 else f'width\tpoint\t{len(raw)//2}'
        yield Row('point/' + name, ('decode', raw), plain, observed)
        if name == 'mixed':
            require(small == 'false' and subgroup == 'false', 'mixed component')
            yield mutation(name, ('decode', raw), plain, 'subgroup-only', 'invalid')
        if name.startswith('negative-zero'):
            normalized = le32(int.from_bytes(unhex(raw), 'little') - sign)
            target = f'{normalized}:true:{boolean(normalized == le32(1))}'
            yield Row('legacy/' + name, ('pre-zip216', raw), None, f'pre-zip216\t{raw}\t{target}')
        if len(raw) == 64:
            expected = 'point' if p is None else 'smallOrder' if scale(p, 8) == IDENTITY else 'ok'
            for site in ('rk', 'spend-cv', 'output-cv', 'epk'):
                yield Row(f'admission/{site}/{name}', ('context', site, raw), expected)
    for site in ('anchor', 'cmu'):
        for v in (0, Q - 1, Q, Q + 1):
            yield Row(f'admission/{site}/{v}', ('context', site, le32(v)), 'ok' if v < Q else 'field')


def arithmetic_rows(torsion, mixed):
    for name, p in [('mixed', mixed), ('subgroup', BASE['spend']), ('torsion', torsion)]:
        for n in (0, 1, -1, 17, -17, R, R+3, -R-3, 8*R):
            args = ('scale', encode(p), str(n))
            pristine = witness(scale(p, n))
            label = f'scale/{name}/{n}'
            yield Row(label, args, pristine)
            if name == 'mixed' and n in (R, -R-3):
                yield mutation(label, args, pristine, 'universal-reduction', witness(scale(p, n % R)))
    for name, q in [('cancel', scale(mixed, -1)), ('identity', IDENTITY), ('double', mixed), ('torsion', torsion)]:
        yield Row('add/' + name, ('add', encode(mixed), encode(q)), witness(add(mixed, q)))
    a, b = BASE['value'], BASE['binding']
    yield from fold('fold/cancellation', [mixed], [mixed], 0)
    yield from fold('fold/nonempty-zero', [a, b], [mixed, a], 0)
    yield from fold('fold/repeated-and-distinct', [a, b, a], [mixed, b, mixed], -17,
                    ('positive-outputs', 'reversed-balance'))
    yield from fold('fold/with-torsion', [mixed], [BASE['spend']], 0)
    yield from fold('fold/output-only', [], [a, a, b], -2)


def signature_rows(torsion):
    identity = encode(IDENTITY)
    for role in SDK_ROLE:
        base = BASE[role]
        one, two = encode(base), encode(scale(base, 2))
        # Public component equation: vk = B, R = [2]B, s = 2 + c.
        for size in (0, 31, 32, 63, 64, 65, 193):
            msg = bytes(range(size)).hex()
            sig = two + le32((2 + challenge(two, one, msg)) % R)
            yield from signature(f'{role}/message-{size}', role, one, msg, sig)
        tag = role + '/'
        m = b'\0raw message\xff'.hex()
        sig = two + le32((2 + challenge(two, one, m)) % R)
        yield from signature(tag + 'positive', role, one, m, sig,
                             faults=('swap-role', 'value-base', 'reordered-hash', 'prefixed-person'))
        for name, k, msg, changed, stage in (
                ('changed-R', one, m, one + sig[64:], 'equation'), ('changed-key', two, m, sig, 'equation'),
                ('changed-message', one, m + '00', sig, 'equation'), ('short-sig', one, m, sig[:-2], 'width'),
                ('long-sig', one, m, sig + '00', 'width'), ('short-key', one[:-2], m, sig, 'width'),
                ('long-key', one + '00', m, sig, 'width')):
            yield from signature(tag + name, role, k, msg, changed, stage)
        for bad, encoded in [('negative-zero-identity', le32((1 << 255) + 1)),
                             ('negative-zero-two', le32((1 << 255) + Q - 1)),
                             ('nonsquare', le32(2)), ('noncanonical', le32(Q))]:
            yield from signature(tag + bad + '-key', role, encoded, m, identity + le32(0), 'key')
            yield from signature(tag + bad + '-R', role, identity, m, encoded + le32(0), 'R')
        yield from signature(tag + 'r-minus-one', role, identity, m, encode(scale(base, -1)) + le32(R-1))
        for name, scalar in [('r', R), ('r-plus-one', R+1), ('two-r', 2*R), ('max', (1 << 256)-1)]:
            nonce = encode(scale(base, scalar % R))
            yield from signature(tag + name, role, identity, m, nonce + le32(scalar), 'scalar', ('reduce-s',))
        for name, k in [('identity', identity), ('order-two', le32(Q-1)), ('order-eight', encode(torsion))]:
            yield from signature(tag + name + '-key', role, k, m, identity + le32(0))
        # Same order-eight point is refused by the actual surrounding rk/cv/epk checks.
        yield from signature(tag + 'cofactored', role, identity, m, encode(torsion) + le32(0), faults=('uncofactored',))
        for name, key, nonce, n in [('mixed-key', encode(add(base, torsion)), two, 2),
                                    ('mixed-R', one, encode(add(scale(base, 2), torsion)), 2),
                                    ('small-R', one, encode(torsion), 0)]:
            yield from signature(tag + name, role, key, m, nonce + le32((n + challenge(nonce, key, m)) % R))
        for fault in ('reordered-hash', 'prefixed-person'):
            altered = two + le32((2 + challenge(two, one, m, fault)) % R)
            yield from signature(tag + 'only-' + fault, role, one, m, altered, 'equation', (fault,))


def vectors(directory):
    bundles = sources(directory)
    t = scale(decode(le32(11)), R)
    require(scale(t, 4) != IDENTITY and scale(t, 8) == IDENTITY, 'order-eight fixture')
    mixed = add(BASE['spend'], t)
    rows = [*original_rows(bundles), *multiple_rows(directory, bundles), *point_rows(t, mixed),
            *arithmetic_rows(t, mixed), *signature_rows(t)]
    require(len({r.name for r in rows}) == len(rows), 'duplicate arithmetic row')
    return bundles, rows
