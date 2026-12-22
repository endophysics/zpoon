"""Nonproduction shielded fixture factory for exact transaction authorization.

All fixture keys, notes and randomness are public and must never hold funds.  This
module generates primitive evidence, not an accepted block or a reachable anchor.
The caller owns transaction construction, contextual balances and note history.
"""

import json
import subprocess

import v7_authorization_reference as authorization

POOL_TYPES = {'sapling': 2, 'orchard': 3, 'ironwood': 4}
FIXTURE_POOLS = {
    'sapling': 'sapling', 'output': 'sapling',
    'sapling-positive-balance': 'sapling',
    'orchard': 'orchard', 'orchard-positive-balance': 'orchard',
    'orchard-negative-balance': 'orchard',
    'ironwood': 'ironwood', 'ironwood-positive-balance': 'ironwood',
    'ironwood-negative-balance': 'ironwood', 'coinbase': 'ironwood',
    'recoverable-coinbase': 'ironwood',
}


class Factory:
    """Persistent fixture-factory process; transcript receives JSONL if supplied."""

    def __init__(self, executable, transcript=None):
        self.worker = subprocess.Popen([str(executable)], stdin=subprocess.PIPE,
                                       stdout=subprocess.PIPE, text=True, bufsize=1)
        self.transcript = transcript

    def __enter__(self):
        return self

    def __exit__(self, typ, value, traceback):
        self.worker.stdin.close()
        status = self.worker.wait()
        self.worker.stdout.close()
        if typ is None and status:
            raise RuntimeError(f'shielded native process exited {status}')

    def exchange(self, request):
        self.worker.stdin.write(json.dumps(request, separators=(',', ':')) + '\n')
        self.worker.stdin.flush()
        line = self.worker.stdout.readline()
        if not line:
            raise RuntimeError('shielded native process closed its output')
        response = json.loads(line)
        if self.transcript is not None:
            self.transcript.write(json.dumps({'request': request, 'response': response},
                                             separators=(',', ':')) + '\n')
            self.transcript.flush()
        if 'error' in response:
            raise RuntimeError(response['error'])
        return response

    def fixture(self, name, messages):
        if name not in FIXTURE_POOLS:
            raise ValueError(f'unknown shielded fixture {name}')
        for message in messages:
            if len(bytes.fromhex(message)) != 32:
                raise ValueError('authorization messages must be 32 bytes')
        result = self.exchange({'fixture': name, 'messages': messages})
        if set(result) != {'effect', 'auth', 'balance'}:
            raise ValueError('unexpected shielded fixture response')
        return result

    def verify(self, plans, scope):
        """Verify every proof and signature in the original-byte plans natively."""
        results = []
        for plan in plans:
            request = {'pool': plan['pool'], 'revision': plan['revision'],
                       'scope': scope, 'bundle': plan['bundle']}
            response = self.exchange(request)
            if set(response) != {'request', 'derived', 'calls'} or response['request'] != request:
                raise ValueError(f"native {plan['pool']} rejection: {response}")
            if response.get('calls') != plan['calls']:
                raise ValueError(f"native {plan['pool']} calls differ from source inventory")
            results.append(response)
        return results


def legacy_bundle(pool, fixture):
    """Transcode one generated bundle to its V5/V6 wire section.

    The native factory emits V7 payloads with explicit per-site signature-info
    records. V5/V6 use the same proof objects but serialize bare signatures.
    This function accepts only the factory's single-byte counts and info=00.
    """
    effect = bytes.fromhex(fixture['effect'])
    auth = bytes.fromhex(fixture['auth'])
    balance = int(fixture['balance']).to_bytes(8, 'little', signed=True)
    if not effect:
        raise ValueError('empty shielded effect')
    count = effect[0]

    def signatures(data, count):
        if len(data) != count * 66:
            raise ValueError('wrong fixture signature section length')
        out = bytearray()
        for i in range(count):
            record = data[i * 66:(i + 1) * 66]
            if record[:2] != b'\x01\x00':
                raise ValueError('unsupported signature-info encoding')
            out.extend(record[2:])
        return bytes(out)

    if pool == 'sapling':
        spend_end = 1 + count * 96
        if spend_end >= len(effect):
            raise ValueError('truncated Sapling effect')
        outputs = effect[spend_end]
        if len(effect) != spend_end + 1 + outputs * 756:
            raise ValueError('invalid Sapling effect length')
        anchor_size = 32 if count else 0
        proof_end = anchor_size + count * 192
        sig_end = proof_end + count * 66
        output_end = sig_end + outputs * 192
        if len(auth) != output_end + 66:
            raise ValueError('invalid Sapling authorization length')
        return (effect + balance + auth[:proof_end] +
                signatures(auth[proof_end:sig_end], count) +
                auth[sig_end:output_end] + signatures(auth[output_end:], 1))
    if pool not in ('orchard', 'ironwood'):
        raise ValueError('unknown shielded pool')
    if len(effect) != 1 + count * 820 + 1 or len(auth) < 33:
        raise ValueError('invalid protocol effect or authorization length')
    # Preserve the canonical CompactSize proof length, including its prefix.
    marker = auth[32]
    width = 1 if marker < 253 else {253: 3, 254: 5, 255: 9}[marker]
    if len(auth) < 32 + width:
        raise ValueError('truncated proof length')
    proof_len = marker if width == 1 else int.from_bytes(auth[33:32 + width], 'little')
    if width > 1 and proof_len < {3: 253, 5: 65536, 9: 4294967296}[width]:
        raise ValueError('noncanonical proof length')
    proof_end = 32 + width + proof_len
    if len(auth) != proof_end + (count + 1) * 66:
        raise ValueError('invalid protocol proof or signatures')
    return effect + balance + auth[:proof_end] + signatures(auth[proof_end:], count + 1)


def sign_legacy(factory, names, build_transaction, signing_digest):
    """Two-pass old-format signing against the caller's exact ZIP-244 digest.

    build_transaction takes a mapping of pool names to V5/V6 wire sections and
    returns original bytes. signing_digest(bytes) computes the shielded digest
    from that complete transaction and its resolved transparent prevouts.
    Returns (bytes, fixtures); the caller must perform contextual validation.
    """
    for pool, name in names.items():
        if FIXTURE_POOLS.get(name) != pool:
            raise ValueError('fixture does not match pool')
    provisional = {pool: factory.fixture(name, []) for pool, name in names.items()}
    def build(values):
        return build_transaction({pool: legacy_bundle(pool, value) for pool, value in values.items()})
    digest = signing_digest(build(provisional))
    if not isinstance(digest, bytes) or len(digest) != 32:
        raise ValueError('legacy shielded signing digest must be 32 bytes')
    signed = {}
    for pool, name in names.items():
        effect = bytes.fromhex(provisional[pool]['effect'])
        count = effect[0]
        value = factory.fixture(name, [digest.hex()] * (count + 1))
        if (value['effect'], value['balance']) != (provisional[pool]['effect'], provisional[pool]['balance']):
            raise ValueError('fixture effects changed during signing')
        signed[pool] = value
    transaction = build(signed)
    if signing_digest(transaction) != digest:
        raise ValueError('legacy signing digest changed during signing')
    return transaction, signed


def suffix_ironwood(factory, coin, branch, height, fee, removal=0, ordinal=1):
    """Build a signed V7 Ironwood-output transaction spending an OP_TRUE coin.

    Returns original transaction bytes, the single-occurrence digest request,
    and verified native replies. The request supplies the exact spent coin and
    transaction bytes but is not a block or acceptance certificate. The fixture
    uses the empty Ironwood anchor: the parent must actually retain that anchor,
    the generated nullifiers must be fresh, and its balance must cover the
    selected fee, removal and three-unit shielded output.
    """
    import nu8_suffix as suffix
    import typed_coin_cases as coin_cases
    import v7_authorization_cases as cases
    import v7_transparent_cases as transparent

    if coin['kind'] != 'legacy' or coin['script'] != '51':
        raise ValueError('suffix fixture requires a legacy OP_TRUE input')
    value = int(coin['value'])
    point = (bytes.fromhex(coin['hash']) + int(coin['index']).to_bytes(4, 'little')
             + (0xffffffff).to_bytes(4, 'little'))

    def build(payloads):
        item = payloads[4]
        balance = int(item['balance'])
        output_value = value - fee - removal + balance
        if output_value < 0:
            raise ValueError('input does not cover shielded output and charges')
        raw = suffix.v7_transaction(
            branch, legacy_inputs=[(point, value)],
            legacy_outputs=[transparent.legacy(output_value, b'\x51')],
            unlocks=[b''], fee=fee, removal=removal,
            effects=[('4', '0', item['effect'])],
            auths=[('4', '0', item['auth'])],
            deltas=[('4', '0', str(balance))] if balance else [])
        q = cases._base()
        q['epoch'] = str(branch)
        q['context'].update(parent=str(height - 1), height=str(height))
        q['funding']['cut'] = dict(q['context'])
        q['entries'] = [coin_cases._entry(coin)]
        q['transactions'] = [{'source': coin_cases._source(raw),
                              'ordinal': str(ordinal), 'selection': None}]
        return q

    request, plans = sign_v7(factory, {4: 'ironwood-negative-balance'}, build, 0)
    replies = factory.verify(plans, {'case': 'configured-nu8-ironwood-output',
                                     'height': str(height), 'ordinal': str(ordinal)})
    return bytes.fromhex(request['transactions'][0]['source']['bytes']), request, replies


def sign_v7(factory, names, build_request, ordinal):
    """Build and sign a V7 occurrence bound to its actual resolved-input request.

    names maps pool type (2, 3, 4) to a factory fixture. build_request(fixtures)
    must construct the complete typed-coin request containing the occurrence;
    it is called twice, with provisional then signed payloads. Return the final
    request and original-byte-derived native plans. The provisional signatures
    are never returned as an authorized transaction.
    """
    for typ, name in names.items():
        if FIXTURE_POOLS.get(name) not in POOL_TYPES or POOL_TYPES[FIXTURE_POOLS[name]] != typ:
            raise ValueError('fixture does not match pool')
    provisional = {typ: factory.fixture(name, []) for typ, name in names.items()}
    first = authorization.inventory(build_request(provisional), ordinal)
    if {POOL_TYPES[p['pool']] for p in first} != set(names):
        raise ValueError('transaction inventory does not contain exactly the requested pools')
    signed = {}
    for plan in first:
        typ = POOL_TYPES[plan['pool']]
        bundle = plan['bundle']
        sites = bundle.get('spends', bundle.get('actions', []))
        messages = [site['auth']['message'] for site in sites] + [bundle['binding']['message']]
        value = factory.fixture(names[typ], messages)
        if (value['effect'], value['balance']) != (provisional[typ]['effect'], provisional[typ]['balance']):
            raise ValueError('fixture effects changed during signing')
        signed[typ] = value
    request = build_request(signed)
    final = authorization.inventory(request, ordinal)
    if len(first) != len(final):
        raise ValueError('transaction shielded inventory changed during signing')
    for before, after in zip(first, final, strict=True):
        if before['pool'] != after['pool']:
            raise ValueError('transaction shielded pool order changed during signing')
        before_calls, after_calls = before['calls'], after['calls']
        if len(before_calls) != len(after_calls):
            raise ValueError('transaction authorization coverage changed during signing')
        for a, b in zip(before_calls, after_calls, strict=True):
            if a['role'] != b['role'] or a['index'] != b['index']:
                raise ValueError('transaction authorization sites changed during signing')
            if a['args']['kind'] == 'proof':
                if a['args'] != b['args']:
                    raise ValueError('proof inputs changed during signing')
            elif (a['args']['key'], a['args']['message']) != (b['args']['key'], b['args']['message']):
                raise ValueError('signing key or transaction digest changed during signing')
    return request, final
