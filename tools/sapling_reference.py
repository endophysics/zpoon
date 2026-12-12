"""Independent original-byte Sapling verifier-input expectations.

This is a variable-time qualification reference, not a cryptographic verifier.
The explicit input vectors omit the Groth16 implicit leading coefficient 1.
"""
from dataclasses import dataclass
from hashlib import sha256

import v6_reference
import zip229_reference
import zip244_reference
from offline_config import strict_json
from orchard_action_reference import _policy
from v5_cases import parse_v5

Q = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
R = int.from_bytes(bytes.fromhex('b72cf7d65e0e97d08210c8cc932068a6003b3401013b6706a9af3365eab47d0e'), 'little')
D = -10240 * pow(10241, -1, Q) % Q
IDENTITY = (0, 1)
# Protocol's ValueCommitment value generator, represented in affine Jubjub coordinates.
VALUE_BASE = (0x273f910d9ecc1615d8618ed1d15fef4e9472c89ac043042d36183b2cb4d7ef51,
              0x466a7e3a82f67ab1d32294fd89774ad6bc3332d0fa1ccd18a77a81f50667c8d7)
SPEND_KEY_SHA256 = 'e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869'
OUTPUT_KEY_SHA256 = 'd7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c'

class ReferenceError(ValueError):
    pass

def field(raw):
    if len(raw) != 32 or int.from_bytes(raw, 'little') >= Q:
        raise ReferenceError('noncanonical field encoding')
    return int.from_bytes(raw, 'little')

def _sqrt(n):
    n %= Q
    if n == 0:
        return 0
    if pow(n, (Q - 1) // 2, Q) != 1:
        raise ReferenceError('non-curve point')
    s, t = 0, Q - 1
    while t % 2 == 0:
        s += 1
        t //= 2
    z = 2
    while pow(z, (Q - 1) // 2, Q) != Q - 1:
        z += 1
    c, x, b, m = pow(z, t, Q), pow(n, (t + 1) // 2, Q), pow(n, t, Q), s
    while b != 1:
        i, v = 1, b * b % Q
        while v != 1:
            v = v * v % Q
            i += 1
        w = pow(c, 1 << (m - i - 1), Q)
        x, b, c, m = x * w % Q, b * w * w % Q, w * w % Q, i
    return x

def point(raw, *, non_small=False):
    if len(raw) != 32:
        raise ReferenceError('point length')
    encoded = int.from_bytes(raw, 'little')
    sign, v = encoded >> 255, encoded & ((1 << 255) - 1)
    if v >= Q:
        raise ReferenceError('noncanonical point')
    denominator = (1 + D * v * v) % Q
    if not denominator:
        raise ReferenceError('invalid point denominator')
    u = _sqrt((v * v - 1) * pow(denominator, -1, Q))
    if u == 0 and sign:
        raise ReferenceError('noncanonical sign')
    if u % 2 != sign:
        u = -u % Q
    result = (u, v)
    if non_small and scale(result, 8) == IDENTITY:
        raise ReferenceError('small-order point')
    return result

def add(p, q):
    u, v = p
    x, y = q
    product = D * u * x * v * y % Q
    return ((u * y + v * x) * pow(1 + product, -1, Q) % Q,
            (v * y + u * x) * pow(1 - product, -1, Q) % Q)

def scale(p, n):
    if n < 0:
        return scale((-p[0] % Q, p[1]), -n)
    result = IDENTITY
    while n:
        if n & 1:
            result = add(result, p)
        p = add(p, p)
        n >>= 1
    return result

def encode(p):
    return (p[1] | ((p[0] & 1) << 255)).to_bytes(32, 'little').hex()

def le32(n):
    return n.to_bytes(32, 'little').hex()

def binding_key(spends, outputs, balance):
    total = IDENTITY
    for p in spends:
        total = add(total, p)
    for p in outputs:
        total = add(total, (-p[0] % Q, p[1]))
    return encode(add(total, scale(VALUE_BASE, -balance)))

def spend_inputs(cv, rk, anchor, nullifier):
    c, r = point(cv, non_small=True), point(rk, non_small=True)
    a = field(anchor)
    if len(nullifier) != 32:
        raise ReferenceError('nullifier length')
    n = int.from_bytes(nullifier, 'little')
    return [le32(v) for v in (*r, *c, a, n & ((1 << 254) - 1), n >> 254)]

def output_inputs(cv, cmu, epk):
    c, e = point(cv, non_small=True), point(epk, non_small=True)
    return [le32(v) for v in (*c, *e, field(cmu))]

@dataclass(frozen=True)
class BundleExpectation:
    job: dict
    observation: dict
    source_spans: dict

def read_block(raw, *, profile_bytes, height, previous_outputs):
    """Select all V5/V6 bundles, binding their digest to ordered resolved outputs."""
    consensus = strict_json(profile_bytes, 'Sapling profile')['consensus']
    policy = _policy(consensus, height)
    block, _ = v6_reference._block(raw, 0, len(raw))
    header_end = block['header']['location'][1]
    bound = {'height': height, 'rawSha256': sha256(raw).hexdigest(),
             'blockHash': sha256(sha256(raw[:header_end]).digest()).digest()[::-1].hex(),
             'parentHash': raw[4:36][::-1].hex(), 'profileSha256': sha256(profile_bytes).hexdigest(), 'joinSplitIndex': 0}
    result = []
    for record in block['transactions']:
        classification = record['classification']
        if classification not in ('v5', 'v6'):
            continue
        v5 = classification == 'v5'
        start, stop = record['location']
        view = parse_v5(raw, start, stop) if v5 else record['v6']
        if view['branchId']['value'] != policy.branch or policy.revision is None or (not v5 and policy.revision != 'postNu63'):
            raise ReferenceError('format/branch does not match parent-selected policy')
        s = view['sapling']
        if not s['spends'] and not s['outputs']:
            continue
        reference = zip244_reference if v5 else zip229_reference
        tx = reference.parse(raw, start, stop)
        previous = [entry.copy() for entry in previous_outputs.get(record['index'], [])]
        message = reference.signature_tree(tx, {'target': 'shielded', 'inputIndex': None, 'hashType': None, 'previousOutputs': previous})['digest']
        balance = int.from_bytes(tx.sapling_value_balance, 'little', signed=True)
        anchor = tx.sapling_anchor
        spends = [{'cv': x.cv.hex(), 'rk': x.rk.hex(), 'nullifier': x.nullifier.hex(), 'proof': x.proof.hex(),
                   'signature': x.spend_auth_sig.hex(), 'inputs': spend_inputs(x.cv, x.rk, anchor, x.nullifier)} for x in tx.sapling_spends]
        outputs = [{'cv': x.cv.hex(), 'cmu': x.cmu.hex(), 'ephemeralKey': x.ephemeral_key.hex(), 'proof': x.proof.hex(),
                    'inputs': output_inputs(x.cv, x.cmu, x.ephemeral_key)} for x in tx.sapling_outputs]
        observation = {'source': 'sapling-batch-validator', 'format': 5 if v5 else 6, 'balance': balance,
                       'anchor': anchor.hex() if anchor is not None else None, 'sighash': message,
                       'bindingKey': binding_key([point(x.cv) for x in tx.sapling_spends], [point(x.cv) for x in tx.sapling_outputs], balance),
                       'bindingSignature': tx.sapling_binding_sig.hex(), 'spends': spends, 'outputs': outputs,
                       'spendKeySha256': SPEND_KEY_SHA256, 'outputKeySha256': OUTPUT_KEY_SHA256,
                       'queued': True, 'validated': True}
        spans = {'transaction': [start, stop], 'balance': s['valueBalance']['location'],
                 'anchor': s['sharedAnchor']['location'] if s['sharedAnchor'] else None,
                 'bindingSignature': s['bindingSig']['location'],
                 'spends': [{k: x[k]['location'] for k in ('cv', 'rk', 'nullifier', 'proof', 'spendAuthSig')} for x in s['spends']],
                 'outputs': [{k: x[k]['location'] for k in ('cv', 'cmu', 'ephemeralKey', 'proof')} for x in s['outputs']]}
        result.append(BundleExpectation({**bound, 'txIndex': record['index'], 'previousOutputs': previous, 'kind': 6}, observation, spans))
    return result

def match_receipts(expected, receipts, *, failed_tx=None):
    """Check complete ordered Sapling receipt inventory and exact observations."""
    from historical_v5_bytes import _strict_equal
    if type(receipts) is not list:
        raise ReferenceError('receipt list expected')
    selected = []
    for receipt in receipts:
        if type(receipt) is not dict or type(receipt.get('job')) is not dict or type(receipt['job'].get('kind')) is not int:
            raise ReferenceError('malformed receipt')
        if receipt['job']['kind'] == 6:
            selected.append(receipt)
        elif 'saplingAuthorization' in receipt or 'saplingFailure' in receipt:
            raise ReferenceError('foreign Sapling observation')
    if len(selected) != len(expected) or len({r['job'].get('txIndex') for r in selected}) != len(selected):
        raise ReferenceError('missing or duplicate Sapling receipts')
    if failed_tx is not None and failed_tx not in [b.job['txIndex'] for b in expected]:
        raise ReferenceError('missing failed target')
    for receipt, bundle in zip(selected, expected, strict=True):
        for key, value in bundle.job.items():
            _strict_equal(receipt['job'].get(key), value, 'Sapling job.' + key)
        failed = bundle.job['txIndex'] == failed_tx
        required = {'ok': not failed, 'code': 'sapling' if failed else 'ok',
                    'proofs': 0 if failed else len(bundle.observation['spends']) + len(bundle.observation['outputs']),
                    'spendSignatures': 0 if failed else len(bundle.observation['spends']), 'bindingSignatures': 0 if failed else 1}
        for key, value in required.items():
            _strict_equal(receipt.get(key), value, 'Sapling receipt.' + key)
        if failed:
            _strict_equal(receipt.get('saplingFailure'), 'batch', 'Sapling batch failure')
            if 'saplingAuthorization' in receipt:
                raise ReferenceError('failed receipt claims successful authorization')
        else:
            _strict_equal(receipt.get('saplingAuthorization'), bundle.observation, 'Sapling authorization')
            if 'saplingFailure' in receipt:
                raise ReferenceError('successful receipt claims failure')

def check_receipt(raw, height, ordinal, profile_bytes, previous_outputs, receipt):
    """Check one selected fresh native observation against its original block."""
    expected = read_block(raw, profile_bytes=profile_bytes, height=height,
                          previous_outputs={ordinal: previous_outputs})
    selected = [bundle for bundle in expected if bundle.job['txIndex'] == ordinal]
    if len(selected) != 1:
        raise ReferenceError('selected transaction must contain exactly one Sapling bundle')
    match_receipts(selected, [receipt])
    return selected[0]
