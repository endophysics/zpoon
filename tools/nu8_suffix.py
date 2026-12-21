"""Original-byte helpers for configured NU8 suffix construction.

These functions construct candidates and independent transparent-inventory projections;
none performs proof-of-work, native authorization, shielded-state validation, or
acceptance.  Test keys and signing factories are supplied explicitly by the caller.
"""
from copy import deepcopy
import hashlib
import hmac
import json
import subprocess

import fees_cases
import typed_coin_cases as coin_cases
import typed_coin_reference as coins
import v6_reference as v6
import v7_block_reference as block
import v7_legacy_cases as legacy
import v7_legacy_reference as ecdsa
import v7_pq_reference as pq
import v7_digest_reference as digest
import v7_reference as wire
import v7_transparent_cases as transparent


def old_transaction(version, branch, height, inputs, outputs):
    """Encode a V5/V6 transaction; inputs/outputs are serialized wire records."""
    if version not in (5, 6):
        raise ValueError('old format must be V5 or V6')
    raw = v6.v6_bytes(branch=branch, lock_time=0, expiry_height=height,
                      inputs=list(inputs), outputs=list(outputs))
    if version == 5:
        raw = bytes.fromhex('050000800a27a726') + raw[8:-1]
    return raw


def old_input(txid, index, script=b'', sequence=0xffffffff):
    """Serialize an old-format input; txid is the 32-byte wire-order digest."""
    if len(txid) != 32:
        raise ValueError('txid must be 32 bytes')
    return (txid + index.to_bytes(4, 'little') + wire.compact(len(script)) + script
            + sequence.to_bytes(4, 'little'))


def old_coinbase(version, branch, height, outputs):
    # CScriptNum is minimally encoded; the extra byte gives the coinbase script
    # its mandatory two-byte minimum even at small heights.
    number = height.to_bytes((height.bit_length() + 7) // 8 or 1, 'little')
    if number[-1] & 0x80:
        number += b'\x00'
    script = legacy.push(number) + b'\x00'
    return old_transaction(version, branch, height,
                           [old_input(bytes(32), 0xffffffff, script)], outputs)


def v7_transaction(branch, legacy_inputs=(), legacy_outputs=(), pq_inputs=(),
                   pq_outputs=(), unlocks=(), fee=0, removal=0, lock=0,
                   effects=(), auths=(), deltas=()):
    """Encode a balanced transparent V7 ordinary transaction.

    Callers provide shielded effect/auth/delta rows when applicable. The
    transparent delta is derived from supplied input values and output values;
    each input is (wire_outpoint_and_sequence, value).
    """
    legacy_inputs, pq_inputs = list(legacy_inputs), list(pq_inputs)
    legacy_outputs, pq_outputs = list(legacy_outputs), list(pq_outputs)
    unlocks = list(unlocks)
    if len(unlocks) != len(legacy_inputs) + len(pq_inputs):
        raise ValueError('one unlocking script is required per input')
    amount = (sum(value for _, value in legacy_inputs + pq_inputs)
              - sum(int.from_bytes(o[:8], 'little', signed=True)
                    for o in legacy_outputs + pq_outputs))
    ds = list(deltas)
    if amount:
        ds.append(('0', '0', str(amount)))
    if fee:
        ds.append(('5', '0', str(-fee)))
    if removal:
        ds.append(('6', '0', str(-removal)))
    if sum(int(row[2]) for row in ds) != 0:
        raise ValueError('V7 deltas do not balance')
    body = transparent.payload([p for p, _ in legacy_inputs], legacy_outputs,
                               [p for p, _ in pq_inputs], pq_outputs, lock=lock)
    auth = b''.join(transparent.record(b'\x00', script) for script in unlocks)
    raw = transparent.envelope(body, auth if unlocks else None,
                               extra_effects=effects, extra_auths=auths,
                               extra_deltas=ds)
    raw = bytearray(raw)
    raw[8:12] = branch.to_bytes(4, 'little')
    return bytes(raw)


def v7_coinbase(branch, height, subsidy, deposits, legacy_outputs=(), pq_outputs=(),
                claimed_fees=0, mandatory_fees=0, effects=(), auths=(), deltas=()):
    """Encode a V7 coinbase with explicitly supplied economic plan and pool rows."""
    legacy_outputs, pq_outputs = list(legacy_outputs), list(pq_outputs)
    amount = sum(int.from_bytes(o[:8], 'little', signed=True)
                 for o in legacy_outputs + pq_outputs)
    ds = list(deltas)
    if amount:
        ds.append(('0', '0', str(-amount)))
    issued = subsidy - sum(value for _, value in deposits) - mandatory_fees
    if issued:
        ds.append(('1', '0', str(issued)))
    if claimed_fees:
        ds.append(('5', '0', str(claimed_fees)))
    if sum(int(row[2]) for row in ds) != 0:
        raise ValueError('V7 coinbase deltas do not balance')
    cb = fees_cases.cb(height, subsidy, deposits)
    body = transparent.payload(outs=legacy_outputs, pouts=pq_outputs)
    raw = transparent.envelope(body, extra_effects=[('1', '0', cb.hex()), *effects],
                               extra_auths=auths, extra_deltas=ds)
    raw = bytearray(raw)
    raw[8:12] = branch.to_bytes(4, 'little')
    raw[12:16] = height.to_bytes(4, 'little')
    return bytes(raw)


def configured_economics(height, max_subsidy, parent_reserve, fees, removals):
    """Project the unchanged configured-regtest-NU7 schedule during NU8.

    This arithmetic is not an accepted-state claim: callers must derive fees,
    removals and parent reserve from the same authorized original transactions.
    The configured stream set has expired before H600.
    """
    if not 600 <= height < 640:
        raise ValueError('outside configured NU8 interval')
    fees, removals = list(fees), list(removals)
    maximum = 2_100_000_000_000_000
    if any(not 0 <= value <= maximum for value in
           [max_subsidy, parent_reserve, *fees, *removals]):
        raise ValueError('monetary input out of range')
    halving = (1458 + height - 480) // 864
    scheduled = (max_subsidy // 2 // 3) // (1 << halving)
    additional = (parent_reserve * (6_931_680_000 // 864) + 9_999_999_999) // 10_000_000_000
    gross, voluntary = sum(fees), sum(removals)
    mandatory = 6 * gross // 10
    subsidy = scheduled + additional
    reserve = parent_reserve - additional + mandatory + voluntary
    if (gross > maximum or additional > parent_reserve or
            not 0 <= reserve <= maximum or subsidy > maximum):
        raise ValueError('monetary result out of range')
    return {'scheduled': scheduled, 'additional': additional, 'subsidy': subsidy,
            'grossFees': gross, 'mandatoryFees': mandatory, 'minerFees': gross - mandatory,
            'voluntary': voluntary, 'reserve': reserve, 'deposits': []}


def historical_test_key():
    """Derive the corpus's public test-only transparent key (seed 0x51).

    Uses ZIP-32/BIP-44 testnet path m/44'/1'/0'/0/0. The expected P2PKH
    identity is checked before any signing; this is never production key code.
    """
    material = hmac.new(b'Bitcoin seed', b'\x51' * 32, hashlib.sha512).digest()
    secret, chain = int.from_bytes(material[:32], 'big'), material[32:]
    for index in (44 | 0x80000000, 1 | 0x80000000, 0x80000000, 0, 0):
        point = ecdsa.multiply(secret)
        public = bytes([2 + (point[1] & 1)]) + point[0].to_bytes(32, 'big')
        data = (b'\x00' + secret.to_bytes(32, 'big') if index & 0x80000000 else public)
        material = hmac.new(chain, data + index.to_bytes(4, 'big'), hashlib.sha512).digest()
        secret = (secret + int.from_bytes(material[:32], 'big')) % ecdsa.N
        chain = material[32:]
        if not secret:
            raise ValueError('invalid test key derivation')
    point = ecdsa.multiply(secret)
    public = bytes([2 + (point[1] & 1)]) + point[0].to_bytes(32, 'big')
    if ecdsa.digest('hash160', public).hex() != '0ada1792c85edf8f4ec5a867105457f8db037121':
        raise ValueError('historical test key does not match retained parent script')
    return secret, public


def sign_legacy_input(build, spent, branch, ordinal, secret, public):
    """Sign one V7 legacy input from original bytes using nonproduction key material."""
    def message(raw):
        tx = {'source': coin_cases._source(raw), 'ordinal': str(ordinal), 'selection': None}
        q = {'id': 'suffix-legacy-sign', 'job': '1', 'budget': '2000000', 'epoch': str(branch)}
        result = digest.expected(coins._digest_request(q, tx, 'all', spent))
        if result.get('status') != 'ok':
            raise ValueError(result)
        messages = [bytes.fromhex(site['digest']) for site in result['signatures']
                    if site['kind'] == 'legacy']
        if len(messages) != 1:
            raise ValueError('expected exactly one legacy input')
        return messages[0]

    unsigned = build(b'')
    signed_message = message(unsigned)
    key = secret.to_bytes(32, 'big')
    h = (int.from_bytes(signed_message, 'big') % ecdsa.N).to_bytes(32, 'big')
    k, v = bytes(32), b'\x01' * 32
    k = hmac.new(k, v + b'\x00' + key + h, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    k = hmac.new(k, v + b'\x01' + key + h, hashlib.sha256).digest()
    v = hmac.new(k, v, hashlib.sha256).digest()
    while True:
        v = hmac.new(k, v, hashlib.sha256).digest()
        nonce = int.from_bytes(v, 'big')
        if 1 <= nonce < ecdsa.N:
            r = ecdsa.multiply(nonce)[0] % ecdsa.N
            s = (pow(nonce, -1, ecdsa.N) *
                 (int.from_bytes(signed_message, 'big') + r * secret)) % ecdsa.N
            if r and s:
                s = min(s, ecdsa.N - s)
                body = ecdsa._integer(r) + ecdsa._integer(s)
                signature = b'\x30' + bytes([len(body)]) + body + b'\x01'
                break
        k = hmac.new(k, v + b'\x00', hashlib.sha256).digest()
        v = hmac.new(k, v, hashlib.sha256).digest()
    if not ecdsa.verify(public, signature[:-1], signed_message):
        raise ValueError('generated ECDSA signature does not verify')
    signed = build(legacy.push(signature) + legacy.push(public))
    if message(signed) != signed_message:
        raise ValueError('legacy signing message changed after authorization')
    return {'transaction': signed, 'message': signed_message, 'signature': signature, 'key': public}


class BonsaiFactory:
    """JSONL native fixture factory; seed 37 is public and strictly nonproduction."""

    def __init__(self, executable, seed=37):
        self.executable, self.seed, self.process = executable, seed, None

    def __enter__(self):
        self.process = subprocess.Popen([self.executable, 'fixture'], stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, text=True)
        return self

    def __exit__(self, exc_type, exc, tb):
        self.process.stdin.close()
        status = self.process.wait()
        if status and exc_type is None:
            raise RuntimeError(f'Bonsai fixture factory exited {status}')

    def sign(self, message):
        if self.process is None or self.process.stdin is None or self.process.stdout is None:
            raise RuntimeError('Bonsai fixture factory is not open')
        self.process.stdin.write(json.dumps({'seed': self.seed, 'message': message.hex(),
                                             'context': pq.CONTEXT.hex()}) + '\n')
        self.process.stdin.flush()
        line = self.process.stdout.readline()
        if not line:
            raise RuntimeError('Bonsai fixture factory exited without a reply')
        response = json.loads(line)
        return bytes.fromhex(response['key']), bytes.fromhex(response['signature'])


def sign_pq(factory, build, spent, branch, ordinal):
    """Sign one PQ site over original V7 bytes; ``build`` takes the script bytes.

    Build once with the returned public-key body and an empty signature; derive
    the exact digest from the supplied ordered spent coins, sign it natively,
    and rebuild with the resulting unlocking script. The digest is rederived
    after rebuilding, so authorizing-data changes cannot silently move the site.
    """
    key, _ = factory.sign(b'')
    body = legacy.push(key) + b'\xba'
    commitment = pq.commitment(body)

    def signing(raw):
        tx = {'source': coin_cases._source(raw), 'ordinal': str(ordinal), 'selection': None}
        q = {'id': 'suffix-pq-sign', 'job': '1', 'budget': '2000000', 'epoch': str(branch)}
        result = digest.expected(coins._digest_request(q, tx, 'all', spent))
        if result.get('status') != 'ok':
            raise ValueError(result)
        messages = [bytes.fromhex(site['digest']) for site in result['signatures']
                    if site['kind'] == 'pq']
        if len(messages) != 1:
            raise ValueError('expected exactly one PQ input')
        return messages[0]

    unsigned = build(legacy.push(b'') + legacy.push(body))
    message = signing(unsigned)
    actual_key, signature = factory.sign(message)
    if actual_key != key:
        raise ValueError('Bonsai public key changed')
    signed = build(legacy.push(signature) + legacy.push(body))
    if signing(signed) != message:
        raise ValueError('PQ signing message changed after authorization')
    return {'transaction': signed, 'body': body, 'commitment': commitment,
            'key': key, 'signature': signature, 'message': message}


def block_candidate(header, transactions, parent_history, branch, cut):
    """Bind roots to a supplied header template; caller must subsequently mine it.

    The header includes its CompactSize solution. parent_history is display-order
    hex; cut is the exact block-reference context for the retained parent.
    """
    transactions = list(transactions)
    if len(header) < 141 or not transactions:
        raise ValueError('header and coinbase are required')
    raw = bytearray(header + wire.compact(len(transactions)) + b''.join(transactions))
    request = {'id': 'suffix-candidate', 'job': 1, 'sourceHex': raw.hex(),
               'start': 0, 'limit': len(raw), 'countBudget': len(transactions),
               'budget': 2000000,
               'context': {'history': parent_history, 'epoch': branch,
                           'mode': 'historyAuthorization', 'cut': cut}}
    result = block.expected(request)
    if result['status'] != 'ok':
        raise ValueError(result)
    raw[36:68] = bytes.fromhex(result['transactionRoot'])[::-1]
    raw[68:100] = bytes.fromhex(result['combinedCommitment'])[::-1]
    # The observation was obtained before installing the roots and is not an
    # acceptance or a claim that the final header satisfies contextual checks.
    return bytes(raw), result


def transparent_projection(entries, transactions, branch, height, maturity=100):
    """Project exact ordered coin consumption/creation, including same-block spends.

    Input entries use typed_coin_reference's wire-order hash/coin schema. This
    is an inventory oracle only, not a balance, authorization or state oracle.
    """
    table = {}
    for entry in entries:
        c = deepcopy(entry['coin'])
        key = (entry['key']['hash'], int(entry['key']['index']))
        if key != (c['hash'], int(c['index'])) or key in table:
            raise ValueError('invalid parent inventory')
        table[key] = c
    initial_txids = {key[0] for key in table}
    seen, rows = set(), []
    q = {'id': 'suffix-projection', 'epoch': str(branch), 'job': '1', 'budget': '2000000'}
    for ordinal, raw in enumerate(transactions):
        tx = {'source': coin_cases._source(raw), 'ordinal': str(ordinal), 'selection': None}
        version, txid, cb, inputs, outputs, _ = coins._frame(q, tx)
        if txid in seen or txid in initial_txids or cb != (ordinal == 0):
            raise ValueError('duplicate transaction or coinbase position')
        seen.add(txid)
        spent = []
        for digest, index, kind in inputs:
            c = table.pop((digest, index), None)
            if c is None or c['kind'] != kind:
                raise ValueError('missing or wrong-kind input')
            if c['coinbase'] and int(c['created']) + maturity > height:
                raise ValueError('immature coinbase')
            spent.append(c)
        created = []
        for index, out in enumerate(outputs):
            c = {'hash': txid, 'index': str(index), **out, 'created': str(height),
                 'coinbase': cb, 'version': str(version), 'creator': str(ordinal)}
            if coins._eligible(c):
                table[(txid, index)] = c
                created.append(c)
        rows.append({'txid': txid, 'version': version, 'coinbase': cb,
                     'spent': spent, 'created': created})
    inventory = sorted(table.values(), key=lambda c: (int.from_bytes(bytes.fromhex(c['hash']), 'little'), int(c['index'])))
    return {'scope': 'transparent-inventory-only', 'height': height,
            'rows': rows, 'inventory': inventory}
