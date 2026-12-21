"""Public test keys only. ZIP 248 signing from the exact complete V7 occurrence."""
import hashlib

from fees_cases import cb
import typed_coin_cases as coin
from v7_authorization_reference import inventory
import v7_reference as wire
import v7_shielded_reference as shielded
import v7_transparent_cases as transparent


def coinbase(branch, height, subsidy, mandatory_fees, gross_fees, transparent_value,
             payload, *, deposits=(), voluntary=0):
    balance = int(payload['balance'])
    available = subsidy - sum(v for _, v in deposits) - mandatory_fees
    if balance != -5 or transparent_value != available + gross_fees + balance - voluntary:
        raise ValueError('inconsistent recoverable coinbase payout')
    values = [(0, -transparent_value), (1, available), (4, balance),
              (5, gross_fees), (6, -voluntary)]
    outputs = transparent.payload(outs=[transparent.legacy(transparent_value, b'\x51')])
    return wire.encode({
        'header': list(map(str, (0x80000007, 0x8787a320, branch, height))),
        'deltas': [[str(k), '0', str(v)] for k, v in values if v],
        'effects': [['0', '0', outputs.hex()], ['1', '0', cb(height, subsidy, deposits).hex()],
                    ['4', '0', payload['effect']]],
        'auths': [['4', '0', payload['auth']]]})


def signing_request(branch, height, raw):
    return {'id': 'nu8-coinbase', 'epoch': str(branch), 'budget': '200000', 'job': '1',
            'context': {'height': str(height), 'parent': str(height - 1)}, 'entries': [],
            'transactions': [{'ordinal': '0', 'source': coin._source(raw), 'selection': None}]}


def build_v7_coinbase(branch, height, subsidy, mandatory_fees, gross_fees, transparent_value,
                      factory, *, deposits=(), voluntary=0):
    """Return original bytes and final native plans. Authorization is a separate check."""
    def build(messages):
        payload = factory.fixture('recoverable-coinbase', messages)
        raw = coinbase(branch, height, subsidy, mandatory_fees, gross_fees, transparent_value,
                       payload, deposits=deposits, voluntary=voluntary)
        plans = inventory(signing_request(branch, height, raw), 0)
        plan, = plans
        if plan['pool'] != 'ironwood':
            raise ValueError('wrong coinbase pool')
        return raw, plans, payload['effect'], [c['args']['message'] for c in plan['calls']
                                               if c['args']['kind'] == 'signature']
    _, _, effect, messages = build([])
    if len(messages) != 3:
        raise ValueError('missing Ironwood signature site')
    raw, plans, final, signed = build(messages)
    if final != effect or signed != messages:
        raise ValueError('coinbase changed while signing')
    return raw, plans


def recovery_request(branch, block, coinbase_bytes):
    """Block is the exact bounded original, excluding any transport prefix/suffix."""
    budget = dict.fromkeys(('perMap', 'entries', 'payload', 'totalPayload', 'items'), '200000')
    parsed = shielded.observe({**coin._source(coinbase_bytes), 'budget': budget})
    pool, = [p for p in parsed['pools'] if p['status'] == 'projected']
    if int(pool['type']) != 4:
        raise ValueError('unexpected shielded pool')
    actions = [''.join(field[2] for field in fields) for _, fields in pool['actions']]
    if not actions or any(len(a) != 1640 for a in actions):
        raise ValueError('incomplete Ironwood source')
    return {'recovery': 'ironwood-v3', 'rawSha256': hashlib.sha256(block).hexdigest(),
            'branchId': branch, 'actions': actions}
