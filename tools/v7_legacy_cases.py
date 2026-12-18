"""Deterministic, public-material V7 legacy authorization cases."""
from copy import deepcopy

import typed_coin_cases as typed
import typed_coin_reference as coins
import v7_transparent_cases as tr
import v7_legacy_reference as ref


def push(data):
    n = len(data)
    if n < 76: return bytes([n]) + data
    if n < 256: return b'\x4c' + bytes([n]) + data
    return b'\x4d' + n.to_bytes(2, 'little') + data


def p2sh(redeem):
    return b'\xa9\x14' + ref.digest('hash160', redeem) + b'\x87'


def _branch(source, branch=ref.EPOCH):
    raw = bytearray.fromhex(source['bytes'])
    raw[8:12] = branch.to_bytes(4, 'little')
    return typed._source(raw)


def _tx(ins, outs, pins=(), unlocks=(), *, lock=0, infos=None, epoch=ref.EPOCH):
    infos = infos or [b'\0'] * (len(ins) + len(pins))
    unlocks = list(unlocks) + [b''] * (len(ins) + len(pins) - len(unlocks))
    auth = b''.join(tr.record(info, unlock) for info, unlock in zip(infos, unlocks))
    return _branch(typed._source(tr.envelope(tr.payload(ins, outs, pins, lock=lock), auth)), epoch)


def _base():
    q = typed._request()
    q['epoch'] = str(ref.EPOCH)
    q['transactions'][0]['source'] = _branch(q['transactions'][0]['source'])
    return q


def _input(coin, sequence=0xfffffffe):
    return typed._input(coin)[:36] + sequence.to_bytes(4, 'little')


def _make(locks, *, unlocks=(), pq=False, locktime=0, sequences=None, infos=None):
    q = _base()
    cs = [typed._coin(71+i, 20) for i in range(len(locks))]
    for c, script in zip(cs, locks): c['script'] = script.hex()
    pc = typed._coin(90, 20, kind='pq', created=499, version=7) if pq else None
    q['entries'] = [typed._entry(c) for c in cs] + ([typed._entry(pc)] if pc else [])
    ins = [_input(c, (sequences or [0xfffffffe]*len(cs))[i]) for i, c in enumerate(cs)]
    pins = [_input(pc)] if pc else []
    outs = [tr.legacy(20*(len(cs)+len(pins)), b'\x51')]
    typed._add(q, _tx(ins, outs, pins, unlocks, lock=locktime, infos=infos))
    return q


def _replace_unlocks(q, unlocks, infos=None):
    tx = q['transactions'][1]
    _, _, _, _, outs, parsed = coins._frame(q, tx)
    ins = [bytes.fromhex(x['hash'][2])+bytes.fromhex(x['prevoutIndex'][1][2])+bytes.fromhex(x['sequence'][1][2]) for x in parsed['inputs']]
    pins = [bytes.fromhex(x['hash'][2])+bytes.fromhex(x['prevoutIndex'][1][2])+bytes.fromhex(x['sequence'][1][2]) for x in parsed['pqInputs']]
    outbytes = [tr.legacy(int(x['value']), bytes.fromhex(x['script'])) if x['kind'] == 'legacy' else
                tr.pq(int(x['value']), int(x['format']), int(x['scheme'])) for x in outs]
    lock = int(parsed['lockTime'][0]) if parsed['lockTime'] else 0
    tx['source'] = _tx(ins, outbytes, pins, unlocks, lock=lock, infos=infos, epoch=int(q['epoch']))


def _messages(q):
    result = coins.expected(q)
    if 'error' in result: raise ValueError(result['error'])
    return [bytes.fromhex(s['digest']) for s in result['rows'][1]['signing']['signatures'] if s['kind'] == 'legacy']


def cases():
    rows = []
    def add(name, family, q):
        q = deepcopy(q); q['id'] = name
        rows.append((name, family, q))
    key, other = ref.public_key('a'), ref.public_key('b')
    checksig = push(key)+b'\xac'
    def signed(lock=checksig, *, unlock=lambda s: push(s), pq=False, high=False, locktime=0):
        q = _make([lock], pq=pq, locktime=locktime)
        sig = ref.sign(_messages(q)[0], high=high)
        _replace_unlocks(q, [unlock(sig)])
        return q
    q = signed(); add('legacy-checksig','signature',q)
    redeem = checksig
    add('legacy-p2sh','p2sh',signed(p2sh(redeem), unlock=lambda s:push(s)+push(redeem)))
    false_redeem = push(other)+b'\xac'
    add('legacy-p2sh-false','p2sh',signed(p2sh(false_redeem),
        unlock=lambda s:push(s)+push(false_redeem)))
    add('legacy-stack-signature','signature',signed(push(key)+b'\xad'+push(key)+b'\xac', unlock=lambda s:push(s)+b'\x76'))
    add('legacy-multiple-checks','signature',signed(push(key)+b'\xad'+push(key)+b'\xac', unlock=lambda s:push(s)+push(s)))
    multisig = b'\x51'+push(key)+push(other)+b'\x52\xae'
    add('legacy-multisig-later-key','multisig',signed(multisig,unlock=lambda s:b'\x00'+push(s)))
    add('legacy-no-signature','inventory',_make([b'\x51']))
    for tag in (2,3,0x81,0x82,0x83):
        add(f'legacy-suffix-{tag:02x}','operand',signed(unlock=lambda s,t=tag:push(s[:-1]+bytes([t]))))
    untried = b'\x52'+push(key)+push(other)+b'\x52\xae\x91'
    # Distinct DER encodings keep the skipped and reached operands identifiable
    # even in the counterfactual execution with both suffixes corrected.
    skipped = _make([untried])
    message = _messages(skipped)[0]
    _replace_unlocks(skipped, [b'\x00'+push(ref.sign(message, high=True)[:-1]+b'\x02')+push(ref.sign(message))])
    add('legacy-untried-operand','operand',skipped)
    add('legacy-invalid-key-not','operand',signed(push(b'bad')+b'\xac\x91',unlock=lambda s:push(s[:-1]+b'\x02')))
    add('legacy-false-trial-not','operand',signed(push(other)+b'\xac\x91',unlock=lambda s:push(s[:-1]+b'\x02')))
    add('legacy-empty-signature','operand',_make([checksig+b'\x91'],unlocks=[b'\x00']))
    add('legacy-arbitrary-dummy','multisig',signed(multisig,unlock=lambda s:push(b'not-null')+push(s)))
    add('legacy-skipped-data','operand',_make([b'\x00\x63'+push(b'\x02')+push(key)+b'\xac\x68\x51']))
    add('legacy-unused-push','operand',_make([b'\x75\x51'], unlocks=[push(b'\x02')]))
    add('legacy-pq-only','inventory',_make([], pq=True))
    add('legacy-unsupported-metadata','metadata',_make([b'\x51'],infos=[b'\x01']))
    redeem2 = push(key)+b'\xac\x91'
    add('legacy-two-inputs-p2sh','inventory',_make([p2sh(redeem2)]*2,unlocks=[b'\x00'+push(redeem2)]*2))
    mixed = signed(pq=True); add('legacy-mixed-pq','pq',mixed)
    changed = deepcopy(mixed); changed['entries'][1]['coin']['commitment'] = '12'*32
    _replace_unlocks(changed, [b'']); m = _messages(changed)[0]; _replace_unlocks(changed,[push(ref.sign(m))])
    add('legacy-mixed-pq-changed','pq',changed)
    changed = deepcopy(q); changed['entries'][0]['coin']['value']='21'
    _, _, _, _, _, parsed = coins._frame(changed, changed['transactions'][1])
    inp = bytes.fromhex(parsed['inputs'][0]['hash'][2])+bytes.fromhex(parsed['inputs'][0]['prevoutIndex'][1][2])+bytes.fromhex(parsed['inputs'][0]['sequence'][1][2])
    unlock = bytes.fromhex(parsed['inputs'][0]['auth']['scriptSig'][2])
    changed['transactions'][1]['source'] = _tx([inp],[tr.legacy(21,b'\x51')],unlocks=[unlock])
    add('legacy-wrong-amount','association',changed)
    changed = deepcopy(q); changed['entries'][0]['coin']['script']=(push(other)+b'\xac').hex(); add('legacy-wrong-script','association',changed)
    changed = deepcopy(q); changed['entries'][0]['key']['hash']='ab'*32; changed['entries'][0]['coin']['hash']='ab'*32; add('legacy-wrong-outpoint','association',changed)
    changed = deepcopy(q); c=changed['entries'][0]['coin']; c.pop('script'); c.update(kind='pq',version='7',created='499',format='0',scheme='1',commitment='ab'*32); add('legacy-wrong-kind','association',changed)
    changed = deepcopy(q); changed['entries'][0]['coin']['created']='500'; add('legacy-stale-row','association',changed)
    cltv = b'\x51\xb1\x75\x51'
    add('legacy-locktime-pass','locktime',_make([cltv],locktime=1))
    add('legacy-locktime-fail','locktime',_make([cltv],locktime=0))
    add('legacy-final-sequence','locktime',_make([cltv],locktime=1,sequences=[0xffffffff]))
    add('legacy-absent-locktime','locktime',_base())
    retry = _make([checksig, checksig])
    first, second = _messages(retry)
    _replace_unlocks(retry, [push(ref.sign(first)), push(ref.sign(first))])
    add('legacy-late-failure','continuation',retry)
    _replace_unlocks(retry, [push(ref.sign(first)), push(ref.sign(second))])
    add('legacy-retry','continuation',retry)
    for label, extra in [('one', {}), ('demand', {'signature':'02'})]:
        retry['transactions'][1]['selection'] = dict(type=0, variant=0, kind='legacy', index=0, **extra)
        add('legacy-filter-'+label, 'inventory', retry)
    unsupported = _make([b'\x51', b'\x51'], infos=[b'\x00', b'\x01'])
    unsupported['transactions'][1]['selection'] = dict(type=0, variant=0, kind='legacy', index=0)
    add('legacy-unselected-metadata', 'metadata', unsupported)
    add('legacy-high-s','encoding',signed(high=True))
    add('legacy-nonminimal-push','encoding',signed(unlock=lambda s:b'\x4c'+bytes([len(s)])+s))
    add('legacy-wrong-signature','signature',signed(push(other)+b'\xac'))
    two = _make([checksig,checksig]); messages = _messages(two)
    _replace_unlocks(two,[push(ref.sign(m)) for m in messages])
    add('legacy-two-signed-inputs','inventory',two)
    distinct = _make([checksig,push(other)+b'\xac']); messages = _messages(distinct)
    _replace_unlocks(distinct,[push(ref.sign(messages[0],'a')),push(ref.sign(messages[1],'b'))])
    add('legacy-two-distinct-signed','inventory',distinct)
    add('legacy-checksigverify-suffix','operand',signed(push(key)+b'\xad\x51', unlock=lambda s:push(s[:-1]+b'\x02')))
    add('legacy-multisigverify-suffix','operand',signed(multisig[:-1]+b'\xaf\x51', unlock=lambda s:b'\x00'+push(s[:-1]+b'\x02')))
    add('legacy-untried-nonder','operand',signed(untried, unlock=lambda s:b'\x00'+push(b'\x99\x01')+push(s)))
    add('legacy-hash-op','primitive',_make([push(b'abc')+b'\xa8'+push(ref.digest('sha256',b'abc'))+b'\x87']))
    add('legacy-locktime-type','locktime',_make([push(ref.encode(500000000))+b'\xb1\x75\x51'],locktime=499999999))
    add('legacy-locktime-time','locktime',_make([push(ref.encode(500000000))+b'\xb1\x75\x51'],locktime=500000000))
    add('legacy-false-trial-not-valid','operand',signed(push(other)+b'\xac\x91'))
    add('legacy-invalid-key-not-valid','operand',signed(push(b'bad')+b'\xac\x91'))
    x, y = ref.multiply(ref.test_scalar('a'))
    uncompressed = b'\x04'+x.to_bytes(32,'big')+y.to_bytes(32,'big')
    hybrid = bytes([6+(y & 1)])+uncompressed[1:]
    add('legacy-uncompressed-key','encoding',signed(push(uncompressed)+b'\xac'))
    add('legacy-hybrid-key','encoding',signed(push(hybrid)+b'\xac'))
    add('legacy-bad-der','encoding',_make([checksig],unlocks=[push(b'\x30\x01\x01')]))
    add('legacy-der-suffix-precedence','encoding',_make([checksig],unlocks=[push(b'\x30\x01\x02')]))
    changed = deepcopy(q); changed['transactions'][1]['source']=_branch(changed['transactions'][1]['source'],0x37a5165b); add('legacy-branch-mismatch','epoch',changed)
    # Change the header before signing: removing only the deployment guard
    # must authorize the spend, not merely expose a stale signature.
    changed = _make([checksig])
    changed['epoch'] = str(0x37a5165b)
    for tx in changed['transactions']:
        tx['source'] = _branch(tx['source'], int(changed['epoch']))
    _replace_unlocks(changed, [push(ref.sign(_messages(changed)[0]))])
    add('legacy-foreign-branch','epoch',changed)
    # Spend an output created by an earlier transaction in the same resolved batch.
    batch = _base(); first = typed._coin(95,20); batch['entries']=[typed._entry(first)]
    source = _tx([_input(first)],[tr.legacy(20,b'\x51')],[ ],[b''])
    typed._add(batch,source); txid=typed._txid(batch,source,1)
    created = dict(first,hash=txid,index='0',script='51')
    typed._add(batch,_tx([_input(created)],[tr.legacy(20,b'\x51')],unlocks=[b'']))
    add('legacy-batch-created','inventory',batch)
    # Sign one valid three-input row, then replace exactly one operand at
    # a time. Every later input still requires a genuine native trial.
    triple = _make([checksig] * 3)
    operands = [push(ref.sign(m)) for m in _messages(triple)]
    for i, position in enumerate(('first', 'middle', 'last')):
        changed = operands.copy()
        changed[i] = operands[(i + 1) % len(operands)]
        _replace_unlocks(triple, changed)
        add('legacy-prefix-' + position, 'prefix', triple)
    _replace_unlocks(triple, operands)
    add('legacy-prefix-retry', 'prefix', triple)
    add('legacy-equal-zero', 'prefix', _make([b'\x51', b'\x51']))
    return rows
