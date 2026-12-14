"""Frozen independent type-0 request inventory; all APIs exercise exact decoding."""
import json
from pathlib import Path
from observations import canonical_hash
import v7_reference as outer
import v7_shielded_cases as shielded

REQUESTS = Path(__file__).resolve().parents[1] / 'fixtures/v7-transparent-requests.json'
BUDGET = dict(shielded.BUDGET)
HEADER = shielded.HEADER


def data(seed, n):
    return shielded.data(seed, n)


def inp(seed, index=None):
    return data(seed, 32) + (seed if index is None else index).to_bytes(4, 'little') + (0xffffffff-seed).to_bytes(4, 'little')


def legacy(value, script=b''):
    return value.to_bytes(8, 'little', signed=True) + outer.compact(len(script)) + script


def pq(value, fmt=0, scheme=1, seed=30):
    return value.to_bytes(8, 'little', signed=True) + bytes([fmt, scheme]) + data(seed, 32)


def record(info=b'\0', script=b''):
    return outer.compact(len(info)) + info + outer.compact(len(script)) + script


def payload(ins=(), outs=(), pins=(), pouts=(), lock=0):
    effect = b''.join(outer.compact(len(xs)) + b''.join(xs) for xs in (ins, outs, pins, pouts))
    return effect + (lock.to_bytes(4, 'little') if ins or pins else b'')


def envelope(effect=None, auth=None, delta=None, variant=0, extra_effects=(), extra_auths=(), extra_deltas=()):
    es = list(extra_effects); az = list(extra_auths); ds = list(extra_deltas)
    if effect is not None: es.append(('0', str(variant), effect.hex()))
    if auth is not None: az.append(('0', str(variant), auth.hex()))
    if delta is not None: ds.append(('0', str(variant), str(delta)))
    return outer.encode({'header': HEADER, 'deltas': sorted([list(map(str, x)) for x in ds], key=lambda x:int(x[0])),
                         'effects': sorted([list(map(str, x)) for x in es], key=lambda x:int(x[0])),
                         'auths': sorted([list(map(str, x)) for x in az], key=lambda x:int(x[0]))})


def request(raw, start=0, limit=None, budget=None):
    return {'bytes': raw.hex(), 'start': str(start), 'limit': str(len(raw) if limit is None else limit),
            'budget': dict(BUDGET if budget is None else budget)}


def cases():
    rows = []
    def add(ident, family, raw, **kw):
        rows.append({'id': ident, 'family': family, 'request': request(raw, **kw)})
    li = payload(ins=[inp(1)], lock=0); la = record(b'\0', b'\x51')
    lo = payload(outs=[legacy(7,b'\x51')])
    pi = payload(pins=[inp(2)], lock=23); pa = record(b'\0', b'\x52')
    po = payload(pouts=[pq(9)])
    def mixed(seed, neighbor='abcd'):
        shared = inp(seed)
        e = payload([shared, inp(seed+1)], [legacy(5,b'\x6a'), legacy(0,b''), legacy(8,b'\x51')],
                    [shared, inp(seed+2), inp(seed+3), inp(seed+4)],
                    [pq(10+i,seed=seed+i) for i in range(5)], lock=42)
        a = b''.join(record(info, bytes([seed, i, 0x51])) for i, info in enumerate((b'\0', b'\x81\xaa', b'\0', b'\0', b'\0', b'\0')))
        return envelope(e, a, seed, extra_effects=[('7','9',neighbor)], extra_auths=[('7','9','1234')], extra_deltas=[('7','9','-3')])
    one, two = mixed(10), mixed(40)
    backing = b'\xaa\xbb' + one + b'\xcc\xdd' + two + b'\xee'
    add('absent','presence',envelope())
    add('opaque','presence',envelope(b'\xff',b'\x01',variant=4))
    for name,e,a in [('legacy-in',li,la),('legacy-out',lo,None),('pq-in',pi,pa),('pq-out',po,None)]:
        add(name,'positive',envelope(e,a))
    add('mixed','owner',backing,start=2,limit=2+len(one))
    add('mixed-other','owner',backing,start=4+len(one),limit=4+len(one)+len(two))
    changed = b'\x12\x34' + one + b'\x56\x78' + two + b'\x90'
    add('changed-outside-window','owner',changed,start=2,limit=2+len(one))
    neighbor = mixed(10,'ef01')
    add('changed-neighbor','owner',b'\xaa\xbb'+neighbor,start=2,limit=2+len(neighbor))
    s = shielded.sapling(1,1); o = shielded.orchard(1); iw = shielded.orchard(1,160,7)
    # Valid coinbase effect: height 1, subsidy 50, zero deposits, empty miner data/signals.
    cb = (1).to_bytes(4,'little') + (50).to_bytes(8,'little') + b'\0\0\0'
    extras = [('1','0',cb.hex()),('2','0',s[0].hex()),('3','0',o[0].hex()),('4','0',iw[0].hex()),('7','9','abcd')]
    auths = [('2','0',s[1].hex()),('3','0',o[1].hex()),('4','0',iw[1].hex()),('7','9','1234')]
    add('all-pools','composition',envelope(lo,extra_effects=extras,extra_auths=auths))
    add('coinbase','composition',envelope(payload(outs=[legacy(3,b'\x51')],pouts=[pq(4)]),delta=-7,extra_effects=[('1','0',cb.hex())]))
    add('missing-pq-counts','framing',envelope(lo[:-2]))
    add('empty','shape',envelope(b'\0'*4))
    add('missing-lock','framing',envelope(li[:-4],la))
    add('unexpected-lock','framing',envelope(lo+b'\0'*4))
    add('trailing-auth','framing',envelope(li,la+b'\0'))
    add('trailing-effect','framing',envelope(lo+b'\0'))
    add('unknown-info','metadata',envelope(li,record(b'\x81\x00\xfe',b'\x51\x52')))
    add('zero-extra','metadata',envelope(li,record(b'\0\x01',b'\x51')))
    add('long-pq-script','metadata',envelope(pi,record(b'\0',data(9,11000))))
    add('negative','values',envelope(payload(pouts=[pq(-1)])))
    add('extra-auth','pair',envelope(lo,b''))
    add('missing-auth','pair',envelope(li))
    add('delta-only','pair',envelope(delta=1))
    faults = [('short-input',li[:20],la),('short-pq-output',po[:-1],None),
              ('huge-count',b'\xff'+b'\xff'*8,None),('nonminimal-count',b'\xfd\x01\x00'+li[1:],la),
              ('empty-info',li,record(b'',b'\x51')),('huge-info',li,b'\xff'+b'\xff'*8),
              ('short-auth',li,b'\x01\x00'),('nonminimal-info',li,b'\xfd\x01\x00\x00\x00'),
              ('surplus-record',li,la+record()),('short-pq-count',lo[:-1],None)]
    for name,e,a in faults: add(name,'adversarial',envelope(e,a))
    add('short-adjacent','framing',envelope(lo[:-1],extra_effects=[('7','9','00')]))
    add('null-pq','local',envelope(payload(pins=[b'\0'*32+b'\xff'*4+b'\0'*4]),record()))
    add('coinbase-input','local',envelope(li,la,extra_effects=[('1','0',cb.hex())]))
    add('pq-unknown-info','local',envelope(pi,record(b'\x01\xaa')))
    for name,v,f,schema in [('pq-zero',0,0,1),('pq-min',-(1<<63),0,1),('pq-max',(1<<63)-1,0,1),
                             ('pq-money-max',2100000000000000,0,1),('pq-money-over',2100000000000001,0,1),
                             ('pq-format',1,1,1),('pq-scheme',1,0,2)]:
        add(name,'values',envelope(payload(pouts=[pq(v,f,schema)])))
    add('legacy-negative','values',envelope(payload(outs=[legacy(-1)])))
    add('identical-inputs','indices',envelope(payload([inp(4)],pins=[inp(4)]),record()+record()))
    add('script-252','compact',envelope(payload(outs=[legacy(1,data(2,252))])))
    add('script-253','compact',envelope(payload(outs=[legacy(1,data(2,253))])))
    for n in (252, 253):
        add(f'outputs-{n}', 'count-boundary', envelope(payload(outs=[legacy(1) for _ in range(n)])))
        add(f'info-{n}', 'compact', envelope(li,record(b'\x01'+data(5,n-1),b'\x51')))
    add('multi-push-script','metadata',envelope(li,record(b'\0',b'\x01\x01\x01\x02\xac\xad')))
    add('multi-signature-nonall','metadata',envelope(li,record(b'\0',b'\x02\x30\x01\x02\x30\x02\xae')))
    add('auth-count-prefix','framing',envelope(li,b'\x01'+la))
    add('max-le32','values',envelope(payload(ins=[b'\x44'*32+b'\xff'*8],lock=0xffffffff),record()))
    add('malformed-output-script','values',envelope(payload(outs=[legacy(1,b'\x4c\xff')])))
    add('truncated-pq-input','framing',envelope(payload(pins=[inp(3)])[:20],record()))
    add('huge-script-length','framing',envelope(li,b'\x01\x00\xff'+b'\xff'*8))
    add('nonminimal-script-length','framing',envelope(li,b'\x01\x00\xfd\x01\x00\x51'))
    add('coinbase-pq-input-only','local',envelope(pi,pa,extra_effects=[('1','0',cb.hex())]))
    physical_zero = envelope(lo,delta=1)
    add('physical-zero-delta','exact',physical_zero[:19]+b'\0'*8+physical_zero[27:])
    add('legacy-extremes','values',envelope(payload(outs=[legacy(-(1<<63)),legacy((1<<63)-1)])))
    add('pq-empty-script','metadata',envelope(pi,record()))
    mixed_effect = payload([inp(1)],pins=[inp(2)])
    a, b = record(b'\x01\xaa',b'\x51'), record(b'\x02\xbb',b'\x52')
    add('auth-distinct','owner',envelope(mixed_effect,a+b))
    add('auth-reordered','owner',envelope(mixed_effect,b+a))
    add('auth-wrong-boundary','framing',envelope(mixed_effect,a))
    mixed_missing = payload([inp(10),inp(11)], [legacy(5,b'\x6a'),legacy(0),legacy(8,b'\x51')],
                            [inp(10),inp(12),inp(13),inp(14)], [pq(10+i,seed=10+i) for i in range(5)], lock=42)
    add('missing-second-kind-auth','framing',envelope(mixed_missing,record()+record(b'\x81\xaa')))
    add('script-short-adjacent','framing',envelope(li,b'\x01\x00\x02\x51',extra_auths=[('7','9','00')],extra_effects=[('7','9','')]))
    add('items-exact','budget',envelope(lo),budget=dict(BUDGET,items='1'))
    add('items-refused','budget',envelope(lo),budget=dict(BUDGET,items='0'))
    add('items-preflight','budget',envelope(b'\x01'),budget=dict(BUDGET,items='0'))
    add('four-list-items-exact','budget',one,budget=dict(BUDGET,items='14'))
    add('four-list-items-short','budget',one,budget=dict(BUDGET,items='13'))
    add('payload-exact','budget',envelope(lo),budget=dict(BUDGET,payload=str(len(lo))))
    add('payload-refused','budget',envelope(lo),budget=dict(BUDGET,payload=str(len(lo)-1)))
    add('auth-payload-refused','budget',envelope(li,record(b'\0',data(1,100))),budget=dict(BUDGET,payload=str(len(li))))
    add('total-payload-exact','budget',envelope(li,la),budget=dict(BUDGET,totalPayload=str(len(li)+len(la))))
    add('total-payload-refused','budget',envelope(li,la),budget=dict(BUDGET,totalPayload=str(len(li)+len(la)-1)))
    add('outer-trailing-exact','exact',envelope(lo)+b'\0')
    add('failure-then-healthy','sequence',envelope(lo))
    return rows


def validate_inventory(rows):
    manifest = json.loads(REQUESTS.read_text())
    actual = [{'id': r['id'], 'family': r['family'], 'hash': canonical_hash(r['request'])} for r in rows]
    if len({r['id'] for r in actual}) != len(actual) or actual != manifest['requests']:
        raise ValueError('transparent request inventory mismatch')
    return {r['id']: r['hash'] for r in actual}
