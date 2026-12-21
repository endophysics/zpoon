"""Experimental partial component comparisons, not accepted-block evidence.

Expected public amounts follow ZIPs 218/237/280/1018 with integer rounding;
configured cases use the selected profile only after its streams have ended.
The configured Zebra network is not a full reproduction of the profile: its
funding/disbursement history, magic, PoW and checkpoints are not compared.
Original synthetic V7 bytes are nonproduction; Zebra and this corpus share no
transaction parser, though Zebra itself uses zcash_primitives for parsing.
Coinbase checks assume their supplied fee total and parent reserve, and do not
verify authorization, history, block header, or transaction semantics.
"""


def cases(root):
    # The funding handoff is 12% deferred and 8% major grants/FDLDF. On
    # Testnet the original stream expired before activation, at 4,497,948.
    def expected(net, h, parent, fees):
        configured = net == 'configured'
        active = h >= (600 if configured else 3685000 if net == 'mainnet' else 4726000)
        tracked = not configured or h >= 480
        upgrade = 'Nu8' if active else ('Nu6_3' if configured and not tracked else 'Nu7')
        branch = {'Nu8':'42e13092', 'Nu7':'77190ad9', 'Nu6_3':'37a5165b'}[upgrade]
        if configured:
            scheduled = 312500000 if h < 480 else 104166666
        elif net == 'mainnet':
            scheduled = 52083333 if h < 6132390 else 26041666
        else:
            scheduled = 52083333 if h < 4497948 else 26041666
        before = parent + (20001 if configured and h == 480 else 0)
        additional = ((before * (6931680000 // 864) + 9999999999) // 10000000000
                      if configured and h >= 600 else 0)
        total = scheduled + additional
        contribution = fees * 6 // 10 if tracked else 0
        change = ((20001 if configured and h == 480 else 0) + contribution - additional
                  if tracked else 0)
        if ((net == 'mainnet' and h < 6132390)
                or (net == 'testnet' and h < 4497948)):
            d = total * 12 // 100
            f = total * 8 // 100
            funding = [['Deferred', d], ['FutureDevAndLegalDefenseFund' if active else 'MajorGrants', f]]
            deposits = [[0,d]] + ([[1,f]] if active else [])
        else:
            funding, deposits = [], []
        return {'status':'ok','network':net,'height':h,'upgrade':upgrade,'branch':branch,
                'scheduled':scheduled,'additional':additional,'subsidy':total,
                'contribution':contribution,'nsm_change':change,'funding':funding,
                'deposits':deposits,'transaction':None}

    for network, activation in [('mainnet',3685000),('testnet',4726000)]:
        for h in (activation-1,activation,activation+1):
            req = {'network':network,'height':h,'parent_nsm':20001,'fees':3}
            yield f'{network}-{h}', req, expected(network,h,20001,3)
    for network, expiry in [('mainnet',6132390),('testnet',4497948)]:
        for h in (expiry-1,expiry,expiry+1):
            req = {'network':network,'height':h,'parent_nsm':20001,'fees':3}
            yield f'{network}-expiry-{h}', req, expected(network,h,20001,3)
    for h in (479,480,481,599,600,601):
        parent = 0 if h <= 480 else 20001
        req = {'network':'configured','height':h,'parent_nsm':parent,'fees':3}
        yield f'configured-{h}', req, expected('configured',h,parent,3)

    # Canonical V7 coinbase with one transparent output, on the post-stream
    # configured seam. The bytes are produced from the independent wire writer.
    import v7_transparent_cases as wire
    import fees_cases
    h = 600
    parent = 20001
    base = expected('configured',h,parent,0)
    total = base['subsidy']
    def tx(stated, output):
        effect = wire.payload(outs=[wire.legacy(output,b'\x51')])
        raw = wire.envelope(effect, delta=-output,
             extra_effects=[('1','0',fees_cases.cb(h,stated,()).hex())],
             extra_deltas=[('1','0',str(output))])
        return (raw[:8] + bytes.fromhex('9230e142') + raw[12:]).hex()
    for name, stated, output, checks in [
        ('coinbase-valid',total,total,{'subsidy':True,'miner_fees':True}),
        ('coinbase-wrong-subsidy',total+1,total,{'subsidy':False,'miner_fees':None}),
        ('coinbase-underclaim',total,total-1,{'subsidy':True,'miner_fees':False}),
        ('coinbase-continuation',total,total,{'subsidy':True,'miner_fees':True}),
    ]:
        change = [output,0,0,0,0,0,-base['additional'],0]
        installed = [output,0,0,0,0,0,parent-base['additional'],0]
        checks['effects'] = ({'gross_fees':0,'change':change,'installed':installed}
                             if checks['subsidy'] else None)
        raw = tx(stated,output)
        req = {'network':'configured','height':h,'parent_nsm':parent,'fees':0,'transaction':raw}
        result = dict(base, transaction={'bytes':raw,'version':7,'coinbase':True,
                     'gross_fee':None,'previous_values':[], 'nsm_delta':0,'declared_fee':None,
                     'coinbase_fields':{'height':h,'subsidy':stated,'deposits':[]},
                     'coinbase_checks':checks})
        yield name, req, result
    # The fee argument is independently supplied. The singleton block effects
    # necessarily report zero actual non-coinbase fees, even when this isolated
    # coinbase check is supplied a nonzero fee total.
    fee_base = expected('configured',600,parent,5)
    for name, stated_fee, valid in [('v7-fees-match',5,True),
                                    ('v7-fees-mismatch',4,False),
                                    ('v7-fees-continuation',5,True)]:
        out_value = total + 2
        effect = wire.payload(outs=[wire.legacy(out_value,bytes([81]))])
        raw = wire.envelope(effect,delta=-out_value,
             extra_effects=[('1','0',fees_cases.cb(600,total,()).hex())],
             extra_deltas=[('1','0',str(out_value-stated_fee)),('5','0',str(stated_fee))])
        raw = (raw[:8] + bytes.fromhex('9230e142') + raw[12:]).hex()
        effects = {'gross_fees':0,'change':[out_value,0,0,0,0,0,-base['additional'],0],
                   'installed':[out_value,0,0,0,0,0,parent-base['additional'],0]}
        req = {'network':'configured','height':600,'parent_nsm':parent,'fees':5,'transaction':raw}
        result = dict(fee_base,transaction={'bytes':raw,'version':7,'coinbase':True,
               'gross_fee':None,'previous_values':[],'nsm_delta':0,'declared_fee':stated_fee,
               'coinbase_fields':{'height':600,'subsidy':total,'deposits':[]},
               'coinbase_checks':{'subsidy':True,'miner_fees':valid,'effects':effects}})
        yield name,req,result
    removal = 11
    out_value = total-removal
    effect = wire.payload(outs=[wire.legacy(out_value,bytes([81]))])
    raw = wire.envelope(effect,delta=-out_value,
        extra_effects=[('1','0',fees_cases.cb(600,total,()).hex())],
        extra_deltas=[('1','0',str(total)),('6','0',str(-removal))])
    raw = (raw[:8] + bytes.fromhex('9230e142') + raw[12:]).hex()
    delta_nsm = removal-base['additional']
    effects = {'gross_fees':0,'change':[out_value,0,0,0,0,0,delta_nsm,0],
               'installed':[out_value,0,0,0,0,0,parent+delta_nsm,0]}
    req = {'network':'configured','height':600,'parent_nsm':parent,'fees':0,'transaction':raw}
    result = dict(base,transaction={'bytes':raw,'version':7,'coinbase':True,
           'gross_fee':None,'previous_values':[],'nsm_delta':-removal,'declared_fee':None,
           'coinbase_fields':{'height':600,'subsidy':total,'deposits':[]},
           'coinbase_checks':{'subsidy':True,'miner_fees':True,'effects':effects}})
    yield 'coinbase-voluntary-removal',req,result
    # Public Mainnet FDLDF and deferred deposits are separate fields; no
    # synthetic 50,000-ZEC removal or committee deadline is applied.
    h = 3685000
    base_public = expected('mainnet',h,parent,0)
    sub = base_public['subsidy']
    d, f = sub * 12 // 100, sub * 8 // 100
    output = sub - d - f
    for name, deposits, valid in [
        ('mainnet-fdldf-valid',((0,d),(1,f)),True),
        ('mainnet-fdldf-omitted',((0,d),),False),
        ('mainnet-fdldf-continuation',((0,d),(1,f)),True),
    ]:
        effect = wire.payload(outs=[wire.legacy(output,bytes([81]))])
        raw = wire.envelope(effect,delta=-output,
              extra_effects=[('1','0',fees_cases.cb(h,sub,deposits).hex())],
              extra_deltas=[('1','0',str(sub-sum(v for _,v in deposits)))])
        raw = (raw[:8] + bytes.fromhex('9230e142') + raw[12:]).hex()
        req = {'network':'mainnet','height':h,'parent_nsm':parent,'fees':0,'transaction':raw}
        effects = {'gross_fees':0,'change':[output,0,0,0,d,0,0,f],
                   'installed':[output,0,0,0,d,0,parent,f]} if valid else None
        result = dict(base_public, transaction={'bytes':raw,'version':7,'coinbase':True,
                      'gross_fee':None,'previous_values':[],'nsm_delta':0,'declared_fee':None,
                      'coinbase_fields':{'height':h,'subsidy':sub,'deposits':[list(x) for x in deposits]},
                      'coinbase_checks':{'subsidy':valid,'miner_fees':True if valid else None,
                                         'effects':effects}})
        yield name, req, result
    h = 600
    # Legacy coinbase height is encoded in the first input script; the
    # component still uses the NU8 context, not the transaction's format.
    import v5_cases
    import v6_reference
    cb_input = bytes(32) + bytes([255])*4 + bytes([3,2,88,2]) + bytes([255])*4
    for version in (5,6):
        for short in (False,True):
            out_value = total - int(short)
            out = wire.legacy(out_value,bytes([81]))
            if version == 5:
                raw = v5_cases._v5_bytes(branch_id=0x42e13092,lock_time=0,expiry_height=0,
                    inputs=[{'wireHex':cb_input.hex()}],outputs=[{'wireHex':out.hex()}],
                    spends=[],sapling_outputs=[])
            else:
                raw = v6_reference.v6_bytes(branch=0x42e13092,lock_time=0,expiry_height=0,
                                            inputs=[cb_input],outputs=[out])
            raw = raw.hex()
            effects = {'gross_fees':0,'change':[out_value,0,0,0,0,0,-base['additional'],0],
                       'installed':[out_value,0,0,0,0,0,parent-base['additional'],0]}
            req = {'network':'configured','height':600,'parent_nsm':parent,'fees':0,'transaction':raw}
            result = dict(base,transaction={'bytes':raw,'version':version,'coinbase':True,
                'gross_fee':None,'previous_values':[],'nsm_delta':0,'declared_fee':None,
                'coinbase_fields':None,
                'coinbase_checks':{'subsidy':True,'miner_fees':not short,'effects':effects}})
            yield f'v{version}-coinbase-{"underclaim" if short else "valid"}', req, result
    from modern_history import activation_coinbase
    activation = activation_coinbase(root).hex()
    original = expected('configured', 600, 26002, 0)
    gross = original['subsidy']
    payout = original['additional']
    effects = {'gross_fees': 0, 'change': [gross, 0, 0, 0, 0, 0, -payout, 0],
               'installed': [gross, 0, 0, 0, 0, 0, 26002 - payout, 0]}
    original['transaction'] = {'bytes': activation, 'version': 6, 'coinbase': True,
        'gross_fee': None, 'previous_values': [], 'nsm_delta': 0, 'declared_fee': None,
        'coinbase_fields': None, 'coinbase_checks': {'subsidy': True, 'miner_fees': True, 'effects': effects}}
    yield ('configured-activation-coinbase',
           {'network': 'configured', 'height': 600, 'parent_nsm': 26002, 'fees': 0, 'transaction': activation},
           original)
    # Resolved values are supplied in encoded legacy-input order. They are
    # component inputs, not evidence that these outpoints exist or are mature.
    import v5_cases
    import v6_reference
    previous = bytes([17]) * 32 + (0).to_bytes(4,'little')
    legacy_input = previous + bytes([0]) + bytes([255])*4
    legacy_output = wire.legacy(7,bytes([81]))
    branch = 0x42e13092
    v5 = v5_cases._v5_bytes(branch_id=branch,lock_time=0,expiry_height=0,
        inputs=[{'wireHex':legacy_input.hex()}],outputs=[{'wireHex':legacy_output.hex()}],
        spends=[],sapling_outputs=[])
    v6 = v6_reference.v6_bytes(branch=branch,lock_time=0,expiry_height=0,
                               inputs=[legacy_input],outputs=[legacy_output])
    v7_effect = wire.payload(ins=[wire.inp(17,index=0)],outs=[legacy_output])
    v7_auth = wire.record(bytes([0]),b'')
    # Input bytes differ from the legacy fixtures but the supplied value is 10.
    v7 = wire.envelope(v7_effect,v7_auth,delta=3,
                       extra_deltas=[('5','0','-2'),('6','0','-1')])
    v7 = v7[:8] + bytes.fromhex('9230e142') + v7[12:]
    second_input = bytes([18])*32 + (0).to_bytes(4,'little') + bytes([0]) + bytes([255])*4
    v6_mixed = v6_reference.v6_bytes(branch=branch,lock_time=0,expiry_height=0,
                                     inputs=[second_input],outputs=[legacy_output])
    members = [{'transaction':raw.hex(),'previous_values':[10]} for raw in (v5,v6_mixed,v7)]
    member_obs = [
        {'bytes':row['transaction'],'previous_values':[10],'version':version,
         'gross_fee':fee,'declared_fee':declared,'nsm_delta':nsm}
        for row,version,fee,declared,nsm in zip(members,(5,6,7),(3,3,2),(None,None,-2),(0,0,-1))
    ]
    gross = 8
    block_base = expected('configured',600,parent,gross)
    # A 60% aggregate fee contribution is floor(8*6/10)=4.
    # Include both an ordinary 1-zat and a coinbase 11-zat ZIP 233 removal.
    output = total + gross - 4 - 11
    for name, stated_fee, valid in [('mixed-formats-valid',8,True),
                                    ('mixed-formats-wrong-fee',7,False),
                                    ('mixed-formats-continuation',8,True)]:
        effect = wire.payload(outs=[wire.legacy(output,bytes([81]))])
        raw = wire.envelope(effect,delta=-output,
             extra_effects=[('1','0',fees_cases.cb(600,total,()).hex())],
             extra_deltas=[('1','0',str(output + 11 - stated_fee)),
                           ('5','0',str(stated_fee)),('6','0','-11')])
        raw = (raw[:8] + bytes.fromhex('9230e142') + raw[12:]).hex()
        nsm_change = 4+11+1-base['additional']
        transparent_change = output - 9
        effects = {'gross_fees':gross,
                   'change':[transparent_change,0,0,0,0,0,nsm_change,0],
                   'installed':[transparent_change,0,0,0,0,0,parent+nsm_change,0]}
        req = {'network':'configured','height':600,'parent_nsm':parent,'fees':gross,
               'transaction':raw,'members':members}
        result = dict(block_base,transaction={'bytes':raw,'version':7,'coinbase':True,
               'gross_fee':None,'previous_values':[],'nsm_delta':-11,'declared_fee':stated_fee,
               'coinbase_fields':{'height':600,'subsidy':total,'deposits':[]},
               'coinbase_checks':{'subsidy':True,'miner_fees':valid,'effects':effects,
                                  'members':member_obs}})
        yield name,req,result
    for version, raw, fee, removal in [(5,v5,3,0),(6,v6,3,0),(7,v7,2,1)]:
        raw = raw.hex()
        req = {'network':'configured','height':h,'parent_nsm':parent,'fees':0,
               'transaction':raw,'previous_values':[10]}
        result = dict(base, transaction={'bytes':raw,'version':version,'coinbase':False,
                     'gross_fee':fee,'previous_values':[10], 'nsm_delta':-removal,
                     'declared_fee':-2 if version == 7 else None,'coinbase_fields':None,
                     'coinbase_checks':None})
        yield f'v{version}-gross-fee', req, result
    raw = v5.hex()
    yield 'negative-remaining', {'network':'configured','height':h,'parent_nsm':parent,'fees':0,
        'transaction':raw,'previous_values':[6]}, {'status':'refused','stage':'remaining_value'}
    yield 'codec-refusal', {'network':'configured','height':600,'parent_nsm':parent,'fees':0,'transaction':'00'}, {'status':'refused','stage':'codec'}
    yield 'after-codec', {'network':'configured','height':600,'parent_nsm':parent,'fees':0}, base
    yield 'earlier-profile-unsupported', {'network':'configured','height':412,'parent_nsm':0,'fees':0}, {'status':'unsupported','stage':'configuration'}
