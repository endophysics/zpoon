#!/usr/bin/env python3
"""Bounded component comparisons, distinct from genuine history admission."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess

from nu8_redjubjub_read import info, lines, sapling, sapling_calls, verify, exact
from nu8_redjubjub_run import ROOT, binary, emit, wire
import v7_authorization_reference as v7
import v7_digest_reference as signing
import v7_shielded_reference as shielded
import v7_transparent_cases as transparent
import typed_coin_reference as coins

BRANCH = 0x42e13092


def actor(out, name, cmd, payload, cwd):
    (out/(name+'.stdin')).write_bytes(payload)
    proc = subprocess.run(cmd,cwd=cwd,input=payload,capture_output=True,timeout=240)
    (out/(name+'.stdout')).write_bytes(proc.stdout)
    (out/(name+'.stderr')).write_bytes(proc.stderr)
    exact(proc.returncode,0,name+' actor exited unsuccessfully')
    return proc.stdout


def component_output(out, executable):
    """Two-stage SDK fixture, authentic proof bytes, one V7 binding site.
    No chain or policy admission is attempted for this isolated component.
    """
    with (out/'output-factory').open('wb') as trace, subprocess.Popen([executable],cwd=ROOT,
            stdin=subprocess.PIPE,stdout=subprocess.PIPE) as worker:
        def exchange(request):
            packet = wire(request)
            trace.write(packet)
            trace.flush()
            worker.stdin.write(packet)
            worker.stdin.flush()
            result = worker.stdout.readline()
            trace.write(result)
            trace.flush()
            return json.loads(result)
        def fixture(item):
            raw = transparent.envelope(extra_effects=[(2,0,item['effect'])],extra_auths=[(2,0,item['auth'])])
            raw = raw[:8]+BRANCH.to_bytes(4,'little')+raw[12:]
            source = {'bytes':raw.hex(),'start':'0','limit':str(len(raw))}
            q = {'id':'output-only-zone','job':'1','budget':'2000000','epoch':str(BRANCH),
                 'context':{'height':'604'},'entries':[],
                 'transactions':[{'ordinal':'0','source':source,'selection':None}]}
            return raw,q
        unsigned = exchange({'fixture':'output','messages':[]})
        _,draft = fixture(unsigned)
        p, = v7.inventory(draft,0)
        exact((len(p['bundle']['spends']),len(p['bundle']['outputs']),p['bundle']['balance']),
              (0,2,0),'expected output-only zero public balance')
        signed = exchange({'fixture':'output','messages':[p['bundle']['binding']['message']]})
        raw,q = fixture(signed)
        exact((signed['effect'],signed['balance']),(unsigned['effect'],unsigned['balance']),'proof fixture changed effect')
        p, = v7.inventory(q,0)
        req = {'pool':'sapling','revision':'Sapling','scope':{'case':'v7-binding-only-component','source':raw.hex()},
               'bundle':p['bundle']}
        reply = exchange(req)
        key,calls = sapling_calls(req['bundle'])
        exact(reply,{'request':req,'derived':key,'calls':calls},'binding-only native result')
        exact([(c['role'],c['accepted']) for c in calls],
              [('outputProof',True),('outputProof',True),('binding',True)],'binding-only inventory')
        worker.stdin.close()
        exact(worker.wait(),0,'fixture factory exit')
    source = q['transactions'][0]['source']
    parsed = shielded.observe({**source,'budget':{k:q['budget'] for k in ('perMap','entries','payload','totalPayload','items')}})
    pool, = [pool for pool in parsed['pools'] if pool['status']=='projected']
    record = pool['binding']['info']
    start,end = map(int,record[:2])
    exact(raw[start:end],b'\0','original binding variant-0 metadata')
    changed = raw[:start]+b'\x01'+raw[end:]
    query = coins._digest_request(q,q['transactions'][0],'all',[])
    query['source'] = changed.hex()
    negative = signing.expected(query)
    exact((negative['status'],negative['error']),('error','metadata'),'changed metadata is not authorized by signing')
    emit(out/'output-component.json',{'scope':'component-only','positive':req,'native':reply,
                                      'negativeMetadata':query,'referenceRefusal':negative})
    sig = calls[-1]['args']
    return ['binding-only-v7','binding',sig['key'],sig['message'],sig['signature']]


def compare_sdk(actual, inputs, expected):
    for (name,role,key,msg,sig),(_,truth),line in zip(inputs,expected,actual.decode().splitlines(),strict=True):
        sdk_role = 'redjubjub::SpendAuth' if role == 'spend' else 'redjubjub::Binding'
        status = 'ok' if truth == 'true' else 'invalid'
        canonical = ('verify',[key,msg,sig]) if name != 'malformed-key' else ('try_from',[key])
        op,args = canonical
        exact(line.split('\t'),[name,op,sdk_role,*args,status],name+' SDK operands or verdict')


def site_inputs(v7_bundle, v6_bundle):
    _,rows = sapling_calls(v7_bundle)
    inputs = []
    for row in rows:
        s = row['args']
        if s['kind'] == 'signature':
            role = 'spend' if row['role']=='spendSignature' else 'binding'
            inputs.append(['original-v7-'+role+str(row['index']),role,s['key'],s['message'],s['signature']])
    spend,second,binding = inputs
    changed = deepcopy(spend)
    changed[0] = 'foreign-site-message'
    changed[3] = second[3]
    inputs.append(changed)
    for name,value in [('scalar-at-r',sapling.R),
                       ('scalar-above-r',int.from_bytes(bytes.fromhex(spend[4][64:]),'little')+sapling.R)]:
        inputs.append([name,*spend[1:4],spend[4][:64]+sapling.le32(value)])
    inputs.extend([['wrong-spend-role','binding',*spend[2:]],
                   ['wrong-binding-role','spend',*binding[2:]],
                   ['malformed-R',*spend[1:4],'ff'*32+spend[4][64:]],
                   ['malformed-key','spend','ff'*32,*spend[3:]]])
    _,old = sapling_calls(v6_bundle)
    previous_binding = old[-1]['args']
    cv = [[sapling.point(bytes.fromhex(r['cv'])) for r in v6_bundle[k]] for k in ('spends','outputs')]
    balance = v6_bundle['balance']
    inputs.extend([['wrong-balance-sign','binding',sapling.binding_key(*cv,-balance),
                    previous_binding['message'],previous_binding['signature']],
                   ['missing-output-cv','binding',sapling.binding_key(cv[0],cv[1][:-1],balance),
                    previous_binding['message'],previous_binding['signature']]])
    return inputs


def encode_inputs(values):
    return ('\n'.join('\t'.join(row) for row in values)+'\n').encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('capture','retained','native','factory','output'):
        p.add_argument(key,type=lambda s:Path(s).resolve())
    a = p.parse_args()
    a.output.mkdir()
    frozen = {r['scope']['case']:r for r in lines(a.capture/'cases/issuer-native.requests.jsonl')}
    inputs = site_inputs(frozen['h604-zero']['bundle'],frozen['h603-v6']['bundle'])
    inputs.append(component_output(a.output,a.factory))
    old_labels = {'spend/cofactored','binding/cofactored','original/output-only/binding'}
    mutants = {'mutant/uncofactored/spend/cofactored','mutant/uncofactored/binding/cofactored',
               'mutant/subgroup-only/mixed','mutant/value-base/binding/positive'}
    retained = a.retained/'arithmetic.stdin.raw'
    vectors = [line.split('\t') for line in retained.read_text().splitlines()]
    original_calls = [row for row in vectors if row[0] in old_labels]
    exact({r[0] for r in original_calls},old_labels,'retained cofactor/component prerequisites')
    mutation_calls = [row for row in vectors if row[0] in mutants]
    exact({r[0] for r in mutation_calls},mutants,'retained mutant rules')
    inputs.extend(original_calls)
    expected = [[name, str(verify('spendSignature' if role=='spend' else role,key,msg,sig)).lower()]
                for name,role,key,msg,sig in inputs]
    positives = {r[0] for r in inputs[:3]} | {r[0] for r in original_calls} | {'binding-only-v7'}
    exact({name for name,truth in expected if truth=='true'},positives,'non-separating fixture')
    # Native raw actor invokes the pinned redjubjub SDK per row. Lean's
    # executable specification separately computes all rows, including mutants.
    actual = actor(a.output,'sdk',[a.native],encode_inputs(inputs),ROOT)
    compare_sdk(actual,inputs,expected)
    lean_actor = ROOT/'tools/redjubjub/Arithmetic.lean'
    result = actor(a.output,'lean',['lake','env','lean','--run',lean_actor],encode_inputs(inputs+mutation_calls),ROOT/'lean')
    rows = [r.split('\t') for r in result.decode().splitlines()]
    exact(rows[:len(expected)],expected,'Lean individual decisions')
    for mutant in rows[len(expected):]:
        require_separation = mutant[1] != mutant[2]
        exact(require_separation,True,mutant[0]+' was not separated')
    emit(a.output/'identity.json',{'sdk':binary(a.native),'fixtureActor':binary(a.factory),
        'leanSource':info(lean_actor),'leanToolchain':(ROOT/'lean/lean-toolchain').read_text().strip(),
        'nativeCommand':['@sdk'],'leanCommand':['lake','env','lean','--run','@Arithmetic.lean'],
        'fixtureCommand':['@shielded-native'],'retainedInput':info(retained),
        'scope':'arithmetic and output-only V7 component, not installed state'})
    print(len(expected),'individual SDK/Lean comparisons and',len(mutation_calls),'separating rule mutations')


if __name__ == '__main__':
    main()
