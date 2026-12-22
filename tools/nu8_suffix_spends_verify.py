"""Verify native Sapling/Orchard jobs derived from original V5 H603 bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import v5_cases
import v7_block_reference as block
import zip244_reference as zip244


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--block',type=Path,required=True)
    p.add_argument('--provider',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();raw=a.block.read_bytes()
    parsed=block.expected({'id':'h603-shielded','job':1,'sourceHex':raw.hex(),'start':0,'limit':len(raw),
                           'countBudget':100,'budget':2000000,'framingOnly':True})
    occurrence=parsed['occurrences'][1]
    if occurrence['format']!='v5':raise ValueError('H603 spend is not V5')
    tx=bytes.fromhex(occurrence['rawHex']);view=v5_cases.parse_v5(tx,0,len(tx))
    message=zip244.signature_tree(zip244.parse(tx),{'target':'shielded','inputIndex':None,
                        'hashType':None,'previousOutputs':[]})['digest']
    def field(row,key):return row[key]['wireHex']
    def signed(signature):return {'message':message,'signature':signature}
    scope={'case':'h603-original-v5-historical-spends','rawSha256':hashlib.sha256(raw).hexdigest(),
           'ordinal':1,'source':tx.hex(),'start':occurrence['span'][0],'stop':occurrence['span'][1]}
    s=view['sapling'];o=view['orchard']
    sap={'balance':s['valueBalance']['value'],'anchor':s['sharedAnchor']['wireHex'],
         'spends':[{'cv':field(x,'cv'),'nf':field(x,'nullifier'),'rk':field(x,'rk'),
                    'proof':field(x,'proof'),'auth':signed(field(x,'spendAuthSig'))} for x in s['spends']],
         'outputs':[{'cv':field(x,'cv'),'cmu':field(x,'cmu'),'epk':field(x,'ephemeralKey'),
                     'proof':field(x,'proof')} for x in s['outputs']],
         'binding':signed(s['bindingSig']['wireHex'])}
    orchard={'balance':o['valueBalance']['value'],'anchor':o['anchor']['wireHex'],
             'flags':o['flags']['value'],
             'actions':[{'cv':field(x,'cv'),'nf':field(x,'nullifier'),'rk':field(x,'rk'),
                         'cmx':field(x,'cmx'),'epk':field(x,'ephemeralKey'),
                         'auth':signed(field(x,'spendAuthSig'))} for x in o['actions']],
             'proof':o['proof']['wireHex'],'binding':signed(o['bindingSig']['wireHex'])}
    requests=[{'scope':scope,'pool':'sapling','revision':'Sapling','bundle':sap},
              {'scope':scope,'pool':'orchard','revision':'PostNu6_3','bundle':orchard}]
    proc=subprocess.run([str(a.provider)],input=''.join(json.dumps(q,separators=(',',':'))+'\n' for q in requests),
                        text=True,capture_output=True,check=True,timeout=120)
    responses=[json.loads(line) for line in proc.stdout.splitlines()]
    if len(responses)!=len(requests):raise ValueError('native response cardinality')
    for request,response in zip(requests,responses,strict=True):
        if (set(response) != {'request', 'derived', 'calls'} or response['request'] != request
                or not all(c['accepted'] for c in response['calls'])):
            raise ValueError(f'native verification failed: {response}')
    a.output.write_text(json.dumps({'scope':'source-bound-native-component-not-acceptance',
                                    'requests':requests,'responses':responses},indent=2)+'\n')


if __name__=='__main__':main()
