"""Native-compared Sapling/Orchard trees for alternate V7 historical spends."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import historical_note_tree_reference as orchard_native
import v5_cases
import v6_reference
import v7_block_reference as block
import v7_shielded_reference as v7
import v7_state_tree_reference as tree


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--parent',type=Path,required=True)
    p.add_argument('--blocks',type=Path,nargs='+',required=True)
    p.add_argument('--provider',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args()
    parent=json.loads(a.parent.read_bytes())['state']
    state=parent['snapshot'][0]['state']
    pools={name:{'root':bytes.fromhex(state[name+'Root'])[::-1].hex(),
                 'frontier':state[name+'Frontier'],'count':state[name+'LeafCount']}
           for name in ('sapling','orchard')}
    seen={name:{x[0] for x in parent['maps'][name+'Nullifiers']} for name in pools}
    anchors={name:{x[0] for x in parent['maps'][name+'Anchors']} for name in pools}
    outputs={name:[] for name in pools};tip=state['tip']
    with tree.Trees(a.provider) as provider:
        for path in a.blocks:
            raw=path.read_bytes()
            obs=block.expected({'id':str(path),'job':1,'sourceHex':raw.hex(),'start':0,'limit':len(raw),
                                'budget':2000000,'countBudget':100,'framingOnly':True})
            if obs['status']!='ok':raise ValueError(obs)
            header=bytes.fromhex(obs['headerRawHex'])
            if header[4:36][::-1].hex()!=tip:raise ValueError('foreign parent')
            tip=hashlib.sha256(hashlib.sha256(header).digest()).digest()[::-1].hex()
            events={name:{'leaves':[],'nullifiers':[],'occurrences':[]} for name in pools}
            for occurrence in obs['occurrences']:
                tx=bytes.fromhex(occurrence['rawHex']); fmt=occurrence['format']
                if fmt in ('v5','v6'):
                    parsed=(v5_cases.parse_v5 if fmt=='v5' else v6_reference.parse_v6)(tx,0,len(tx))
                    s=parsed['sapling']; o=parsed['orchard']
                    pairs=[('sapling',s['sharedAnchor'],s['spends'],s['outputs'],'cmu'),
                           ('orchard',o['anchor'],o['actions'],o['actions'],'cmx')]
                    for name,anchor,spends,outs,commitment in pairs:
                        if not spends and not outs:continue
                        info=events[name]
                        if spends:
                            display=bytes.fromhex(anchor['wireHex'])[::-1].hex()
                            if display not in anchors[name]:raise ValueError(name+' foreign anchor')
                        else:display=None
                        for item in spends:
                            nf=item['nullifier']['wireHex'];display_nf=bytes.fromhex(nf)[::-1].hex()
                            if display_nf in seen[name]:raise ValueError(name+' reused nullifier')
                            seen[name].add(display_nf);info['nullifiers'].append(nf)
                        info['leaves'].extend(item[commitment]['wireHex'] for item in outs)
                        info['occurrences'].append({'ordinal':occurrence['ordinal'],'anchor':display,
                                                    'spends':len(spends),'commitments':len(outs)})
                elif fmt=='v7':
                    budget=dict.fromkeys(('perMap','entries','payload','totalPayload','items'),'2000000')
                    parsed=v7.observe({'bytes':tx.hex(),'start':'0','limit':str(len(tx)),'budget':budget})
                    for name, item in zip(('sapling', 'orchard'), parsed['pools'][:2], strict=True):
                        if item['status'] == 'absent':
                            continue
                        if item['status'] != 'projected':
                            raise ValueError(name + ' unsupported shielded bundle')
                        info = events[name]
                        spends = item['spends'] if name == 'sapling' else item['actions']
                        outs = item['outputs'] if name == 'sapling' else item['actions']
                        display = bytes.fromhex(item['anchor'][2])[::-1].hex() if spends else None
                        if spends and display not in anchors[name]:
                            raise ValueError(name + ' foreign anchor')
                        for row in spends:
                            nf = row[1][1][2]
                            display_nf = bytes.fromhex(nf)[::-1].hex()
                            if display_nf in seen[name]:
                                raise ValueError(name + ' reused nullifier')
                            seen[name].add(display_nf)
                            info['nullifiers'].append(nf)
                        info['leaves'].extend(row[1][1 if name == 'sapling' else 3][2] for row in outs)
                        info['occurrences'].append({'ordinal': occurrence['ordinal'], 'anchor': display,
                                                    'spends': len(spends), 'commitments': len(outs)})
                else:raise ValueError('unexpected format')
            for name in pools:
                before=dict(pools[name]); info=events[name]
                pools[name]=provider.append(name,before,info['leaves'])
                if name=='orchard':
                    reference=orchard_native.observe_native(a.provider,{'parentFrontier':before['frontier'],
                                                                          'leaves':info['leaves'],'compareTree':True})
                else:
                    result=subprocess.run([str(a.provider),'--observe-sapling-tree'],
                        input=json.dumps({'parentFrontier':before['frontier'],'leaves':info['leaves']}),
                        text=True,capture_output=True,check=True,timeout=60)
                    reference=json.loads(result.stdout)
                child=pools[name]
                if (reference['count'],reference['frontier'],reference['root']) != (
                        child['count'],child['frontier'],bytes.fromhex(child['root'])[::-1].hex()):
                    raise ValueError(name+' native whole-tree mismatch')
                anchors[name].add(bytes.fromhex(child['root'])[::-1].hex())
                outputs[name].append({'file':str(path),'sha256':hashlib.sha256(raw).hexdigest(),
                    'headerHash':tip,'parent':before,'child':child,'displayRoot':bytes.fromhex(child['root'])[::-1].hex(),
                    'commitmentsWire':info['leaves'],'nullifiersWire':info['nullifiers'],
                    'freshAgainstRetainedParentAndEarlierBlocks':True,'occurrences':info['occurrences'],
                    'nativeWholeTree':reference})
        transcript=provider.export()
    a.output.mkdir(parents=True,exist_ok=True)
    for name in pools:
        (a.output/f'h603-v7-{name}.json').write_text(json.dumps({
            'scope':'candidate tree and nullifier observation, not block acceptance',
            'blocks':outputs[name], 'compressionCalls':[x for x in transcript
                if x['primitive']==('sapling' if name=='sapling' else 'sinsemilla')]},indent=2)+'\n')


if __name__=='__main__':main()
