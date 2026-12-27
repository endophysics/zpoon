#!/usr/bin/env python3
"""Challenge the evidence reader on copy-on-write, relocated capture records."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parent))
from nu8_redjubjub_read import exact, lines, load, seal, verify_run, verify_selected


def replace(path,data):
    p = path.with_suffix(path.suffix+'.edited')
    p.write_text(data)
    p.replace(path)


def as_json(o):
    return json.dumps(o,sort_keys=True,separators=(',',':'))+'\n'


def edit_records(path,select,edit):
    data = lines(path)
    record, = (r for r in data if select(r))
    edit(record)
    replace(path,''.join(map(as_json,data)))


def edit_runtime(root,which,edit,mode='serial'):
    path = root/mode/'stdout.jsonl'
    data = lines(path)
    edit(data[which],data)
    replace(path,''.join(map(as_json,data)))


INDEX_MSG = 'capture has unsealed, missing or changed contents'


def verify_index(root):
    exact(load(root/'index.json'),seal(root),INDEX_MSG)


def verification(root):
    verify_index(root)
    return verify_run(root)


def native_reply(folder,request):
    path, = (path for path in (folder/'native').glob('*.request') if load(path)==request)
    return path.with_suffix('.response')


def false_message(root):
    # Repair the scheduled owner, receipt and local observation agreement. A
    # semantic reader must still reject this transcript's foreign digest.
    def corrupt(reply,_):
        at = reply['attempts'][0]
        x = at['redjubjub'][-1]
        x['message'] = '00'*32
        pair, = at['shielded']
        q,p = pair['request'],pair['response']
        path = native_reply(root/'serial',q)
        q['bundle']['binding']['message'] = x['message']
        p['request'] = q
        p['calls'][-1]['args']['message'] = x['message']
        replace(path.with_suffix('.request'),as_json(q))
        replace(path,as_json(p))
    edit_runtime(root,-1,corrupt)


def bad_continuation(root):
    def change(row,_):
        row['observed']['historical']['snapshot'][0]['state']['history']['root'] = '00'*32
    for mode in ('serial','parallel'):
        edit_runtime(root,-1,change,mode)


def omit_authorizations(root, height, pool):
    def edit(row):
        callbacks = row['attempts'][0]['transparent'][pool]
        if pool == 'legacy':
            exact(len(callbacks),2,'H601 must contain both reached legacy authorizations')
            callbacks.clear()
        else:
            pq, = callbacks
            operation, = (r for r in pq['events'] if r['operation']=='verify' and r['accepted'])
            pq['events'].remove(operation)
    edit_records(root/'parallel/stdout.jsonl',lambda r:r['status']=='ok' and r['height']==height,edit)


def swap_selected_operands(root):
    folder = root/'selection'
    def edit(row):
        pair, = row['attempts'][-1]['shielded']
        q,p = pair['request'],pair['response']
        a,b = (c for c in p['calls'] if c['role']=='spendSignature')
        exact((a['index'],b['index']),(0,1),'must mutate distinct SpendAuth call slots')
        exact(a['args']!=b['args'],True,'must swap distinct authorization operands')
        a['args'],b['args'] = b['args'],a['args']
        replace(native_reply(folder,q),as_json(p))
    edit_records(folder/'replies.jsonl',lambda r:r['status']=='published' and r['height']==604,edit)


def history_progress(root):
    edit_records(root/'selection/replies.jsonl',lambda r:r['status']=='rejected',
                 lambda row:row.update(progress=1))


def unrelated_retry(root):
    # Keep both the previous state and the local cryptographic transcript
    # intact, but replace the healthy continuation's actual issued job.
    edit_records(root/'parallel/stdout.jsonl',lambda r:r['status']=='ok' and r['height']==604,
                 lambda row:row['issued'].__setitem__(0,row['issued'][1]))


def challenge(label,verify,altered,cause):
    try:
        verify(altered)
    except ValueError as exc:
        exact(str(exc),cause,label+' missed the intended semantic gate')
        print(f'{label}: rejected ({cause})')
    else:
        raise ValueError(label+' was not detected')


def challenge_selected(root,old,revision,baseline,raws):
    cases = (
        ('omitted-h601-legacy',lambda c:omit_authorizations(c,601,'legacy'),
         'selected legacy authorization callbacks'),
        ('omitted-h602-bonsai',lambda c:omit_authorizations(c,602,'pq'),
         'selected Bonsai authorization callbacks'),
        ('swapped-published-spend-operands',swap_selected_operands,
         'actual native proof rows, keys or signature bits differ'),
        ('disagreement-progress',lambda c:edit_runtime(c,-2,lambda row,_:row.update(progress=1),'parallel'),
         'selected acceptance progress late-disagreement'),
        ('retained-refusal-progress',history_progress,'selected history progress'),
        ('foreign-retry-issuance',unrelated_retry,'selected acceptance retained state identities healthy'),
    )

    def verify(path):
        verify_index(path)
        verify_selected(path,old,revision,raws,baseline)

    verify(root)
    with tempfile.TemporaryDirectory(prefix='nu8-selected-challenge-',dir=root.parent) as tmp:
        for name,mutate,cause in cases:
            altered = Path(tmp)/name
            shutil.copytree(root,altered,copy_function=os.link)
            mutate(altered)
            challenge(name+' fixed',verify,altered,INDEX_MSG)
            replace(altered/'index.json',as_json(seal(altered)))
            challenge(name+' resealed',verify,altered,cause)
            shutil.rmtree(altered)
        # The script interpreter is an independent gate even when the
        # comparison route and the selected route carry the same omission.
        reference = Path(tmp)/'reference'
        altered = Path(tmp)/'selected'
        for original,target in ((old,reference),(root,altered)):
            shutil.copytree(original,target,copy_function=os.link)
            omit_authorizations(target,601,'legacy')
            replace(target/'index.json',as_json(seal(target)))
        def verify_both(path):
            original_raws,original_outcomes = verification(reference)
            verify_index(path)
            verify_selected(path,reference,revision,original_raws,original_outcomes)
        challenge('joint-h601-legacy-omission resealed',verify_both,altered,'H601 original legacy trace')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('capture',type=Path)
    p.add_argument('--selected',nargs=2,metavar=('CAPTURE','REVISION'))
    a = p.parse_args()
    root = a.capture.resolve()
    raws,baseline = verification(root)
    cases = (
        ('fixed-index',False,lambda c: edit_runtime(c,-1,lambda row,_: row.update(reason='altered')),
         'capture has unsealed, missing or changed contents'),
        ('omitted-spend',True,lambda c: edit_runtime(c,-1,lambda row,_: row['attempts'][0]['redjubjub'].pop(0)),
         'skipped, injected, misbound or reordered local signature operation'),
        ('false-site-message',True,false_message,'source-derived Sapling rows or messages differ'),
        ('publication-after-refusal',True,lambda c: edit_runtime(c,-2,lambda row,rs: row.update(observed=rs[-1]['observed'])),
         'refusal changed the complete published child'),
        ('corrupted-continuation',True,bad_continuation,'wrong installed MMR image'),
    )
    with tempfile.TemporaryDirectory(prefix='nu8-redjubjub-challenge-',dir=root.parent) as tmp:
        for name,reseal,mutate,cause in cases:
            altered = Path(tmp)/name
            shutil.copytree(root,altered,copy_function=os.link)
            mutate(altered)
            if reseal:
                replace(altered/'index.json',as_json(seal(altered)))
            challenge(name,verification,altered,cause)
            shutil.rmtree(altered)
    if a.selected:
        selected,revision = a.selected
        challenge_selected(Path(selected).resolve(),root,revision,baseline,raws)


if __name__ == '__main__':
    main()
