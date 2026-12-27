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
from nu8_redjubjub_read import (exact, frozen_issuer, info, lines, load, seal, verify_collected,
                               verify_components, verify_run, verify_selected, verify_transplant)


GATE = 'nu8-redjubjub-transcripts'
FAMILIES = frozenset(('original-acceptance-and-publication','selected-attempt-and-packet-association',
                      'source-bound-individual-components','live-corrected-ordinal-transplant',
                      'fresh-serial-parallel-and-selection-collectors','sealed-omission-and-substitution'))
SOURCES = tuple(f'tools/nu8_redjubjub_{name}.py' for name in ('read','run','components','select','challenge'))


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
        target, = (a for a in row['attempts'] if a['generation']==611)
        pair, = target['shielded']
        q,p = pair['request'],pair['response']
        a,b = (c for c in p['calls'] if c['role']=='spendSignature')
        exact((a['index'],b['index'],a['accepted'],b['accepted']),(0,1,True,True),
              'must substitute at distinct positive SpendAuth slots')
        exact(all(a['args'][k]!=b['args'][k] for k in ('key','message','signature')),True,
              'must substitute distinct key, message and signature')
        a['args'] = b['args']  # Keep role, owner and corrected ordinal; repair the trace and packet.
        replace(native_reply(folder,q),as_json(p))
    edit_records(folder/'replies.jsonl',lambda r:r['status']=='published' and r['height']==604,edit)


def omit_selected_refusal_job(root):
    folder = root/'selection'
    def edit(row):
        attempt, = row['attempts']
        target, = attempt['shielded']
        response = native_reply(folder,target['request'])
        for suffix in ('.request','.response','.stderr'):
            response.with_suffix(suffix).unlink()
        attempt['shielded'].clear()
        attempt['parallel']['tasks'] = [t for t in attempt['parallel']['tasks'] if t['family']!='shielded']
    edit_records(folder/'replies.jsonl',lambda r:r['status']=='rejected',edit)


def relabel_scalar(root, target, donor, *, sdk=True, lean=True):
    def altered(data, operand):
        rows = [r.split('\t') for r in data.splitlines()]
        a, = (r for r in rows if r[0]==target)
        b, = (r for r in rows if r[0]==donor)
        exact(a[operand][0:64],b[operand][0:64],'scalar cases must retain the same R')
        exact(a[operand]!=b[operand],True,'scalar operands must be distinct')
        a[operand] = b[operand]
        return '\n'.join('\t'.join(r) for r in rows)+'\n'

    if lean:
        path = root/'lean.stdin'
        replace(path,altered(path.read_text(),4))
    if sdk:
        for name,operand in (('sdk.stdin',4),('sdk.stdout',5)):
            path = root/name
            replace(path,altered(path.read_text(),operand))


def omit_live_transplant_proof(root):
    folder = root/'parallel'
    def edit(row):
        attempt, = row['attempts']
        live, = attempt['shielded']
        reply = native_reply(folder,live['request'])
        pristine = load(reply)
        changed = live['response']
        exact(changed['calls'][0]!=pristine['calls'][0],True,'transplant has not changed the proof')
        changed['calls'][0] = pristine['calls'][0]
        replace(reply.with_suffix('.transmitted'),as_json(changed))
    edit_records(folder/'stdout.jsonl',
                 lambda r:r['status']=='provider' and r['reason']=='shielded: RedJubjub association',edit)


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
        return {'label':label,'outcome':'rejected','reason':cause}
    raise ValueError(label+' was not detected')


def challenge_copies(root, tmp, verify, cases):
    for name,mutate,cause in cases:
        altered = Path(tmp)/name
        shutil.copytree(root,altered,copy_function=os.link)
        mutate(altered)
        yield challenge(name+' fixed',verify,altered,INDEX_MSG)
        replace(altered/'index.json',as_json(seal(altered)))
        yield challenge(name+' resealed',verify,altered,cause)
        shutil.rmtree(altered)


def edit_installed(root, change):
    # H601 is followed immediately by a successful child in both captures.
    # The original capture also compares the serial and parallel state images.
    for lane in ('parallel','serial'):
        path = root/lane/'stdout.jsonl'
        if path.is_file():
            edit_records(path,lambda r:r['status']=='ok' and r['height']==601,
                         lambda r:change(r['observed']))


def undercharge(root):
    edit_records(root/'parallel/stdout.jsonl',lambda r:r['status']=='ok' and r['height']==602,
                 lambda r:r['attempts'][0]['charges'].update(pq=0,dynamic=0,total=0))


def change_balance(state):
    state['historical']['snapshot'][0]['state']['saplingValueBalance'] += 1


def change_reserve(state):
    historical = state['historical']
    snapshot = historical['snapshot'][0]
    snapshot['state']['nsmValueBalance'] += 1
    snapshot['storedNsmValueBalance'] = historical['nsmRaw'] = snapshot['state']['nsmValueBalance']


def change_coin(state):
    coin = next(c for c in state['entries'] if c['created']==601)
    coin['payload']['value'] += 1


def change_published_append(root):
    edit_records(root/'selection/replies.jsonl',lambda r:r['status']=='published' and r['height']==604,
                 lambda r:r['attempts'][-1]['history'].update(root='00'*32))


def challenge_selected(root,old,revision,baseline,raws):
    cases = (
        ('omitted-h601-legacy',lambda c:omit_authorizations(c,601,'legacy'),
         'selected legacy authorization callbacks'),
        ('omitted-h602-bonsai',lambda c:omit_authorizations(c,602,'pq'),
         'selected Bonsai authorization callbacks'),
        ('omitted-selected-native-directory',lambda c:shutil.rmtree(c/'selection/native'),
         'missing native packet directory'),
        ('rebased-published-spend-operands',swap_selected_operands,
         'actual native proof rows, keys or signature bits differ'),
        ('omitted-selected-terminal-attempt-job',omit_selected_refusal_job,
         'selected reached shielded receipt count'),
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
        yield from challenge_copies(root,tmp,verify,cases)
        # Mutate both sides identically so reference equality cannot detect
        # the fault. The resealed control must reach the independent check.
        paired = (
            ('joint-h601-legacy-omission',lambda c:omit_authorizations(c,601,'legacy'),'H601 original legacy trace'),
            ('joint-h602-undercharge',undercharge,'H602 original signature charges'),
            ('joint-h601-balance',lambda c:edit_installed(c,change_balance),
             'installed balances differ from the resolved transition'),
            ('joint-h601-fdldf-type',lambda c:edit_installed(c,lambda s:s.update(fdldf=str(s['fdldf']))),
             'installed balances differ from the resolved transition'),
            ('joint-h601-reserve',lambda c:edit_installed(c,change_reserve),
             'installed reserve differs from the resolved transition'),
            ('joint-h601-raw-reserve',lambda c:edit_installed(c,lambda s:s['historical'].update(nsmRaw=0)),
             'installed reserve differs from the resolved transition'),
            ('joint-h601-coin',lambda c:edit_installed(c,change_coin),
             'installed coin image differs from the resolved transition'),
            ('joint-h604-published-append',change_published_append,'installed MMR differs from the reached append'),
        )
        reference = Path(tmp)/'reference'
        altered = Path(tmp)/'selected'
        def verify_both(path):
            verify_index(path)
            original_raws,original_outcomes = verification(reference)
            verify_selected(path,reference,revision,original_raws,original_outcomes)

        for name,mutate,cause in paired:
            for original,target in ((old,reference),(root,altered)):
                shutil.copytree(original,target,copy_function=os.link)
                mutate(target)
            yield challenge(name+' fixed',verify_both,altered,INDEX_MSG)
            for target in (reference,altered):
                replace(target/'index.json',as_json(seal(target)))
            yield challenge(name+' resealed',verify_both,altered,cause)
            shutil.rmtree(reference)
            shutil.rmtree(altered)


def challenge_original(root):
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
            yield challenge(name,verification,altered,cause)
            shutil.rmtree(altered)


def challenge_components(root, raws, frozen):
    def verify(path):
        verify_index(path)
        verify_components(path,raws,frozen)
    cases = (
        ('scalar-at-r-relabeled-with-above-r',lambda c:relabel_scalar(c,'scalar-at-r','scalar-above-r'),
         'Lean component operands differ from the originals'),
        ('scalar-above-r-relabeled-with-at-r-sdk-only',
         lambda c:relabel_scalar(c,'scalar-above-r','scalar-at-r',lean=False),
         'SDK component operands differ from the originals'),
    )
    verify(root)
    with tempfile.TemporaryDirectory(prefix='nu8-component-challenge-',dir=root.parent) as tmp:
        yield from challenge_copies(root,tmp,verify,cases)


def challenge_transplant(root, selected, raws, baseline):
    def verify(path):
        verify_index(path)
        verify_transplant(path,selected,raws,baseline)
    cases = (('omitted-live-donor-proof',omit_live_transplant_proof,
              'corrected-ordinal transplant did not preserve the owner and move both donor calls'),)
    verify(root)
    with tempfile.TemporaryDirectory(prefix='nu8-transplant-challenge-',dir=root.parent) as tmp:
        yield from challenge_copies(root,tmp,verify,cases)


def component_arguments(p):
    for name in ('capture','components','transplant','collected'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--selected',nargs=2,metavar=('CAPTURE','REVISION'),required=True)
    p.set_defaults(run_component=run_component)


def run_component(_root, _out, args):
    capture,components,transplant,collected = (getattr(args,n).resolve() for n in
                                              ('capture','components','transplant','collected'))
    selected,revision = args.selected
    selected = Path(selected).resolve()
    raws,baseline = verification(capture)
    frozen = frozen_issuer(capture/'cases')
    cases = list(challenge_original(capture))
    cases.extend(challenge_selected(selected,capture,revision,baseline,raws))
    cases.extend(challenge_components(components,raws,frozen))
    cases.extend(challenge_transplant(transplant,selected,raws,baseline))
    verify_index(collected)
    verify_collected(collected,selected,raws,baseline)
    counts = {'original-acceptance-and-publication':1,'selected-attempt-and-packet-association':1,
              'source-bound-individual-components':1,'live-corrected-ordinal-transplant':1,
              'fresh-serial-parallel-and-selection-collectors':1,'sealed-omission-and-substitution':len(cases)}
    exact(set(counts),set(FAMILIES),'RedJubjub qualification family roster')
    cases.extend({'label':f,'outcome':'verified'} for f in counts if f!='sealed-omission-and-substitution')
    artifacts = [{'role':name,**info(path/'index.json')} for name,path in (
        ('genuine',capture),('selected',selected),('components',components),('transplant',transplant),
        ('collected',collected))]
    return counts,cases,artifacts


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('capture',type=Path)
    p.add_argument('--selected',nargs=2,metavar=('CAPTURE','REVISION'))
    p.add_argument('--components',type=Path)
    p.add_argument('--transplant',type=Path)
    a = p.parse_args()
    if a.transplant and not a.selected:
        p.error('--transplant requires --selected')
    root = a.capture.resolve()
    raws,baseline = verification(root)
    for _ in challenge_original(root):
        pass
    if a.selected:
        selected,revision = a.selected
        selected = Path(selected).resolve()
        for _ in challenge_selected(selected,root,revision,baseline,raws):
            pass
    if a.components:
        for _ in challenge_components(a.components.resolve(),raws,frozen_issuer(root/'cases')):
            pass
    if a.transplant:
        for _ in challenge_transplant(a.transplant.resolve(),selected,raws,baseline):
            pass


if __name__ == '__main__':
    main()
