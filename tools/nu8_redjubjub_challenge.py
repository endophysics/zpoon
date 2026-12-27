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
from nu8_redjubjub_read import exact, lines, load, seal, verify_run


def replace(path,data):
    p = path.with_suffix(path.suffix+'.edited')
    p.write_text(data)
    p.replace(path)


def as_json(o):
    return json.dumps(o,sort_keys=True,separators=(',',':'))+'\n'


def edit_runtime(root,which,edit,mode='serial'):
    path = root/mode/'stdout.jsonl'
    data = lines(path)
    edit(data[which],data)
    replace(path,''.join(map(as_json,data)))


def verification(root):
    exact(load(root/'index.json'),seal(root),'capture has unsealed, missing or changed contents')
    verify_run(root)


def false_message(root):
    # Repair the scheduled owner, receipt and local observation agreement. A
    # semantic reader must still reject this transcript's foreign digest.
    def corrupt(reply,_):
        at = reply['attempts'][0]
        x = at['redjubjub'][-1]
        x['message'] = '00'*32
        pair, = at['shielded']
        q,p = pair['request'],pair['response']
        q['bundle']['binding']['message'] = x['message']
        p['request'] = q
        p['calls'][-1]['args']['message'] = x['message']
        native = root/'serial/native'
        owner = q['scope']['owner']
        key = (owner['session'],owner['generation'],owner['jobIndex'])
        for path in native.glob('*.request'):
            h = load(path).get('scope',{}).get('owner')
            if h is not None and (h['session'],h['generation'],h['jobIndex']) == key:
                replace(path,as_json(q))
                replace(path.with_suffix('.response'),as_json(p))
                return
        raise ValueError('missing observer record to challenge')
    edit_runtime(root,-1,corrupt)


def bad_continuation(root):
    def change(row,_):
        row['observed']['historical']['snapshot'][0]['state']['history']['root'] = '00'*32
    for mode in ('serial','parallel'):
        edit_runtime(root,-1,change,mode)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('capture',type=Path)
    a = p.parse_args()
    root = a.capture.resolve()
    verification(root)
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
            try:
                verification(altered)
            except ValueError as exc:
                exact(str(exc),cause,name+' missed the intended semantic gate')
                print(f'{name}: rejected ({cause})')
            else:
                raise ValueError(name+' was not detected')
            shutil.rmtree(altered)


if __name__ == '__main__':
    main()
