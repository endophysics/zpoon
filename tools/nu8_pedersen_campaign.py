#!/usr/bin/env python3
"""Capture the same signed NU8 originals with frozen production workers."""
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys

from nu8_redjubjub_run import binary, check, emit, frame, info, wire


# The failed replacement must reach its second edge after successfully
# building the first. The retry consumes the same V6 block with a fresh owner.
ACCEPT = (
    ('h600', ('h600',), 0, 'ok'), ('h601', ('h601',), 0, 'ok'), ('h602', ('h602',), 0, 'ok'),
    ('h603-v7', ('h603-v7',), 0, 'ok'), ('replace-v5', ('h603',), 1, 'ok'),
    ('late-failure', ('h603-v6','h604-swapped'), 1, 'rejected'),
    ('replace-v6', ('h603-v6',), 1, 'ok'), ('late-disagreement', ('h604-zero',), 0, 'provider'),
    ('healthy', ('h604-zero',), 0, 'ok'),
)
LANES = ('native', 'serial', 'parallel', 'selection')
PIN = '7dfb9b9c47d251aa96cd2bcc42d1b996aea4d9e70ddd04a263c95d78741c59c2'
NATIVE_SPY = '''#!/bin/sh
if [ "$1" = --sapling-tree-lines ]; then printf '%s\\n' "$1" >> "$NU8_PEDERSEN_SPAWNS"; fi
exec "$NU8_PEDERSEN_NATIVE" "$@"
'''


def acceptance(init, send, raw, folder):
    check((init['status'], init['height']), ('initialized',599), 'retained acceptance initial cut')
    last = init
    for name, blocks, detach, status in ACCEPT:
        emit(folder / 'fault.json', {'mode':'binding','slot':0} if name == 'late-disagreement' else {})
        last = send(name, dict(op='switch', session=last['session'], generation=last['generation'],
                               detach=last['issued'][:detach], blocks=[raw[b] for b in blocks]), status)


def selection(init, send, raw, historical):
    check((init['status'],init['height']), ('checked',598), 'selection initial historical cut')
    last = init
    rank = {'root':0}

    def call(label, op, expected, observe=False, **fields):
        nonlocal last
        last = send(label, dict(op=op, owner=last['owner'], observe=observe, **fields), expected)
        return last

    def admit(name, parent, expected='checked'):
        block = historical if name == 'h599' else raw[name]
        notice = historical['request'] if name == 'h599' else block
        if name == 'h599':
            notice = dict(sourceHex=notice['sourceHex'],receivedAt=historical['receivedAt'])
        rank[name] = call('receive-'+name, 'receive', 'pending', parent=rank[parent], notice=notice)['rank']
        call('check-'+name, 'check', expected, rank=rank[name], block=block, budget=1)

    def publish(name, count):
        plan = call('plan-'+name, 'plan', 'checked', True)
        answer = call('publish-'+name, 'publish', 'published', True, ticket=plan['ticket']['owner'], budget=1024)
        check((answer['rank'],answer['progress']), (rank[name],count), 'fresh greatest-work publication')

    call('settle', 'policy', 'checked', limits=dict(anchor=dict(height=598,block=init['tip']),retainedFrom=598,maxUndo=None))
    for child,parent in (('h599','root'),('h600','h599'),('h601','h600'),('h602','h601'),('h603-v7','h602')):
        admit(child,parent)
    publish('h603-v7',5)
    admit('h603','h602')
    admit('h603-v6','h602')
    admit('h604-swapped','h603-v6','rejected')
    admit('h604-zero','h603-v6')
    publish('h604-zero',2)
    call('detach-h602', 'detach', 'checked', True, rank=rank['h602'])
    publish('h604-zero',2)


def capture(frozen, providers, originals, out):
    src = frozen / 'src'
    replay = originals / 'replay-inputs'
    raw_files = {name:originals/'genuine/cases'/(name+'.raw') for name in sorted({b for _,bs,_,_ in ACCEPT for b in bs})}
    programs = {key:providers/f'providers/target-{n}/release'/exe for key,n,exe in (
        ('sha',1,'sha256-batch'), ('blake',1,'blake2b256-batch'), ('native',2,'historical-canopy-reference'),
        ('pq',3,'bonsai-native'), ('shielded',4,'shielded-native'))}
    programs |= {key:frozen/'bin'/key for key in ('nu8_acceptance','nu8_selection')}
    ids = {key:binary(p) for key,p in programs.items()}
    paths = dict(initialize=replay/'initialize.jsonl', advance=replay/'advance.jsonl',
                 profile=src/'profiles/configured-regtest-nu7.json', proxy=src/'tools/nu8_redjubjub_run.py')
    check(info(paths['profile']),info(replay/'configured-regtest-nu7.json'),'replay profile')
    lock = src/'crates/bonsai-native/Cargo.lock'
    check(info(lock),info(replay/'bonsai-Cargo.lock'),'Bonsai lock')
    out.mkdir()
    (out/'inputs').mkdir()
    for p in raw_files.values():
        shutil.copyfile(p, out/'inputs'/p.name)
    historical_frames = out/'inputs/through598.jsonl'
    with paths['advance'].open('rb') as full, historical_frames.open('wb') as prefix:
        prefix.writelines(islice(full,598))
        historical = json.loads(next(full))['blocks'][0]
        check(full.read(),b'','unexpected historical suffix')
    emit(out/'inputs/h599.json',historical)
    spy = out/'native-spy'
    spy.write_text(NATIVE_SPY)
    spy.chmod(0o755)
    emit(out/'producer.json', dict(revision=(frozen/'source-revision').read_text().strip(), programs=ids,
        transfer=PIN, driver=info(Path(__file__)), proxy=info(paths['proxy']), spy=info(spy),
        source={k:info(paths[k]) for k in ('initialize','advance','profile')}, lock=info(lock),
        sources={name:info(p) for name,p in raw_files.items()}, historical=info(out/'inputs/h599.json'),
        prefix598=info(historical_frames)))
    raw = {name:frame(p.read_bytes()) for name,p in raw_files.items()}

    def lane(name):
        folder = out/name
        folder.mkdir()
        (folder/'native').mkdir()
        (folder/'sapling-processes').touch()
        emit(folder/'fault.json',{})
        select = name == 'selection'
        worker = 'nu8_selection' if select else 'nu8_acceptance'
        opts = ['--parallel','2'] if name in ('parallel','selection') else []
        opts += ['--local-sinsemilla','--local-redpallas','--local-redjubjub']
        if name != 'native':
            opts.append('--local-pedersen')
        opts += ['--local-bonsai','--legacy-h600']
        roles = ['@'+worker,*opts,'@profile','@initialize','@advance','@sha','@blake','@spy','@pq',
                 ids['pq']['sha256'],info(lock)['sha256'],'@proxy',*(['598'] if select else [])]
        args = programs | paths | {'spy':spy}
        if select:
            args['advance'] = historical_frames
        env = os.environ | dict(NU8_RED_JUBJUB_CAPTURE=str(folder), NU8_RED_JUBJUB_NATIVE=str(programs['shielded']),
            NU8_PEDERSEN_NATIVE=str(programs['native']), NU8_PEDERSEN_SPAWNS=str(folder/'sapling-processes'))
        emit(folder/'command.json',roles)
        with (folder/'stderr').open('wb') as err, (folder/'stdout.jsonl').open('wb') as recv, \
             (folder/'requests.jsonl').open('wb') as sent, (folder/'steps.jsonl').open('wb') as steps, \
             sp.Popen([args[r[1:]] if r.startswith('@') else r for r in roles], cwd=src, env=env,
                      stdin=sp.PIPE,stdout=sp.PIPE,stderr=err) as child:
            def read():
                line = child.stdout.readline()
                if not line.endswith(b'\n'):
                    raise ValueError(f'{name}: worker stopped; see {folder}/stderr')
                recv.write(line)
                recv.flush()
                return json.loads(line)

            def send(label, command, status):
                data = wire(command)
                sent.write(data)
                steps.write(wire(dict(label=label,status=status)))
                child.stdin.write(data)
                child.stdin.flush()
                reply = read()
                print(name,label,reply['status'],reply['height'], flush=True)
                check(reply['status'],status,name+': '+label)
                return reply

            try:
                init = read()
                (selection(init,send,raw,historical) if select else acceptance(init,send,raw,folder))
                child.stdin.close()
                check(child.stdout.read(),b'','extraneous response')
                check(child.wait(),0,name+' exit')
            finally:
                if child.returncode is None:
                    child.kill()
        for k,p in programs.items():
            check(binary(p),ids[k],k+' producer changed')

    with ThreadPoolExecutor(max_workers=2) as group:
        for _ in group.map(lane,LANES):
            pass


if __name__ == '__main__':
    op, *args = sys.argv[1:]
    check(op,'capture','command')
    capture(*(Path(arg).resolve() for arg in args))
