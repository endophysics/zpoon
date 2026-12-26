#!/usr/bin/env python3
"""Read the selected protocol-Sinsemilla feature lanes and controls."""
import argparse
import copy
from pathlib import Path
import subprocess

import nu8_protocol_sinsemilla as acceptance
import nu8_protocol_sinsemilla_selection as selection

GATE = 'nu8-protocol-sinsemilla'
FAMILIES = ('retained-local-compression', 'mixed-site-order-and-role-bases', 'parallel-collectors',
            'cross-activation-local-publication', 'installed-state-and-mmr', 'postconstruction-failure',
            'local-route-bypass', 'request-reply-controls')


def route_controls(lane):
    with (lane / 'stdout.jsonl').open('rb') as f:
        for line in f:
            parsed = acceptance.json.loads(line)
            active = [a for a in parsed['attempts'] if a.get('action') and a.get('redpallas') and a['status'] == 'ok']
            if active:
                observed = active[0]
                break
        else:
            raise ValueError('no jointly reached local Action and RedPallas operation')
    witness = acceptance.selected_trace(observed)
    acceptance.require(witness, 'no unchanged positive trace')
    for mode in ('native','missing'):
        damaged = copy.deepcopy(observed)
        if mode == 'native':
            # Keep all quantities and native-equivalent results unchanged.
            for row in damaged['action']:
                del row['source']
        else:
            damaged['action'] = []
        try:
            acceptance.selected_trace(damaged)
        except ValueError:
            continue
        raise ValueError('compression bypass was not detected: ' + mode)
    return 'native-equivalent replies or unchanged installed state do not stand in for local entry'


def role_input(lane):
    row = acceptance.load(lane / 'readback.json')['mixed']['roles']['redpallas']
    roles = {(r['pool'], r['index']) for r in row if r['version'] == 7 and r['transaction'] == 2}
    expected = {(pool,index) for pool in ('orchard','ironwood') for index in (0,1,None)}
    acceptance.require(roles >= expected, 'no original multi-site V7 binding/spend pair')
    return [r for r in row if (r['pool'],r['index']) in expected and r['version'] == 7 and r['transaction'] == 2]


def controls(lane, worker, out):
    out.mkdir()
    roles = role_input(lane)
    acceptance.save(out / 'roles.json', roles)
    for name,args,stdin in (('component',[],b''), ('roles',['roles'],acceptance.wire(roles))):
        completed = subprocess.run([str(worker.resolve()),*args], input=stdin, capture_output=True, timeout=30)
        (out / (name + '.stdout')).write_bytes(completed.stdout)
        (out / (name + '.stderr')).write_bytes(completed.stderr)
        acceptance.require(completed.returncode == 0 and not completed.stderr, f'{name} control failed')
    acceptance.save(out / 'receipt.json', {'status':'passed',
      'revision':acceptance.load(lane / 'identity.json')['revision'],'worker':acceptance.program(worker),
      'results':{p.name:acceptance.file_info(p) for p in sorted(out.iterdir())},'cases':len(roles)})


def read_controls(lane, path, revision):
    control = acceptance.load(path / 'receipt.json')
    acceptance.exact({p.name:acceptance.file_info(p) for p in sorted(path.iterdir()) if p.name != 'receipt.json'},
                     control['results'],'component observation identities')
    roles = role_input(lane)
    acceptance.exact(acceptance.load(path / 'roles.json'),roles,'role inputs from installed scope')
    acceptance.exact((control['status'],control['revision'],control['cases']),('passed',revision,len(roles)), 'control identity')
    acceptance.exact((path / 'roles.stdout').read_text(), f'Role substitution separated {len(roles)} original invocations\n',
                     'different role-base decision')
    acceptance.require('association, cardinality' in (path / 'component.stdout').read_text() and
                       not (path / 'component.stderr').stat().st_size and not (path / 'roles.stderr').stat().st_size,
                       'component control output or process failure')

def matrix(lanes, branch, controls):
    active = {}
    shared = None
    retained = None
    for folder in lanes:
        acceptance.read(folder)
        identity = acceptance.load(folder / 'identity.json')
        result = acceptance.load(folder / 'readback.json')
        if identity['mode'] == 'retained':
            acceptance.require(retained is None and identity['late'] and 'h602-late' in result,
                               'missing original late-failure lane')
            retained = result
            continue
        acceptance.require(identity['mode'] == 'mixed' and not identity['late'], 'foreign acceptance lane')
        width = identity['width']
        acceptance.require(width not in active, 'duplicate acceptance strategy')
        owner = {k: identity[k] for k in ('revision','worker','programs','inputs','fixtureManifest')}
        if shared is None:
            shared = owner
        acceptance.exact(owner, shared, 'strategy/revision/fixture binding')
        active[width] = (result,folder)
    acceptance.require(retained is not None and set(active) == {None,1,4}, 'missing serial, isolated one or width-four strategy')
    reference = active[None][0]
    for width,(result,_) in active.items():
        acceptance.exact({n: r['state'] for n,r in result.items()},
                         {n: r['state'] for n,r in reference.items()}, f'complete state, width {width}')
        acceptance.exact({n: (r['roles']['redpallas'],r['mmr'],r['rounds']) for n,r in result.items()},
                         {n: (r['roles']['redpallas'],r['mmr'],r['rounds']) for n,r in reference.items()},
                         f'role and tree order, width {width}')
    selection.read(branch)
    branch_identity = acceptance.load(branch / 'identity.json')
    acceptance.exact((shared['revision'],shared['programs']),
                     (branch_identity['revision'],branch_identity['programs']), 'acceptance and publication identities')
    read_controls(active[None][1], controls, shared['revision'])
    return {'gate': GATE,'families': FAMILIES,'strategyWidth': [None,1,4],
            'sourceControls': route_controls(active[None][1]),'scope': 'detached causal readback, not native execution',
            'revision': shared['revision'],'selected': acceptance.load(branch / 'readback.json')['state']}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    subs = ap.add_subparsers(dest='operation',required=True)
    check = subs.add_parser('read')
    check.add_argument('--acceptance', type=Path, action='append', required=True)
    check.add_argument('--selection', type=Path, required=True)
    check.add_argument('--controls', type=Path, required=True)
    live = subs.add_parser('controls')
    live.add_argument('lane',type=Path)
    live.add_argument('worker',type=Path)
    live.add_argument('out',type=Path)
    args = ap.parse_args()
    if args.operation == 'controls':
        controls(args.lane,args.worker,args.out)
    else:
        print(acceptance.json.dumps(matrix(args.acceptance,args.selection,args.controls),sort_keys=True))
