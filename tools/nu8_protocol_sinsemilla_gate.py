#!/usr/bin/env python3
"""Read the selected protocol-Sinsemilla feature lanes and controls."""
import argparse
import copy
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import nu8_protocol_sinsemilla as acceptance
import nu8_protocol_sinsemilla_selection as selection
from nu8_route_proxy import packets

GATE = 'nu8-protocol-sinsemilla'
FAMILIES = frozenset(('retained-local-compression', 'mixed-site-order-and-role-bases', 'parallel-collectors',
                     'cross-activation-local-publication', 'installed-state-and-mmr', 'postconstruction-failure',
                     'local-route-bypass', 'request-reply-controls', 'source-premise-controls',
                     'disabled-output-actions', 'sealed-semantic-controls'))
SOURCES = (
    "tools/nu8_protocol_sinsemilla_gate.py", "tools/nu8_protocol_sinsemilla.py",
    "tools/nu8_protocol_sinsemilla_selection.py", "tools/nu8_acceptance_projection.py",
    "tools/v7_state_tree_reference.py", "tools/redpallas/nu8_route_compare.py",
    "tools/redpallas/nu8_route_proxy.py", "tools/pallas/inventory.py", "tools/pallas/Audit.lean",
    "examples/downstream/NU8ProtocolSinsemilla.lean", "lean/Tests/NU8ProtocolSinsemilla.lean",
    "lean/Zcash/Experimental/NU8/Acceptance/ProtocolSinsemillaHistory.lean",
    "lean/Zcash/Runtime/NU8ProtocolSinsemillaProofs.lean", "atlas/source/source.lock.json", "toolchains.lock.toml",
)
TARGETS = ("nu8_acceptance", "nu8_selection", "+Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaAuthorization",
           "+Zcash.Experimental.NU8.Acceptance.ProtocolSinsemillaProgress", "+Zcash.Runtime.NU8ProtocolSinsemillaProofs")
LANES = (
    ('acceptance','N-mixed-serial'), ('acceptance','N-mixed-1'), ('acceptance','N-mixed-4'),
    ('acceptance','N-retained-late'), ('acceptance','N-disabled'),
    ('selection','N-cross'), ('controls','N-controls'), ('faults','N-faults'),
)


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

def read_faults(base, directory):
    """Reconsume actual transport interventions, including the healthy continuation."""
    acceptance.exact({p.relative_to(directory).as_posix(): acceptance.file_info(p) for p in directory.rglob('*')
                      if p.is_file() and p != directory / 'seal.json'},
                     acceptance.load(directory / 'seal.json'), 'physical native packet identity')
    identity = acceptance.load(directory / 'identity.json')
    owner = acceptance.load(base / 'identity.json')
    acceptance.exact((identity['originalCampaign'],identity['revision'],identity['programs']),
                     (acceptance.file_info(base / 'seal.json'),owner['revision'],owner['programs']), 'fault lane ownership')
    positive = acceptance.load(base / 'readback.json')
    frames = acceptance.load(base / 'cases.json')
    sequence = (('base',('h600','h601','h602'),'ok',None),
                ('messages',('mixed',),'provider',None),
                ('disagreement',('mixed',),'provider','true-to-false'),
                ('foreign',('mixed',),'stale','stale-reply'),
                ('mixed',('mixed',),'ok',None), ('successor',('successor',),'ok',None))
    result = {}
    with (directory / 'requests.jsonl').open('rb') as qs, (directory / 'stdout.jsonl').open('rb') as rs:
        previous = acceptance.json.loads(next(rs))
        for label,names,status,fault in sequence:
            request = dict(op='switch',generation=previous['generation'],session=previous['session'],detach=[],
                           blocks=[frames[key]['frame'] for key in names])
            acceptance.exact(next(qs),acceptance.wire(request),'native intervention original request')
            reply = acceptance.json.loads(next(rs))
            acceptance.exact((reply['status'],reply['session'],reply['generation'],reply['progress'],len(reply['attempts'])),
                             (status,request['session'],request['generation']+len(names),
                              len(names) if status == 'ok' else 0,len(names)), 'native intervention outcome')
            if status != 'ok':
                a, = reply['attempts']
                raw = bytes.fromhex(frames['mixed']['frame']['sourceHex'])
                acceptance.source_inventory(acceptance.projection._parsed(raw),a)
                acceptance.require(not a['action'], 'provider fault entered note work')
                if fault is None:
                    acceptance.require('injected:messages' in a['stages'] and
                        a.get('reason') == 'shielded concrete correspondence' and not a['redpallas'],
                        'per-site message swap did not reach local correspondence')
                else:
                    acceptance.compare_attempt(a,raw,frames['mixed']['frame']['receivedAt'],request['generation'],
                        packets(directory / 'native' / label),enabled=True,expected=status,fault=fault)
                acceptance.exact((reply['observed'],reply['issued']),(previous['observed'],previous['issued']),
                                 'native fault changed published state or issued prefix')
            else:
                acceptance.exact(sha256(acceptance.wire(reply['observed'])).hexdigest(),positive[names[-1]]['state'],
                                 'healthy continuation state after provider controls')
            result[label] = {k:reply[k] for k in ('status','generation','height','reason','progress')}
            previous = reply
        acceptance.require(not qs.read(1) and not rs.read(1),'surplus native fault observations')
    acceptance.exact(result,acceptance.load(directory / 'readback.json'),'native fault summary')
    return result


def semantic_controls(branch, retained, output):
    """Exercise full detached readers after resealing the same artifact layout."""
    def edit_row(case, row):
        if case in ('historical-pool-substitution','compression-result'):
            for attempt in row['attempts']:
                if attempt['height'] == 506:
                    op = attempt['action'][32]
                    acceptance.exact(op['request']['pool'],'orchard','control reached retained parent round')
                    if case == 'historical-pool-substitution':
                        op['request']['pool'] = op['replies'][0]['request']['pool'] = 'ironwood'
                    else:
                        value = op['replies'][0]['result']
                        op['replies'][0]['result'] = ('00' if value[:2] != '00' else '01') + value[2:]
                    return True
        if case == 'omit-v6-authorization' and row['status'] == 'published':
            for attempt in row['attempts']:
                if attempt['height'] == 602:
                    acceptance.require(attempt['shielded'] and len(attempt['redpallas']) == 3,
                                       'control reached authorized V6 bundle')
                    attempt['shielded'] = []
                    attempt['redpallas'] = []
                    return True
        if case == 'erase-retained-issuance' and row['status'] == 'blocked':
            acceptance.require(len(row['issued']) == 96,'control reached issued retained prefix')
            row['issued'] = []
            return True
        if case == 'relabeled-late-refusal' and row['status'] == 'operational':
            row['status'] = 'ok'
            return True
        return False

    trials = (
        ('historical-pool-substitution',branch,selection.read,'trace request'),
        ('compression-result',branch,selection.read,'trace primitive'),
        ('omit-v6-authorization',branch,selection.read,'complete original shielded receipt inventory'),
        ('erase-retained-issuance',branch,selection.read,'complete chronological published issuance spine'),
        ('relabeled-late-refusal',retained,acceptance.read,'late outer and inner refusal after construction'),
    )
    outcomes = {}
    with TemporaryDirectory(dir=output) as temp:
        for name, lane, reader, error in trials:
            dest = Path(temp) / name
            dest.mkdir()
            for p in lane.iterdir():
                if p.name not in ('seal.json','stdout.jsonl'):
                    (dest / p.name).symlink_to(p.resolve())
            edited = False
            with (lane / 'stdout.jsonl').open('rb') as before, (dest / 'stdout.jsonl').open('xb') as mutated:
                for line in before:
                    if not edited:
                        row = acceptance.json.loads(line)
                        if edit_row(name,row):
                            edited = True
                            line = acceptance.wire(row)
                    mutated.write(line)
            acceptance.require(edited, 'semantic control never reached: ' + name)
            seal = {p.name:acceptance.file_info(p) for p in dest.iterdir()}
            acceptance.save(dest / 'seal.json',seal)
            try:
                reader(dest)
            except ValueError as exc:
                acceptance.require(error in str(exc), f'{name} failed for an unrelated reason: {exc}')
                outcomes[name] = {'input':acceptance.file_info(lane / 'seal.json')['sha256'],
                                  'mutant':acceptance.file_info(dest / 'seal.json')['sha256'],
                                  'error':str(exc)}
            else:
                raise ValueError(f'{name} did not reject resealed tampering')
    return outcomes


def matrix(lanes, branch, controls, faults, output):
    active = {}
    shared = None
    retained = None
    disabled = None
    for folder in lanes:
        acceptance.read(folder)
        identity = acceptance.load(folder / 'identity.json')
        result = acceptance.load(folder / 'readback.json')
        if identity['mode'] == 'retained':
            acceptance.require(retained is None and identity['late'] and 'h602-late' in result,
                               'missing original late-failure lane')
            retained = folder
            continue
        if identity['mode'] == 'disabled':
            acceptance.require(disabled is None and not identity['late'] and identity['width'] == 4 and
                               set(acceptance.DISABLED) <= result.keys(), 'missing genuine disabled-output continuation')
            disabled = folder
            continue
        acceptance.require(identity['mode'] == 'mixed' and not identity['late'], 'foreign acceptance lane')
        width = identity['width']
        acceptance.require(width not in active, 'duplicate acceptance strategy')
        owner = {k: identity[k] for k in ('revision','worker','programs','inputs','fixtureManifest')}
        if shared is None:
            shared = owner
        acceptance.exact(owner, shared, 'strategy/revision/fixture binding')
        active[width] = (result,folder)
    acceptance.require(retained is not None and disabled is not None and set(active) == {None,1,4},
                       'missing serial, isolated one, width-four, late or disabled-output lane')
    for folder in (retained,disabled):
        identity = acceptance.load(folder / 'identity.json')
        acceptance.exact((identity['revision'],identity['programs']),(shared['revision'],shared['programs']),
                         'retained and disabled acceptance identities')
    acceptance.exact(acceptance.load(disabled / 'identity.json')['worker'],shared['worker'],
                     'disabled-output lane used a different acceptance executable')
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
    fault_observations = read_faults(active[None][1],faults)
    mutations = semantic_controls(branch,retained,output)
    selected = acceptance.load(branch / 'readback.json')
    disabled_results = acceptance.load(disabled / 'readback.json')
    return {'gate': GATE,'runtimeRevision':shared['revision'],'strategyWidth':[None,1,4],
            'scope':'detached causal readback, not fresh native execution',
            'routeControls':route_controls(active[None][1]),'faults':fault_observations,
            'semanticControls':mutations,'selection':selected,
            'disabledOutput':{n:{k:disabled_results[n][k] for k in ('state','mmr','leaves','rounds')}
                              for n in acceptance.DISABLED},
            'familyCounts': {
                'retained-local-compression': len(acceptance.load(retained / 'readback.json')),
                'mixed-site-order-and-role-bases': len(role_input(active[None][1])),
                'parallel-collectors': len(active), 'cross-activation-local-publication': len(selected['heights']),
                'installed-state-and-mmr':len(reference), 'postconstruction-failure':2,
                'local-route-bypass':2,'request-reply-controls':len(fault_observations)-3,
                'disabled-output-actions':disabled_results[acceptance.DISABLED[0]]['leaves']['orchard'],
                'sealed-semantic-controls':len(mutations)}}


def arguments(parser):
    parser.add_argument('--acceptance', type=Path, action='append', required=True)
    for name in ('selection','controls','faults'):
        parser.add_argument('--'+name, type=Path, required=True)


def run(root, output, args):
    from qualification import identity
    summary = matrix(args.acceptance,args.selection,args.controls,args.faults,output)
    lean = root / 'lean'
    lake = os.environ.get('ZPOON_LAKE','lake')
    client = root / 'examples/downstream/NU8ProtocolSinsemilla.lean'
    checks = (
        ('source-client', [lake,'env','lean',str(client)]),
        ('source-audit', [lake,'env',sys.executable,'-B','../tools/pallas/inventory.py',
                          '--nu8-protocol-sinsemilla',str(output / 'audit')]),
    )
    for name,argv in checks:
        with (output / (name+'.log')).open('xb') as log:
            result = subprocess.run(argv,cwd=lean,stdout=log,stderr=subprocess.STDOUT,timeout=60)
        acceptance.require(result.returncode == 0, f'{name} failed')
    summary['sourceClient'] = acceptance.file_info(client)
    families = summary['familyCounts']
    families['source-premise-controls'] = len(checks)
    acceptance.exact(frozenset(families),FAMILIES,'complete experimental gate families')
    acceptance.save(output / 'observation.json',summary)
    cases = [{'case':family,'family':family,'executions':count} for family,count in sorted(families.items())]
    return families,cases,[identity(p) for p in sorted(output.rglob('*')) if p.is_file()]


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    subs = ap.add_subparsers(dest='operation',required=True)
    check = subs.add_parser('read')
    arguments(check)
    check.add_argument('--scratch', type=Path, required=True)
    live = subs.add_parser('controls')
    live.add_argument('lane',type=Path)
    live.add_argument('worker',type=Path)
    live.add_argument('out',type=Path)
    args = ap.parse_args()
    if args.operation == 'controls':
        controls(args.lane,args.worker,args.out)
    else:
        print(acceptance.json.dumps(matrix(args.acceptance,args.selection,args.controls,args.faults,args.scratch),sort_keys=True))
