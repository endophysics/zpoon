#!/usr/bin/env python3
"""Read the selected protocol-Sinsemilla feature lanes and controls."""
import argparse
import copy
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import nu8_protocol_sinsemilla as acceptance
import nu8_protocol_sinsemilla_selection as selection
from nu8_reports import LEGACY_FRAME_BYTES, canonical_sha, captured, report_file
from nu8_route_compare import receipt_key
from nu8_route_proxy import packets

GATE = 'nu8-protocol-sinsemilla'
FAMILIES = frozenset(('retained-local-compression', 'mixed-site-order-and-role-bases', 'parallel-collectors',
                     'cross-activation-local-publication', 'installed-state-and-mmr', 'postconstruction-failure',
                     'local-route-bypass', 'request-reply-controls', 'source-premise-controls',
                     'disabled-output-actions', 'sealed-semantic-controls'))
SOURCES = (
    "tools/nu8_protocol_sinsemilla_gate.py", "tools/nu8_protocol_sinsemilla.py",
    "tools/nu8_protocol_sinsemilla_selection.py", "tools/nu8_acceptance_projection.py",
    "tools/nu8_parallel_model.py", "tools/nu8_parallel_schedule.py", "tools/historical_nu63_evidence.py",
    "fixtures/nu8-acceptance/configured-regtest-nu8-history.json",
    "tools/v7_state_tree_reference.py", "tools/redpallas/nu8_route_compare.py",
    "tools/redpallas/nu8_route_proxy.py", "tools/pallas/inventory.py", "tools/pallas/Audit.lean",
    "examples/downstream/NU8ProtocolSinsemilla.lean", "examples/downstream/NU8ProtocolSinsemillaPremises.lean",
    "examples/public/WitnessClient.lean", "lean/Tests/NU8ProtocolSinsemilla.lean",
    "lean/Zcash/Experimental/NU8/Acceptance/ProtocolSinsemillaHistory.lean",
    "lean/Zcash/Runtime/NU8ProtocolSinsemillaProofs.lean", "atlas/source/source.lock.json", "toolchains.lock.toml",
)


def route_controls(lane):
    with (lane / 'stdout.jsonl').open('rb') as f:
        for report in captured(f):
            parsed = report.body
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
            damaged['action'] = [{k: v for k, v in row.items() if k != 'source'} for row in damaged['action']]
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
    # This serial lane was itself fully checked before invoking read_faults.
    # Its first three installed states are the private prefix of the batch.
    with (base / 'stdout.jsonl').open('rb') as serial:
        reports = captured(serial)
        prefix = [next(reports).body['observed'] for _ in range(3)]
    sequence = (('base',('h600','h601','h602'),'ok',None),
                ('messages',('mixed',),'provider',None),
                ('disagreement',('mixed',),'provider','true-to-false'),
                ('foreign',('mixed',),'stale','stale-reply'),
                ('mixed',('mixed',),'ok',None), ('successor',('successor',),'ok',None))
    result = {}
    tree_inputs = acceptance.load(base / 'compressions.json')
    frontier = acceptance.HistoryFrontier(acceptance.HistoryEpoch(3,acceptance.projection.BRANCH))
    with (directory / 'requests.jsonl').open('rb') as qs, (directory / 'stdout.jsonl').open('rb') as rs, \
         acceptance.Trees(transcript=tree_inputs) as oracle:
        reports = captured(rs)
        previous = next(reports).body
        acceptance.active_report(previous)
        session, job, issued = previous['session'], 0, []
        acceptance.exact((previous['status'],previous['generation'],previous['observed'],previous['issued']),
                         ('initialized',0,prefix[0],issued),'native intervention starting predecessor')
        for label,names,status,fault in sequence:
            request = dict(op='switch',generation=previous['generation'],session=session,detach=[],
                           blocks=[frames[key]['frame'] for key in names])
            acceptance.exact(next(qs),acceptance.wire(request),'native intervention original request')
            reply = next(reports).body
            acceptance.active_report(reply)
            acceptance.exact((reply['status'],reply['session'],reply['generation'],reply['progress'],len(reply['attempts'])),
                             (status,request['session'],request['generation']+len(names),
                              len(names) if status == 'ok' else 0,len(names)), 'native intervention outcome')
            relay = packets(directory / 'native' / label)
            keyed = {receipt_key(p['request']):p for p in relay}
            acceptance.exact(len(keyed),len(relay),'duplicate native intervention packet')
            for i,(name,a) in enumerate(zip(names,reply['attempts'],strict=True)):
                job += 1
                generation = request['generation'] + i
                frame = frames[name]['frame']
                raw, at = bytes.fromhex(frame['sourceHex']), frame['receivedAt']
                parent = prefix[i] if label == 'base' else previous['observed']
                physical = [keyed.pop(receipt_key(row['request'])) for row in a['shielded']]
                acceptance.exact([(p['request'],p['delivered']) for p in physical],
                                 [(r['request'],r['response']) for r in a['shielded']], 'native packet reached exact job')
                if status == 'ok':
                    parsed,_,trees,frontier,_ = acceptance.tree_and_cache(
                        oracle,parent,raw,at,a,frontier,session=session,generation=generation,job=job,width=None,
                        exchanges=physical)
                    # In the three-block initial switch, intermediate snapshots
                    # are the same already checked originals in the serial lane.
                    child = prefix[i+1] if i+1 < len(names) else reply['observed']
                    acceptance.projection.check_child(base,parent,child,name,raw,a['height'],frontier.cache(),
                                                     parsed=parsed,child_trees=trees)
                    issued.insert(0,generation)
                    continue
                original = [{'request':p['request'],'response':p['original']} for p in physical]
                reason = {'messages':'shielded concrete correspondence','disagreement':'RedPallas disagreement',
                          'foreign':'shielded association'}[label]
                acceptance.source_authorization(parent,raw,at,a,session=session,generation=generation,
                                                job=job,width=None,original=original,refusal=reason)
                acceptance.exact(reply['reason'],reason,'physical delivery refusal')
                if label == 'messages':
                    acceptance.exact((a['status'],a['reason'],a['stages'][-1],a['redpallas']),
                                     ('provider','shielded concrete correspondence','injected:messages',[]),
                                     'per-site message swap did not reach local correspondence')
                    acceptance.exact(original,a['shielded'],'in-process messages fault did not change native packets')
                else:
                    acceptance.compare_attempt(a,raw,at,generation,physical,enabled=True,expected=status,fault=fault)
            acceptance.require(not keyed,'unexpected native packets outside original jobs')
            acceptance.exact(reply['issued'],issued,'native intervention publication issuance')
            if status != 'ok':
                acceptance.exact(reply['observed'],previous['observed'],'native fault changed published state')
            else:
                acceptance.exact(canonical_sha(reply['observed']),positive[names[-1]]['state'],
                                 'healthy continuation state after provider controls')
            result[label] = {k:reply[k] for k in ('status','generation','height','reason','progress')}
            previous = reply
        acceptance.require(not qs.read(1) and next(reports, None) is None,'surplus native fault observations')
    acceptance.exact(result,acceptance.load(directory / 'readback.json'),'native fault summary')
    return result


def semantic_controls(branch, retained, parallel, base, faults, output):
    """Exercise full detached readers after resealing the same artifact layout."""
    def coherent_authorization_sizes(attempt, position):
        row = attempt['shielded'][position]
        task = next(t for t in attempt['parallel']['tasks'] if t['family']=='shielded' and t['slot']==position)
        task.update(operations=len(row['response']['calls']),requestBytes=len(acceptance.wire(row['request'])),
                    responseBytes=len(acceptance.wire(row['response'])),retainedBytes=len(acceptance.wire(row['response'])))

    def edit_row(case, row, retired):
        if case == 'erase-typed-cut':
            acceptance.require(row['state']['entries'],'absent initial typed entries')
            row['state']['entries'] = []
            return True
        if case == 'losing-rank' and row['status'] == 'published' and row['height'] == 600:
            loser, = [c for c in row['checked'] if c['height']==604]
            row['rank'] = loser['rank']
            return True
        if case == 'historical-phase' and row['status']=='ok' and row['height']==603:
            row['phase'] = 'historical'
            return True
        if case in ('invalid-header','premature-sapling','premature-history'):
            if row['status']=='ok':
                a, = row['attempts']
                retired.update(a)
            if row['status']=='rejected':
                a, = row['attempts']
                if case == 'invalid-header':
                    a['equihash']['valid'] = False
                elif case == 'premature-history':
                    a['history'] = retired['history']
                else:
                    acceptance.require(retired['sapling'],'no prior Sapling evidence')
                    a['sapling'] = retired['sapling']
                return True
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
        if case == 'swap-v7-site-messages' and row['status'] == 'published':
            for a in row['attempts']:
                if a['height'] == 603:
                    position,auth = next((i,r) for i,r in enumerate(a['shielded']) if r['request']['pool']=='orchard')
                    calls = auth['response']['calls'][1:3]
                    local = [r for r in a['redpallas'] if r['pool']=='orchard' and r['role']=='actionSignature']
                    left,right = [c['args']['message'] for c in calls]
                    acceptance.require(left != right,'substitution needs distinct original Action messages')
                    for i,message in enumerate((right,left)):
                        auth['request']['bundle']['actions'][i]['auth']['message'] = message
                        auth['response']['request']['bundle']['actions'][i]['auth']['message'] = message
                        calls[i]['args']['message'] = message
                        local[i]['message'] = message
                    coherent_authorization_sizes(a,position)
                    return True
        if case == 'omit-v6-action-site' and row['status'] == 'blocked':
            a, = [a for a in row['attempts'] if a['height'] == 602]
            position,auth = next((i,r) for i,r in enumerate(a['shielded']) if r['request']['pool']=='ironwood')
            acceptance.exact(auth['response']['calls'][2]['index'],1,'second original V6 Ironwood Action')
            auth['request']['bundle']['actions'].pop(1)
            auth['response']['request']['bundle']['actions'].pop(1)
            auth['response']['calls'].pop(2)
            a['redpallas'] = [r for r in a['redpallas'] if not (r['pool']=='ironwood' and r['index']==1)]
            coherent_authorization_sizes(a,position)
            return True
        if case in ('retired-branch-tree-job','retired-acceptance-tree-job','retired-acceptance-issuance',
                    'retired-branch-header','retired-acceptance-header'):
            for a in row['attempts']:
                if row['status'] in ('blocked','operational') and a['status']=='operational':
                    retired.update(a)
                if retired and a['status']=='ok' and a['height']==retired['height']:
                    acceptance.require(a['generation']>retired['generation'] and a['treeJob']>retired['treeJob'],
                                       'no independently retired tree job')
                    if case in ('retired-branch-header','retired-acceptance-header'):
                        a['equihash'] = retired['equihash']
                    elif case == 'retired-acceptance-issuance':
                        acceptance.exact(row['issued'][0],a['generation'],'issued fresh acceptance generation')
                        row['issued'][0] = retired['generation']
                    else:
                        a.update({k:retired[k] for k in ('treeJob','sapling','action')})
                    return True
        if case in ('foreign-collector-session','omitted-collector-tasks') and row['status']=='ok':
            a, = row['attempts']
            if a['height']==603:
                acceptance.require(a['shielded'] and a['parallel']['tasks'],'no original parallel task obligations')
                if case == 'foreign-collector-session':
                    a['scope']['session'] = a['parallel']['session'] = 0
                    a['resolution']['id'] = f"0:{a['generation']}"
                else:
                    del a['parallel']['tasks'], a['parallel']['stages']
                return True
        if case in ('inflate-contender-work','omit-checked-roster') and row['status']=='published' and len(row['checked'])==195:
            if case == 'inflate-contender-work':
                prior, = [c for c in row['checked'] if c['height']==604]
                acceptance.require(int(prior['work'])<int(row['work']),'no lower-work checked contender')
                prior['work'] = str(int(row['work'])+1)
            else:
                row['checked'] = []
            return True
        if case in ('omit-retry-compression','retry-foreign-tree-job','retry-false-history') and row['status']=='ok':
            for a in row['attempts']:
                if a['height']==603:
                    witness = acceptance.selected_trace(a)
                    acceptance.require(witness and a['generation']==6 and a['treeJob']==7,'no actual completed retry')
                    if case == 'omit-retry-compression':
                        a['action'] = []
                    elif case == 'retry-foreign-tree-job':
                        for op in a['action']:
                            op['request']['job'] = op['replies'][0]['request']['job'] = 4
                    else:
                        a['history']['root'] = '00' * 32
                    return True
        if case == 'erase-retained-issuance' and row['status'] == 'blocked':
            acceptance.require(len(row['issued']) == 96,'control reached issued retained prefix')
            row['issued'] = []
            return True
        if case == 'relabeled-late-refusal' and row['status'] == 'operational':
            row['status'] = 'ok'
            return True
        return False

    def edit_frame(case,dest):
        # The same immutable frame must change in both the source and its exact request.
        originals = acceptance.load(branch / 'originals.json')
        frame = originals['light'][0]
        rows = frame['finalize']['receipts']
        if case == 'historical-foreign-mmr':
            other = originals['heavy'][0]['finalize']['receipts'][-1]['history']['root']
            acceptance.require(other != rows[-1]['history']['root'],'nonseparating fork histories')
            rows[-1]['history']['root'] = other
        elif case == 'historical-missing-mmr':
            rows.pop()
        else:
            receipt, = [r for r in rows if r['job']['kind']==12]
            receipt['ok'] = False
        acceptance.save(dest / 'originals.json',originals)
        with (branch / 'requests.jsonl').open('rb') as qs, (dest / 'requests.jsonl').open('xb') as mutated:
            for line in qs:
                request = acceptance.json.loads(line)
                if request['op']=='check' and request['rank']==1:
                    request['block'] = frame
                    mutated.write(acceptance.wire(request))
                    for line in qs:
                        mutated.write(line)
                    return
                mutated.write(line)
        raise ValueError('missing first historical check')

    frame_cases = ('historical-foreign-mmr','historical-missing-mmr','historical-failed-append')
    trials = (
        ('historical-foreign-mmr',branch,selection.read,'historical source-derived MMR'),
        ('historical-missing-mmr',branch,selection.read,'historical finalize inventory'),
        ('historical-failed-append',branch,selection.read,'historical receipt success'),
        ('retired-branch-header',branch,selection.read,'Equihash request and verdict'),
        ('retired-acceptance-header',retained,acceptance.read,'Equihash request and verdict'),
        ('invalid-header',parallel,acceptance.read,'Equihash request and verdict'),
        ('premature-sapling',parallel,acceptance.read,'preauthorization refusal entered note work'),
        ('premature-history',parallel,acceptance.read,'authorization stage fields'),
        ('erase-typed-cut',branch,selection.read,'initial typed inventory'),
        ('losing-rank',branch,selection.read,'selection command rank and notices'),
        ('historical-phase',parallel,acceptance.read,'active acceptance report'),
        ('historical-pool-substitution',branch,selection.read,'trace request'),
        ('compression-result',branch,selection.read,'trace primitive'),
        ('omit-v6-authorization',branch,selection.read,'complete original shielded receipt inventory'),
        ('erase-retained-issuance',branch,selection.read,'complete chronological published issuance spine'),
        ('relabeled-late-refusal',retained,acceptance.read,'late outer and inner refusal after construction'),
        ('swap-v7-site-messages',branch,selection.read,'shielded scoped request'),
        ('omit-v6-action-site',branch,selection.read,'shielded scoped request'),
        ('retired-branch-tree-job',branch,selection.read,'allocated modern generation and tree job'),
        ('retired-acceptance-tree-job',retained,acceptance.read,'allocated modern generation and tree job'),
        ('retired-acceptance-issuance',retained,acceptance.read,'complete successful issuance and retained ancestry'),
        ('foreign-collector-session',parallel,acceptance.read,'outer checker session'),
        ('omitted-collector-tasks',parallel,acceptance.read,'schedule fields'),
        ('inflate-contender-work',branch,selection.read,'complete checked contender roster'),
        ('omit-checked-roster',branch,selection.read,'complete checked contender roster'),
        ('omit-retry-compression',faults,lambda lane: read_faults(base,lane),'local compression not observed'),
        ('retry-foreign-tree-job',faults,lambda lane: read_faults(base,lane),'trace request'),
        ('retry-false-history',faults,lambda lane: read_faults(base,lane),'local roots in MMR'),
    )
    outcomes = {}
    with TemporaryDirectory(dir=output) as temp:
        for name, lane, reader, error in trials:
            dest = Path(temp) / name
            dest.mkdir()
            replace = ('originals.json','requests.jsonl') if name in frame_cases else ('stdout.jsonl',)
            for p in lane.rglob('*'):
                if p.is_file() and p.relative_to(lane).as_posix() not in ('seal.json',*replace):
                    target = dest / p.relative_to(lane)
                    target.parent.mkdir(parents=True,exist_ok=True)
                    target.symlink_to(p.resolve())
            if name in frame_cases:
                edit_frame(name,dest)
            else:
                edited, retired = False, {}
                # These existing controls mutate a single bounded logical fixture,
                # not the physical capture. The unmutated input was checked above.
                with (dest / 'stdout.jsonl').open('xb') as mutated:
                    for report in report_file(lane / 'stdout.jsonl'):
                        if not edited:
                            acceptance.require(report.logical_bytes < LEGACY_FRAME_BYTES, 'oversize semantic control fixture')
                            with BytesIO() as data:
                                report.copy_logical(data)
                                row = acceptance.json.loads(data.getvalue())
                            if edit_row(name,row,retired):
                                edited = True
                                mutated.write(acceptance.wire(row))
                                continue
                        report.copy_logical(mutated)
                acceptance.require(edited, 'semantic control never reached: ' + name)
            seal = {p.relative_to(dest).as_posix():acceptance.file_info(p) for p in dest.rglob('*') if p.is_file()}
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
    mutations = semantic_controls(branch,retained,active[4][1],active[None][1],faults,output)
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


def source_premise_controls(root, output, lake):
    """Compile real, narrowly changed APIs in isolated Lean roots.

    Only failure of the *unmodified* downstream premise consumer after each
    mutated library module successfully elaborates establishes the regression.
    """
    lean = root / 'lean'
    directory = Path('Zcash/Experimental/NU8/Acceptance')
    proofs = directory / 'ProtocolSinsemillaProofs.lean'
    authorization = directory / 'ProtocolSinsemillaAuthorization.lean'
    client = root / 'examples/downstream/NU8ProtocolSinsemillaPremises.lean'
    source = (lean / proofs).read_text()
    installed = (lean / authorization).read_text()
    library_path = subprocess.check_output([lake,'env','printenv','LEAN_PATH'],cwd=lean,text=True,timeout=10).strip()
    compiler = subprocess.check_output([lake,'env','which','lean'],cwd=lean,text=True,timeout=10).strip()

    def insert(text, old, updated):
        acceptance.exact(text.count(old),1,'premise control source anchor')
        return text.replace(old,updated,1)

    sapling = '  sapling : SaplingTreeStaged.Truthful m.pedersen b.sapling\n'
    hidden = insert(source,sapling,sapling+'  externalAction : NoteTreeStaged.Truthful (meaning m).sinsemilla b.action\n')
    declaration = 'theorem operation_protocol (other : Statement.Primitives) (op : RedPallas.Operation) :'
    role = insert(source,declaration,declaration[:-1] + '\n    (_supplied : Pallas.FixedBaseAgreement (primitives other)) :')
    role = insert(role,'(operation_protocol other op).mp',
                  '(operation_protocol other op (GroupHash.fixedBaseAgreement _)).mp')
    installed_declaration = 'theorem installed_v7 {m q child} (h : Installed m q child) (other : Statement.Primitives) :'
    altered = insert(installed,installed_declaration,installed_declaration[:-1] +
                     '\n    (_supplied : Pallas.FixedBaseAgreement (primitives other)) :')
    result = {}
    for name,modules,diagnostic in (
        ('hidden-provider-field',[(proofs,hidden),(authorization,installed)],'externalAction'),
        ('caller-role-agreement',[(proofs,role),(authorization,installed)],'FixedBaseAgreement'),
        ('installed-v7-role-agreement',[(authorization,altered)],'FixedBaseAgreement'),
    ):
        with TemporaryDirectory(dir=output) as temp:
            temp = Path(temp)
            changed = temp / modules[0][0]
            # Lean selects a search root for the top-level namespace, not
            # independently for every descendant module. Mirror untouched
            # siblings without copying or writing to the original closure.
            compiled = lean / '.lake/build/lib/lean'
            overlay = temp
            for part in directory.parts:
                if overlay != temp:
                    for sibling in compiled.iterdir():
                        if sibling.name != part:
                            (overlay / sibling.name).symlink_to(sibling)
                compiled,overlay = compiled / part,overlay / part
                overlay.mkdir()
            replaced = {module.stem for module,_ in modules}
            for sibling in compiled.iterdir():
                if sibling.name.split('.',1)[0] not in replaced:
                    (overlay / sibling.name).symlink_to(sibling)
            (temp / client.name).write_bytes(client.read_bytes())
            env = dict(os.environ,LEAN_PATH=os.pathsep.join((str(temp),library_path)))
            with (output / (name+'-library.log')).open('xb') as log:
                for module,text in modules:
                    (temp / module).write_text(text)
                    build = subprocess.run([compiler,'--root=.','-o',str(module.with_suffix('.olean')),str(module)],
                                           cwd=temp,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=30)
                    acceptance.require(build.returncode == 0, f'{name}: {module.name} did not elaborate')
            check = subprocess.run([compiler,'--root=.','--json',client.name],
                                   cwd=temp,env=env,capture_output=True,timeout=20)
            (output / (name+'-consumer.log')).write_bytes(check.stdout+check.stderr)
            errors = [m for m in map(acceptance.json.loads,check.stdout.splitlines()) if m.get('severity') == 'error']
            acceptance.require(check.returncode != 0 and not check.stderr and len(errors)==1 and
                              diagnostic in errors[0]['data'], f'{name}: expected the unchanged consumer premise refusal')
            result[name] = {'library':acceptance.file_info(changed),'consumer':acceptance.file_info(client),
                            'diagnostic':errors[0]['data'],'declaringModule':modules[0][0].as_posix()}
    return result


def run(root, output, args):
    from qualification import identity
    summary = matrix(args.acceptance,args.selection,args.controls,args.faults,output)
    lean = root / 'lean'
    lake = os.environ.get('ZPOON_LAKE','lake')
    client = root / 'examples/downstream/NU8ProtocolSinsemilla.lean'
    premise = client.with_name('NU8ProtocolSinsemillaPremises.lean')
    checks = (
        ('source-client', [lake,'env','lean',str(client)]),
        ('source-premises', [lake,'env','lean',str(premise)]),
        ('source-public-witness', [lake,'env','lean','../examples/public/WitnessClient.lean']),
        ('source-audit', [lake,'env',sys.executable,'-B','../tools/pallas/inventory.py',
                          '--nu8-protocol-sinsemilla',str(output / 'audit')]),
    )
    for name,argv in checks:
        with (output / (name+'.log')).open('xb') as log:
            result = subprocess.run(argv,cwd=lean,stdout=log,stderr=subprocess.STDOUT,timeout=60)
        acceptance.require(result.returncode == 0, f'{name} failed')
    summary['sourceClient'] = acceptance.file_info(client)
    summary['premiseClient'] = acceptance.file_info(premise)
    summary['sourcePremiseControls'] = source_premise_controls(root,output,lake)
    families = summary['familyCounts']
    families['source-premise-controls'] = len(summary['sourcePremiseControls'])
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
