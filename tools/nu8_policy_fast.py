"""Read the selected historical fast campaign using trusted consumer code only."""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import tempfile

import catalog
import historical_adversarial as adversarial
import historical_cases as cases
import historical_genesis_mutants as genesis
import historical_mutation as mutation
from historical_evidence_controls import reject_case_inventory_changes
from integrity import read_contract
from observations import canonical_hash
from qualification import parse_unittest_count, require
from v7_digest_json import encoded, equal, load

BASE = '<campaign>/experiments/'


def _executable(record, path):
    require(isinstance(record, dict) and set(record) == {'path','bytes','sha256'} and
            record['path'] == path and type(record['bytes']) is int and record['bytes'] > 0 and
            isinstance(record['sha256'], str) and re.fullmatch('[0-9a-f]{64}',record['sha256']),
            'invalid executable identity: '+path)


def _commands(directory, plan, rows, prefix='', op=None):
    """Use only planned paths. A command record cannot select a file to read."""
    expected = plan['commands'][prefix]
    require(isinstance(rows,list) and [r['label'] for r in rows] == list(expected),
            'wrong ordered prerequisites: '+prefix)
    limits = plan['limits']
    formal = None
    for row,(label,argv) in zip(rows,expected.items(),strict=True):
        name = prefix+label
        build = label.startswith('build-')
        reject = op is not None and op.proof_rejection is not None and label == 'build-'+op.proof
        seconds = limits.build_seconds if build or label.startswith('genesis-') else limits.case_seconds
        require(set(row) == {'label','command','exitCode','timedOut','timeoutSeconds','maxProcesses',
                             'maxResidentBytes','resourceScope','sampledProcesses','sampledResidentBytes',
                             'stdout','stderr'} and row['command'] == argv, 'wrong fast command: '+name)
        require(type(row['exitCode']) is int and row['exitCode'] == int(reject) and row['timedOut'] is False
                and row['timeoutSeconds'] == seconds and row['maxProcesses'] == 48
                and row['maxResidentBytes'] == limits.memory_mib * 1024**2, 'invalid command result: '+name)
        if row['resourceScope'] == 'sampled-Linux-child-tree':
            require(all(type(row['sampled'+key]) is int and 0 <= row['sampled'+key] <= row['max'+key]
                        for key in ('Processes','ResidentBytes')), 'exceeded process limit: '+name)
        else:
            require(row['resourceScope'] == 'not-measured-on-this-platform' and
                    row['sampledProcesses'] is None and row['sampledResidentBytes'] is None,
                    'invalid resource scope: '+name)
        logs = []
        for stream in ('stdout','stderr'):
            relative = name+'.'+stream+'.log'
            data = (directory/relative).read_bytes()
            require(equal(row[stream],dict(path=BASE+relative,bytes=len(data),sha256=sha256(data).hexdigest())),
                    'wrong fast stream: '+relative)
            if build or label.endswith('_controls.py'):
                logs.append(data.decode('utf-8',errors='replace'))
        if reject:
            formal = adversarial.proof_failure(op,''.join(logs),row['exitCode'],row['timedOut'])
        elif build:
            transcript = ''.join(logs)
            require('Build completed successfully' in transcript and not re.search('^error:',transcript,re.M),
                    'missing successful build: '+name)
        elif label.endswith('_controls.py'):
            transcript = ''.join(logs)
            parse_unittest_count(transcript,label)
            require(re.search(r'^OK(?: |$)',transcript,re.M), 'missing positive control result: '+name)
    return formal


def identity(path, label):
    data = path.read_bytes()
    return dict(path=label, bytes=len(data), sha256=sha256(data).hexdigest())


def plan(root, contract, tools):
    limits, seed, _ = adversarial.settings(root, 'fast')
    # Full catalog validation runs at issuance. A cold reader has the sealed
    # requirements and source model, not an entire checkout of every provision.
    sealed = read_contract(root/'requirements/current-contract.json')
    require(sealed['digest'] == contract, 'wrong fast campaign contract')
    model = load(root/'requirements/model.json')
    def campaigns(source):
        return [s.get('neutral_campaign') for s in source['scenarios']
                if s['id'] == catalog.ADVERSARIAL_SCENARIO]
    plans = campaigns(sealed['requirements'])
    require(len(plans) == 1 and isinstance(plans[0],dict) and equal(plans,campaigns(model)),
            'fast campaign inventory differs from the selected contract')
    requirements = plans[0]
    selected = cases.select_cases(seed=seed, generated=0)
    obligations = {case['obligation'] for case in selected.values()}
    for source in (model, sealed['requirements']):
        ids = {row['id'] for group in ('rules','obligations','operations') for row in source[group]}
        require(obligations <= ids, 'unknown fast campaign obligations')
    available = {op.name:op for op in adversarial.operators()}
    names = requirements['fast_operators']
    require(len(names) == len(set(names)) and all(n in available for n in names), 'invalid operator selection')
    ops = {n:available[n] for n in names}
    groups = {op.probe for op in ops.values() if op.probe not in adversarial.PROOF_PROBES} | {'neutral'}
    proofs = {op.proof for op in ops.values() if op.proof_rejection is not None}
    if ops.keys() & adversarial.GENESIS_OMISSIONS.keys():
        proofs.add(adversarial.GENESIS_KERNEL)
    proofs.add('Zcash.Validation.Historical.CompletionProofs')
    profile = identity(root/'profiles'/adversarial.CLAIM_PROFILE, '<source>/profiles/'+adversarial.CLAIM_PROFILE)
    lake = tools['lake']['path']
    python = tools['python']['path']
    for role, path in (('lake',lake),('python',python)):
        require(isinstance(path,str) and path and '\x00' not in path, 'invalid tool selection')
        _executable(tools[role],path)

    def build(target):
        return {'build-'+target:[lake,'--no-cache','--fail-fast','--no-ansi','build',target]}

    def invocation(group, prefix='', case='all'):
        binary = prefix+adversarial.TARGETS[group]
        capsule = None
        if group == 'neutral':
            capsule = dict(profile=profile,input={'path':BASE+'inputs/'+case+'.json'})
        return adversarial._argv(Path('<source>'),Path(BASE+binary),group,capsule)

    setup = {t:[python,'-B','<source>/tests/'+t] for t in ('observation_controls.py','adversarial_controls.py')}
    for target in sorted(proofs):
        setup.update(build(target))
    for group in sorted(groups):
        setup.update(build(adversarial.TARGETS[group]))
        setup['baseline-'+group] = invocation(group,'baseline-')
    witnesses = sorted({op.witness for op in ops.values() if op.probe == 'neutral'})
    for witness in witnesses:
        setup['baseline-case-'+witness] = invocation('neutral','baseline-',witness)
    for group in sorted(groups):
        setup['post-campaign-'+group] = invocation(group,'baseline-')
    commands = {'':setup}
    scripts = []
    for op in ops.values():
        prefix = op.name+'/'
        steps = commands[prefix] = {}
        is_genesis = op.name in adversarial.GENESIS_OMISSIONS
        if is_genesis:
            label = genesis._label(False)
            scripts.append(prefix+label+'.lean')
            steps[label] = [lake,'env','lean',BASE+scripts[-1]]
        if not op.proof_only:
            steps.update(build(adversarial.TARGETS[op.probe]))
        if op.proof:
            steps.update(build(op.proof))
        if is_genesis:
            steps.update(build(adversarial.GENESIS_KERNEL))
            label = genesis._label(True)
            scripts.append(prefix+label+'.lean')
            steps[label] = [lake,'env','lean',BASE+scripts[-1]]
        if not op.proof_only:
            steps['mutant'] = invocation(op.probe,prefix,op.witness)
    streams = [prefix+label+'.'+channel+'.log' for prefix,steps in commands.items()
               for label in steps for channel in ('stdout','stderr')]
    require(len(set(streams)) == len(streams), 'duplicate selected fast stream')
    programs = {argv[0].removeprefix(BASE) for steps in commands.values() for label,argv in steps.items()
                if label.startswith('baseline-') or label == 'mutant'}
    fixed = [identity(p,'<source>/'+p.relative_to(root).as_posix())
             for p in adversarial.frozen_sources(root,include_cases=True)]
    active = {k:v for k,v in selected.items() if v['level']=='component'}
    def freeze(name, data):
        fixed.append(dict(path=BASE+'inputs/'+name+'.json',bytes=len(data),sha256=sha256(data).hexdigest()))
    freeze('expectations',(json.dumps(selected,indent=2,sort_keys=True)+'\n').encode())
    freeze('all',encoded([cases.case_input(c) for c in active.values()]))
    for witness in witnesses:
        freeze(witness,encoded([cases.case_input(active[witness])]))
    return dict(seed=seed, requirements=requirements, selected=selected, ops=ops, groups=groups,
                commands=commands, streams=streams, scripts=scripts, programs=programs, profile=profile,
                tools=tools, limits=limits, lean=mutation.lean_inventory(root/'lean'), fixed=fixed, proofs=sorted(proofs))


def _frozen(plan, setup, received, programs):
    fixed = plan['fixed'] + [setup['build-'+proof]['stdout'] for proof in plan['proofs']]
    for group in sorted(plan['groups']):
        executable = programs['baseline-'+adversarial.TARGETS[group]]
        fixed.extend((executable,setup['baseline-'+group]['stdout']))
    fixed.extend(item['stdout'] for label,item in setup.items() if label.startswith('baseline-case-'))
    require(equal(fixed,received), 'inconsistent frozen input or proof inventory')


def _edits(root, op, original, row):
    changed = {}
    for edit in op.edits:
        if edit.path not in changed:
            changed[edit.path] = (root/'lean'/edit.path).read_text()
        changed[edit.path] = mutation.apply_edit(changed[edit.path], edit)
    updates = {k:sha256(v.encode()).hexdigest() for k,v in changed.items()}
    require(row['baselineLeanSha256'] == canonical_hash(original) and
            row['mutantLeanSha256'] == canonical_hash(original | updates) and
            row['changes'] == [dict(path='lean/'+k,before=original[k],after=updates[k]) for k in sorted(updates)],
            'wrong edited sources: '+op.name)


def _genesis_controls(directory, row):
    """Relocate exactly the witnessed files for the maintained genesis consumer."""
    relocated = deepcopy(row)
    for role, changed in (('baseline',False),('mutant',True)):
        witness = relocated['genesis'][role]
        command = witness['compilation']
        position = relocated['commands'].index(command)
        prefix = row['id']+'/'+genesis._label(changed)
        require(command['command'][-1] == witness['script']['path'], 'foreign genesis command')
        for record,suffix in ((witness['script'],'.lean'),(command['stdout'],'.stdout.log'),
                              (command['stderr'],'.stderr.log')):
            require(record['path'] == BASE+prefix+suffix, 'foreign genesis artifact')
            record['path'] = str(directory/(prefix+suffix))
        command['command'][-1] = witness['script']['path']
        relocated['commands'][position] = command
    genesis.require_genesis_comparison(relocated)
    controls = adversarial._reject_genesis_countermodel_omissions([relocated])
    for control in controls:
        control['input'] = row['genesis']['mutant']['compilation']['stdout']
    return controls


def validate(root, fast, info, plan, directory, programs):
    require(fast['schemaVersion'] == 2 and fast['contractSha256'] == info['contractDigest'] and
            fast['sourceSha256'] == info['sourceSha256'] and fast['status'] == 'passed' and 'failure' not in fast and
            fast['tier'] == 'fast' and fast['selection'] == 'complete', 'foreign or incomplete fast tier')
    ops, seed, selected = plan['ops'], plan['seed'], plan['selected']
    require(fast['seed'] == seed and type(fast['generatedCasesPerFamily']) is int and
            fast['generatedCasesPerFamily'] == 0 and fast['nativeScope'] == [] and
            fast['selectedOperators'] == list(ops), 'wrong fast selection')
    planned = cases.planned_inventory(selected)
    require(equal(fast['plannedCases'],planned), 'fast plan differs from selected source')
    observations = fast['cases']
    fields = {'id','decoded','observed','inputSha256','decodedInputSha256','expectedSha256',
              'observedSha256','expectationOrigin','domain','observationLevel','obligation','generator'}
    require(set(observations) == {'executed','modelOnly'} and
            all(isinstance(r,dict) and set(r)==fields for r in observations['executed']),
            'wrong case inventory schema')
    cases.require_completed(plan['requirements'],planned,observations,seed=seed,generated=0)
    active = {k:v for k,v in selected.items() if v['level'] == 'component'}
    require(equal(observations['modelOnly'],[v for v in selected.values() if v['level']=='model-only']),
            'model-only dispositions differ')
    require(set(programs) == plan['programs'], 'wrong issued executable selection')
    for name in plan['programs']:
        _executable(programs[name],BASE+name)
    _commands(directory,plan,fast['setup'])
    setup = {r['label']:r for r in fast['setup']}

    def observed(item, prefix=''):
        return load(directory/(prefix+item['label']+'.stdout.log'))

    _frozen(plan,setup,fast['frozen'],programs)
    baselines = {g:observed(setup['baseline-'+g]) for g in plan['groups']}
    for group, before in baselines.items():
        require(equal(before,observed(setup['post-campaign-'+group])), 'changed post-campaign baseline')
    profile = plan['profile']
    executed = cases.received(baselines['neutral'],active,profile)
    require(equal(observations['executed'],list(executed.values())), 'case order, identity or outcome differs')
    for key, record in executed.items():
        cases.compare(record,active[key])

    rows = fast['experiments']
    require([r['id'] for r in rows] == list(ops), 'experiment inventory differs')
    countermodels = []
    for row in rows:
        op = ops[row['id']]
        is_genesis = op.name in adversarial.GENESIS_OMISSIONS
        fields = {'baseline','baselineLeanSha256','case','changes','class','commands','domain',
                  'elapsedSeconds','expectedWrong','fileAndDeclaration','id','mutantLeanSha256',
                  'obligation','observationLevel','outcome','patch'}
        fields.update({'formal'} if op.proof_only else {'mutantExecutable','observed'})
        if op.proof and not op.proof_rejection:
            fields.add('checkedChangedClaims')
        if is_genesis:
            fields.add('genesis')
        require(set(row)==fields, 'wrong operator record schema: '+op.name)
        require(row['domain'] == op.domain and row['class'] == op.experiment and
                row['case'] == op.witness and row['observationLevel'] ==
                ('formal-claim' if op.proof_only else 'component') and
                row['fileAndDeclaration'] == [[e.path, e.declaration] for e in op.edits] and
                equal(row['expectedWrong'],op.wrong) and row['outcome'] == op.required_outcome and row['patch'],
                'operator schema or disposition differs: ' + op.name)
        _edits(root,op,plan['lean'],row)
        commands = row['commands']
        formal = _commands(directory,plan,commands,op.name+'/',op)
        capsule = None
        if op.probe in adversarial.PROOF_PROBES:
            scope = {'source':'source-only','execution':'execution-only','wire':'coupled-wire-source-execution'}
            baseline = dict(scope=scope[op.probe],checkedProof=setup['build-'+op.proof]['stdout'],
                            obligation=op.source_obligation)
        else:
            before = baselines[op.probe]
            if op.probe == 'neutral':
                before = observed(setup['baseline-case-'+op.witness])
                capsule = dict(profile=profile,cases={op.witness:active[op.witness]})
            _, baseline = adversarial._witness(before,op,baseline=True,capsule=capsule)
            if capsule is not None:
                require(equal(baseline,executed[op.witness]), 'changed one-case baseline')
        obligation = baseline.get('obligation') or op.obligation
        if obligation is None:
            obligation = {'pool':'operation:accounting:historical-checked-pool-prefix',
                          'policy':'operation:accounting:nu6-exact-claim'}[op.probe]
        require(equal(row['baseline'],baseline) and row['obligation']==obligation, 'foreign baseline: '+op.name)
        if formal is not None:
            if op.name in adversarial.INDEPENDENT_RULE_PROOFS:
                path = Path('lean',*op.proof.split('.')).with_suffix('.lean')
                formal['witness'] = identity(root/path,'<source>/'+str(path))
            require(equal(row['formal'],formal), 'proof summary differs from transcript: '+op.name)
        if is_genesis:
            countermodels.extend(_genesis_controls(directory,row))
        if not op.proof_only:
            raw = observed(commands[-1],op.name+'/')
            value, changed = adversarial._witness(raw,op,baseline=False,capsule=capsule)
            program = op.name+'/'+adversarial.TARGETS[op.probe]
            _executable(row['mutantExecutable'],BASE+program)
            require(equal(row['mutantExecutable'],programs[program]), 'foreign mutant executable: '+op.name)
            require(row.get('checkedChangedClaims') == op.proof and
                    equal(row['observed'],changed) and not equal(changed,baseline) and
                    adversarial._matches_wrong(value,op.wrong), 'missing targeted behavioral kill: '+op.name)
            for key in ('inputSha256','decodedInput','fees','semanticInput'):
                if key in baseline:
                    require(equal(changed[key],baseline[key]), 'changed mutant input: '+op.name)
    require(equal(fast['auditedDispositions'],[adversarial.COINBASE_PREFIX_DISPOSITION]), 'changed audited disposition')
    controls = reject_case_inventory_changes(plan['requirements'],planned,observations,seed=seed,generated=0,
                                              evidence=directory/'baseline-neutral.stdout.log')
    for control in controls:
        control['input'] = setup['baseline-neutral']['stdout']
    controls.extend(countermodels)
    require(equal(fast['evidenceControls'],controls), 'wrong required evidence controls')
    coverage = {}
    for row in [*observations['executed'],*rows]:
        counts = coverage.setdefault(row['obligation'],Counter())
        counts['component-case' if 'class' not in row else row['class']+'/'+row['outcome']] += 1
    require(equal(coverage,fast['coverageByObligation']), 'inconsistent reported coverage')
    return dict(fastCases=len(active), fastExperiments=len(rows), fastControls=len(controls),
                dispositions=dict(Counter(r['outcome'] for r in rows)))


def controls(directory, identifiers, reader):
    """Run the public reader on isolated copies, including rehashed wrong diagnostics."""
    def truncate(f):
        del f['cases']['executed'][1:]
        del f['experiments'][1:]
    def duplicate(f):
        for rows in (f['cases']['executed'], f['experiments']):
            rows[:] = [rows[0]] * len(rows)
    def unknown(f):
        f['cases']['executed'] = [dict(id='unknown',outcome='failed')]
        f['experiments'] = [dict(id='unknown',outcome='survived')]
    def drop_positive(f):
        name = next(r['id'] for r in f['plannedCases'] if r['role']=='positive')
        rows = f['cases']['executed']
        rows.remove(next(r for r in rows if r['id']==name))
    def survivor(f):
        row = next(r for r in f['experiments'] if r['outcome']=='behavioral-kill')
        row['observed'] = row['baseline']
    trials = {
        'truncated':truncate, 'duplicated':duplicate, 'unknown-failed':unknown,
        'same-cardinality-substitution':lambda f:f['cases']['executed'][0].update(id='unknown'),
        'dropped-positive':drop_positive, 'omitted-operator':lambda f:f['experiments'].pop(),
        'wrong-source':lambda f:f.update(sourceSha256='0'*64),
        'wrong-contract':lambda f:f.update(contractSha256='0'*64),
        'changed-disposition':lambda f:f['auditedDispositions'][0].update(outcome='behavioral-kill'),
        'inconsistent-plan':lambda f:f['plannedCases'].pop(),
        'failed-prerequisite':lambda f:f['setup'][0].update(exitCode=1),
        'survivor':survivor,
        'missing-evidence-control':lambda f:f['evidenceControls'].pop(),
        'changed-formal-outcome':lambda f:next(r['formal'] for r in f['experiments'] if 'formal' in r).update(outcome='survived'),
        'dropped-operator-build':lambda f:f['experiments'][0]['commands'].pop(0),
    }

    def proof(f, name='upgrade-select-previous-height'):
        row = next(r for r in f['experiments'] if r['id'] == name)
        return next(c for c in row['commands'] if c['exitCode'] == 1)

    def mutants(f):
        return [r for r in f['experiments'] if 'mutantExecutable' in r]

    def empty(f):
        for row in f['experiments']:
            for command in row['commands']:
                if command['exitCode'] == 1:
                    for channel in ('stdout','stderr'):
                        command[channel].update(bytes=0,sha256=sha256(b'').hexdigest())

    def missing(f):
        for channel in ('stdout','stderr'):
            item = proof(f)[channel]
            item.update(path='/not-delivered/'+Path(item['path']).name,bytes=12345,sha256='0'*64)

    def foreign_tool(f):
        for row in f['experiments']:
            for command in row['commands']:
                if command['label'].startswith('build-'):
                    command['command'][0] = '/not-a-lean-or-lake-tool'

    def malformed(f):
        for row in mutants(f):
            row['mutantExecutable'] = {'notAnExecutableIdentity':True}

    def baseline_as_mutant(f):
        for row in mutants(f):
            program = Path(row['mutantExecutable']['path']).name
            row['commands'][-1]['command'][0] = BASE+'baseline-'+program

    def invocation(f, index, value):
        row = next(r for r in mutants(f) if r['id']=='funding-collapse-identical-requirements')
        row['commands'][-1]['command'][index] = value

    def change_tool(f, label):
        command = next(c for c in f['setup'] if c['label'] == label)
        command['command'][0] = 'foreign-tool'

    wrong_command = 'wrong fast command:'
    wrong_identity = 'invalid executable identity:'
    semantic = 'unchanged proof did not fail at its semantic claim: selectAt_next'
    provenance = {
        'empty-proof-failure-streams': (empty,'wrong fast stream:'),
        'nonexistent-proof-failure-stream': (missing,'wrong fast stream:'),
        'changed-proof-stream-hash': (lambda f:proof(f)['stdout'].update(sha256='0'*64),'wrong fast stream:'),
        'proof-timeout': (lambda f:proof(f).update(timedOut=True),'invalid command result:'),
        'foreign-build-command': (foreign_tool,wrong_command),
        'invalid-mutant-executable-identities': (malformed,wrong_identity),
        'baseline-executable-in-mutant-command': (baseline_as_mutant,wrong_command),
        'wrong-mutant-path': (lambda f:mutants(f)[0]['mutantExecutable'].update(path=BASE+'other'),wrong_identity),
        'foreign-mutant-digest': (lambda f:mutants(f)[0]['mutantExecutable'].update(
            sha256=mutants(f)[1]['mutantExecutable']['sha256']),'foreign mutant executable:'),
        'malformed-mutant-digest': (lambda f:mutants(f)[0]['mutantExecutable'].update(sha256='A'*64),wrong_identity),
        'changed-profile': (lambda f:invocation(f,1,'<source>/profiles/'+adversarial.POOL_PROFILE),wrong_command),
        'changed-case-input': (lambda f:invocation(f,-1,BASE+'inputs/all.json'),wrong_command),
        'unselected-build-tool': (lambda f:change_tool(f,'build-Tests.HistoricalCompactCoupledCap'),wrong_command),
        'missing-isolation-flag': (lambda f:f['setup'][2]['command'].remove('--no-cache'),wrong_command),
        'foreign-control-program': (lambda f:change_tool(f,'observation_controls.py'),wrong_command),
        'foreign-baseline-program': (lambda f:change_tool(f,'post-campaign-pool'),wrong_command),
        'reordered-build': (lambda f:mutants(f)[0]['commands'].reverse(),'wrong ordered prerequisites:'),
    }
    for kind, size in (('zero',0),('negative',-1),('noninteger',1.5),('boolean',True)):
        provenance[kind+'-mutant-length'] = (lambda f,n=size:mutants(f)[0]['mutantExecutable'].update(bytes=n),
                                           wrong_identity)

    target = 'upgrade-select-previous-height/build-Zcash.Upgrades.Historical.stdout.log'
    other = 'source-admission-allow-unsupported-era/build-Tests.HistoricalSourceDomain.stdout.log'
    streams = {
        'dropped-proof-stream': None,
        'foreign-proof-stream': lambda data: (directory/'fast'/other).read_bytes(),
        'wrong-proof-location': lambda data:data.replace(b'Historical.lean:256:',b'Historical.lean:257:'),
        'extra-substantive-error': lambda data:data+b'\nerror: Other.lean:1:1: unknown identifier\n',
        'missing-goal-fragment': lambda data:data.replace(b'eraAt consensus (parent + 1)',b'eraAt consensus parent'),
    }
    require(Counter(identifiers)==Counter([*trials,*provenance,*streams,'missing-command-result']),
            'wrong fast control inventory')
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        trial = Path(tmp).resolve()/'checks'
        shutil.copytree(directory,trial)
        for name in identifiers:
            candidate = load(directory/'fast.json')
            expected = ''
            if name in trials:
                trials[name](candidate)
            elif name in provenance:
                change,expected = provenance[name]
                change(candidate)
            elif name in streams:
                path = trial/'fast'/target
                if streams[name] is None:
                    path.unlink()
                    expected = 'wrong check files'
                else:
                    original = path.read_bytes()
                    changed = streams[name](original)
                    require(changed != original,'unapplied proof corruption: '+name)
                    path.write_bytes(changed)
                    proof(candidate)['stdout'] = identity(path,BASE+target)
                    expected = semantic
            else:
                record = load(directory/'checks.json')
                del record['results']['fast']
                (trial/'checks.json').write_bytes(encoded(record))
                expected = 'missing command results'
            (trial/'fast.json').write_bytes(encoded(candidate))
            try:
                reader(trial)
            except ValueError as error:
                require(str(error).startswith(expected),name+': unrelated rejection: '+str(error))
                results.append(dict(id=name,outcome='rejected',diagnostic=str(error)))
            else:
                raise ValueError('fast reader accepted control: '+name)
            if name in streams:
                shutil.copyfile(directory/'fast'/target,trial/'fast'/target)
            if name == 'missing-command-result':
                shutil.copyfile(directory/'checks.json',trial/'checks.json')
    return results
