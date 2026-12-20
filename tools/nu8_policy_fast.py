"""Read the selected historical fast campaign using trusted consumer code only."""
from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

import catalog
import historical_adversarial as adversarial
import historical_cases as cases
import historical_genesis_mutants as genesis
import historical_mutation as mutation
from historical_evidence_controls import reject_case_inventory_changes
from integrity import read_contract
from observations import canonical_hash
from qualification import require
from v7_digest_json import encoded, equal, load

BASE = '<campaign>/experiments/'


def command(row, exit_code):
    require(isinstance(row, dict) and isinstance(row.get('label'), str) and
            isinstance(row.get('command'), list) and row['command'] and
            all(isinstance(x, str) and x for x in row['command']) and
            type(row.get('exitCode')) is int and row['exitCode'] == exit_code and
            row.get('timedOut') is False, 'invalid recorded command result')
    if row['label'].startswith('build-'):
        require(row['command'][-2:] == ['build', row['label'].removeprefix('build-')], 'wrong build target')
    for stream in ('stdout', 'stderr'):
        item = row[stream]
        require(isinstance(item['path'], str) and item['path'].endswith('/'+row['label']+'.'+stream+'.log') and
                type(item['bytes']) is int and item['bytes'] >= 0 and len(item['sha256']) == 64 and
                all(c in '0123456789abcdef' for c in item['sha256']), 'invalid command stream identity')


def identity(path, label):
    data = path.read_bytes()
    return dict(path=label, bytes=len(data), sha256=sha256(data).hexdigest())


def plan(root, contract):
    _, seed, _ = adversarial.settings(root, 'fast')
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
    setup = ['observation_controls.py', 'adversarial_controls.py'] + ['build-'+p for p in sorted(proofs)]
    for group in sorted(groups):
        setup.extend(('build-'+adversarial.TARGETS[group], 'baseline-'+group))
    setup.extend('baseline-case-'+w for w in sorted({op.witness for op in ops.values() if op.probe=='neutral'}))
    setup.extend('post-campaign-'+g for g in sorted(groups))
    # Only data files derived from trusted names are read. Never use a path
    # supplied by the received campaign or invoke its executables.
    streams = [s+'.stdout.log' for s in setup if s.startswith(('baseline-', 'post-campaign-'))]
    streams.extend(op.name+'/mutant.stdout.log' for op in ops.values() if not op.proof_only)
    for name in ops.keys() & adversarial.GENESIS_OMISSIONS.keys():
        streams.extend(name+'/'+genesis._label(changed)+suffix for changed in (False,True)
                       for suffix in ('.lean','.stdout.log','.stderr.log'))
    fixed = [identity(p,'<source>/'+p.relative_to(root).as_posix())
             for p in adversarial.frozen_sources(root,include_cases=True)]
    active = {k:v for k,v in selected.items() if v['level']=='component'}
    def freeze(name, data):
        fixed.append(dict(path=BASE+'inputs/'+name+'.json',bytes=len(data),sha256=sha256(data).hexdigest()))
    freeze('expectations',(json.dumps(selected,indent=2,sort_keys=True)+'\n').encode())
    freeze('all',encoded([cases.case_input(c) for c in active.values()]))
    for witness in sorted({op.witness for op in ops.values() if op.probe=='neutral'}):
        freeze(witness,encoded([cases.case_input(active[witness])]))
    return dict(seed=seed, requirements=requirements, selected=selected, ops=ops, groups=groups,
                setup=setup, streams=streams, lean=mutation.lean_inventory(root/'lean'),
                fixed=fixed, proofs=sorted(proofs))


def _frozen(plan, setup, received):
    fixed = plan['fixed'] + [setup['build-'+proof]['stdout'] for proof in plan['proofs']]
    for group in sorted(plan['groups']):
        executable = received[len(fixed)]
        require(set(executable)=={'path','bytes','sha256'} and type(executable['bytes']) is int and
                executable['bytes'] > 0 and executable['path']==BASE+'baseline-'+adversarial.TARGETS[group] and
                len(executable['sha256'])==64 and all(c in '0123456789abcdef' for c in executable['sha256']),
                'wrong frozen baseline executable')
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


def validate(root, fast, info, plan, directory):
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
    require([r['label'] for r in fast['setup']] == plan['setup'], 'missing or duplicated fast prerequisite')
    setup = {r['label']:r for r in fast['setup']}
    for label, item in setup.items():
        command(item,0)
        if label.endswith('_controls.py'):
            require(item['command'][-1] == '<source>/tests/'+label, 'wrong prerequisite control')

    def observed(item, prefix=''):
        name = prefix+item['label']+'.stdout.log'
        require(name in plan['streams'] and equal(item['stdout'],identity(directory/name,BASE+name)),
                'foreign observation stream: '+name)
        return load(directory/name)

    _frozen(plan,setup,fast['frozen'])
    baselines = {g:observed(setup['baseline-'+g]) for g in plan['groups']}
    for group, before in baselines.items():
        require(equal(before,observed(setup['post-campaign-'+group])), 'changed post-campaign baseline')
    profile = identity(root/'profiles'/adversarial.CLAIM_PROFILE, '<source>/profiles/'+adversarial.CLAIM_PROFILE)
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
        labels = [genesis._label(False)] if is_genesis else []
        if not op.proof_only:
            labels.append('build-'+adversarial.TARGETS[op.probe])
        if op.proof:
            labels.append('build-'+op.proof)
        if is_genesis:
            labels.extend(('build-'+adversarial.GENESIS_KERNEL,genesis._label(True)))
        if not op.proof_only:
            labels.append('mutant')
        commands = row['commands']
        require([c['label'] for c in commands] == labels, 'wrong operator prerequisites: '+op.name)
        for item in commands:
            rejected = op.proof_rejection is not None and item['label'] == 'build-'+op.proof
            command(item,1 if rejected else 0)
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
        if op.proof_rejection is not None:
            formal = row['formal']
            require(formal['outcome'] == ('unchanged-claim-rejected' if is_genesis else 'proof-kill') and
                    formal['claim'] == op.proof_rejection.claim and formal['unchangedProofTarget'] == op.proof and
                    op.proof_rejection.location in formal['diagnostic'] and
                    op.proof_rejection.diagnostic in formal['diagnostic'] and
                    formal['diagnosticEvidence'] == list(op.proof_rejection.evidence), 'wrong proof rejection')
            if op.name in adversarial.INDEPENDENT_RULE_PROOFS:
                path = Path('lean',*op.proof.split('.')).with_suffix('.lean')
                require(equal(formal['witness'],identity(root/path,'<source>/'+str(path))), 'wrong proof witness')
        if is_genesis:
            countermodels.extend(_genesis_controls(directory,row))
        if not op.proof_only:
            raw = observed(commands[-1],op.name+'/')
            value, changed = adversarial._witness(raw,op,baseline=False,capsule=capsule)
            require(row.get('checkedChangedClaims') == op.proof and row['mutantExecutable'] and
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


def controls(fast, identifiers, reader):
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
    require(Counter(identifiers)==Counter([*trials,'missing-command-result']), 'wrong fast control inventory')
    results = []
    for name, change in trials.items():
        candidate = deepcopy(fast)
        change(candidate)
        try:
            reader(candidate)
        except ValueError as error:
            results.append(dict(id=name,outcome='rejected',diagnostic=str(error)))
        else:
            raise ValueError('fast reader accepted control: '+name)
    return results
