"""Original-byte policy gate. No validator or publication verdict is issued."""
from collections import Counter
from pathlib import Path
import os
import re
import shutil
import subprocess

import integrity
import nu8_policy_cases as cases
import nu8_policy_mutations as mutations
import nu8_policy_observations as observations
import nu8_policy_proofs as proofs
from observations import canonical_hash
from review_transport import archive_files, require, digest
from v7_block_qualification import artifacts, validate_tools
from v7_block_review import ROOT, content, sources
from v7_digest_json import encoded, equal, load, loads
from v7_digest_qualification import toolchain

GATE = 'nu8-policy'
RULE = 'rule:transaction:experimental-nu8-policy'
SCENARIO = 'scenario:experimental-nu8-policy'
OPERATION = 'operation:transaction:experimental-nu8-policy'
CONTROLS = 'fixtures/nu8-policy/controls.json'
PROBE = 'lean/.lake/build/bin/nu8_policy_probe'
COMMAND = ['<probe>', '<legacy>', '<native>', '<native-sha256>', '<bonsai-lock-sha256>']


def selection(root):
    model = load(root/'requirements/model.json')
    scenario, = [s for s in model['scenarios'] if s['id']==SCENARIO]
    rows = cases.rows()
    require(scenario['policy_controls_sha256']==digest(root/CONTROLS) and
            equal(cases.controls(rows),load(root/CONTROLS)) and
            equal(scenario['policy_mutations'],mutations.OBLIGATIONS), 'wrong policy controls or mutations')
    return rows, scenario


def selected(root, vendor, contract_digest, executables):
    contract = integrity.read_contract(root/'requirements/current-contract.json')
    require(contract['digest']==contract_digest, 'unexpected policy contract')
    model = load(root/'requirements/model.json')
    roles = [r for r in model['theorem_roles'] if r['operation']==OPERATION]
    rule, = [r for r in model['rules'] if r['id']==RULE]
    claims = [c for c in contract['claims'] if c['rule']==RULE]
    require(claims and {c['id'] for c in claims} == {c['id'] for c in rule['claims']} ==
            {r['claim'] for r in roles} and all(set(c['axioms']) <= {'Classical.choice','propext','Quot.sound'}
            for c in claims), 'unselected claims or assumptions')
    require(set(executables)=={'probe','native','legacy'} and all(set(v)=={'bytes','sha256'} and
            type(v['bytes']) is int and v['bytes']>0 and re.fullmatch('[0-9a-f]{64}',v['sha256'])
            for v in executables.values()), 'wrong executable inventory')
    return dict(sourceSha256=canonical_hash(sources(root,vendor)), contractDigest=contract_digest,
                controls=digest(root/CONTROLS), claims=canonical_hash(claims), roles=canonical_hash(roles),
                executables=executables, lock=digest(root/mutations.LOCK),
                legacyLock=digest(root/'crates/offline-native/Cargo.lock'), command=COMMAND)


def seal(directory):
    return canonical_hash({name:digest(directory/name) for name in sorted(archive_files(directory))})


def validate_mutations(root, directory, rows, info, tools):
    require(equal(load(directory/'identity.json'), dict(lock=info['lock'],
            **{k:v['sha256'] for k,v in info['executables'].items()})), 'foreign mutation executables')
    inventory = load(directory/'module-artifacts/inventory.json')
    require(inventory['compiler']==tools['lean'] and inventory['sysroot']==tools['sysroot'], 'foreign mutation compiler')
    results = mutations.verify(root,directory,rows)
    expected = [{'id':'m-'+o['fault'], 'family':'policy-mutation',
                 'outcome':'proof-failure' if o['kind']=='expected-proof-failure' else 'killed'}
                for o in mutations.OBLIGATIONS]
    require(equal(expected, results), 'missing mutation outcome')
    # Compare every baseline response and reached native exchange with the
    # independently reconstructed answer, not just the changed discriminator.
    by_id = {row[0]:row for row in rows}
    for fault, (_,_,_,witness,positive,_) in mutations.FAULTS.items():
        pair = [by_id[witness],by_id[positive]]
        reference, trace = observations.expected(pair, info['executables']['native']['sha256'],info['lock'])
        for label in ('native','pristine','mutant'):
            execution = load(directory/fault/(label+'.json'))
            got = [loads(line) for line in execution['stdout'].splitlines()]
            observations.compare(reference[1:] if label=='mutant' else reference,
                                 got[1:] if label=='mutant' else got,fault+' '+label)
            observations.compare(trace, (loads(line) for line in execution['stderr'].splitlines()),fault+' calls')
            if label=='mutant' and fault in ('length-prefix','dynamic-as-static'):
                require(got[0]['stage']=='complete' and got[0]['code']=='ok',fault+': unrelated rejection')
    return results


def joined_rows(rows,info):
    return [(i,f,dict(q,binarySha256=info['executables']['native']['sha256'],lockSha256=info['lock']),e)
            for i,f,q,e in rows if i in proofs.FIXTURES]


def summarize(root, output, rows, scenario, info, tools):
    validate_tools(root, tools)
    reviewed = load(root/'fixtures/nu8-policy/review.json')
    records, summary = observations.readback(output,rows,info,reviewed['responses'])
    proof = proofs.verify(root,output/'proofs',joined_rows(rows,info),tools)
    records.append(dict(id='policy-private-audit',family='policy-audit',outcome='elaborated'))
    for i in proofs.FIXTURES:
        outcome = {'j-mixed-events':'prepared-and-completed','j-late-20001':'prepared-resource-refused'}
        records.append(dict(id='joined-'+i,family='policy-joined',outcome=outcome.get(i,'prepared-and-challenged')))
    records.extend(validate_mutations(root,output/'mutations',rows,info,tools))
    families = dict(Counter(r['family'] for r in records))
    require(len({r['id'] for r in records})==len(records) and
            set(families)==set(scenario['required_families']), 'wrong cases or families')
    return families, records, dict(selection=info, tools=tools, observations=summary, proof=proof,
                                   mutations=mutations.OBLIGATIONS)


def verify(root, output, contract_digest, vendor):
    require({p.name for p in output.iterdir()} == {'proofs','mutations','requests.jsonl','responses.jsonl',
            'expected.jsonl','inputs.jsonl','exchanges.jsonl','campaign.json','receipt.json'}, 'wrong policy gate inventory')
    rows, scenario = selection(root)
    report = load(output/'campaign.json')
    info = selected(root,vendor,contract_digest,report['selection']['executables'])
    observations.require_identity(info,report['selection'])
    families, records, reconstructed = summarize(root,output,rows,scenario,info,report['tools'])
    require(equal(report,reconstructed), 'foreign policy results')
    receipt = dict(schemaVersion=1,gate=GATE,status='passed',families=families,executions=len(records),
                   cases=records,artifacts=artifacts(output),failure=None)
    require(equal(receipt,load(output/'receipt.json')), 'wrong policy receipt')
    return dict(**reconstructed, families=families, executions=len(records), receiptSha256=digest(output/'receipt.json'))


def run(root, output, arguments):
    require(root==ROOT and not output.is_relative_to(root) and not any(output.iterdir()), 'fresh external gate required')
    binaries = {name:getattr(arguments,name).resolve(strict=True) for name in ('probe','legacy','native')}
    require(binaries['probe']==root/PROBE and all(os.access(p,os.X_OK) for p in binaries.values()), 'wrong binaries')
    def inputs():
        return selected(root,root/'vendor/zebra',arguments.expected_contract_digest,
                        {k:content(p) for k,p in binaries.items()})
    rows, scenario = selection(root)
    info = inputs()
    tools = toolchain(root)
    for directory, expected in [(arguments.mutation_output,arguments.expected_mutation_digest),
                                (arguments.proof_modules,arguments.expected_proof_digest)]:
        require((directory is None and expected is None) or
                (directory is not None and not directory.resolve().is_relative_to(root) and
                 not directory.is_symlink() and seal(directory)==expected),
                'unselected evidence directory')
    probes = rows + cases.continuations(rows)
    inventories = []
    reference, _ = observations.expected(probes,info['executables']['native']['sha256'],info['lock'],inventories)
    with (output/'inputs.jsonl').open('xb') as resolved:
        for record in inventories:
            resolved.write(encoded(record))
    with (output/'requests.jsonl').open('xb') as request, (output/'expected.jsonl').open('xb') as wanted:
        for (_,_,q,_),r in zip(probes,reference,strict=True):
            request.write(encoded(q))
            wanted.write(encoded(r))
    with (output/'requests.jsonl').open('rb') as request, (output/'responses.jsonl').open('xb') as answer, \
            (output/'exchanges.jsonl').open('xb') as trace:
        subprocess.run([binaries['probe'],binaries['legacy'],binaries['native'],
                        info['executables']['native']['sha256'],info['lock']], cwd=root/'lean',
                       stdin=request,stdout=answer,stderr=trace,check=True,timeout=240)
    proofs.run(root,output/'proofs',joined_rows(rows,info),tools,(arguments.state_source or root).resolve(strict=True),
               arguments.proof_modules)
    if arguments.mutation_output is None:
        mutations.run(root,output/'mutations',rows,binaries['probe'],binaries['native'],binaries['legacy'])
    else:
        shutil.copytree(arguments.mutation_output,output/'mutations',symlinks=True)
        require(seal(output/'mutations')==arguments.expected_mutation_digest, 'mutation evidence changed')
    families, records, report = summarize(root,output,rows,scenario,info,tools)
    observations.require_identity(info,inputs())
    require(equal(tools,toolchain(root)), 'toolchain changed')
    (output/'campaign.json').write_bytes(encoded(report))
    return families,records,artifacts(output)
