"""Reconsume retained fee observations without executing the original probe."""
from collections import Counter
import json
from pathlib import Path

import fees_history
import fees_qualification as gate
from observations import identity, sha256
from v7_handoff import require
from v7_mutation_audit import Context
from v7_reference import compare


def _rows(path):
    return gate.zip219.read_rows(path)


def _original_file(directory, original, name):
    return {**identity(directory / name), 'path': str(original / name)}


def _verify(run, history_rows, shared):
    output, origin, original = run.output, run.origin, run.original
    receipt = run.receipt
    report = json.loads((output / 'fees-evidence.json').read_bytes())
    binding = report['context']
    accounting = receipt['executionAccounting']
    selected = gate.scenario()
    require(receipt['gate'] == gate.GATE and receipt['status'] == 'passed' and receipt['failure'] is None,
            'invalid accounting qualification result')
    require(report['contractDigest'] == run.digest and binding['sourceSha256'] == run.source,
            'foreign accounting source or contract')
    require(report['audit'] == run.file(gate.AUDIT), 'changed accounting audit')
    require(report['buildOutputs'] == {name: run.input(name) for name in (gate.PROBE, gate.EXAMPLE)},
            'foreign accounting build outputs')
    audited = json.loads((output / gate.AUDIT).read_bytes())
    gate.audit.validate(audited, binding)
    lake = binding['toolchain']['command']
    ctx = Context(output, lake, audited, original, origin)

    def launch(label, command, cwd, timeout, *, stdin=None, exit_code=0, extra=None):
        stage = {'label': label, 'command': command, 'cwd': str(cwd),
                 'stdout': run.file(label + '.stdout.log'), 'stderr': run.file(label + '.stderr.log'),
                 'exitCode': exit_code, 'timeoutSeconds': timeout, 'timedOut': False}
        if stdin is not None:
            stage['stdin'] = run.file(stdin)
        if extra:
            stage.update(extra)
        return stage

    builds = []
    for label, (cwd, command) in gate.commands(lake, run.digest).items():
        command = list(command)
        if label == 'fees-contract':
            command[0] = run.python
        builds.append(launch(label, command, origin / cwd.relative_to(gate.ROOT), 1200))
    require(compare(report['stages'], builds), 'missing or substituted accounting build stages')
    require(f'integrity contract {run.digest} (external expectation checked)' in
            (output / 'fees-contract.stdout.log').read_text().splitlines(), 'missing contract success')
    rows = gate.corpus.cases()
    hashes = gate.corpus.validate_inventory(rows)
    probe = [str(origin / gate.PROBE)]

    def dispatch(name, stage, requests, expected=None, timeout=60, request_file=None, *, command=probe):
        request_file = request_file or name + '-requests.jsonl'
        want = launch(name, command, origin / 'lean', timeout, stdin=request_file)
        require(compare(stage, want), f'{name}: substituted invocation')
        require(compare(_rows(output / request_file), requests), f'{name}: substituted request or response')
        if expected is not None:
            require(compare(_rows(output / (name + '.stdout.log')), expected),
                    f'{name}: substituted request or response')
        return want

    paired = report.get('transparentBoundary')
    require(isinstance(paired, dict), 'missing transparent fee boundary')
    target = gate.transparent.handoff.TRANSPARENT
    executable = shared.input(target)
    predecessor = _original_file(shared.output, shared.original, 'receipt.json')
    require(compare(run.input(target), executable) and compare(paired['probe'], executable) and
            compare(paired['shieldedReceipt'], predecessor), 'foreign transparent fee build')
    label = gate.boundary.LABEL
    queries = gate.boundary.queries(rows)
    projections = _rows(output / (label + '.stdout.log'))
    typed = dispatch(label, paired['dispatch'], queries, command=[executable['path']])
    responses = _rows(output / 'fees.stdout.log')
    reference = dispatch('fees', report['dispatch'], [r['request'] for r in rows])
    observations = gate.boundary.check(rows, queries, projections, responses)
    require(compare(paired, dict(shieldedReceipt=predecessor, probe=executable, dispatch=typed,
                                 observations=observations)) and compare(accounting['transparentBoundary'], paired),
            'substituted transparent fee boundary')
    require(compare(gate.compare_rows(rows, responses), report['referenceCases']), 'substituted accounting transcripts')
    require(compare(gate.corpus.model_cases(), report['models']) and
            dict(Counter(r['family'] for r in rows)) == report['caseFamilies'], 'wrong accounting models or coverage')

    raw, altered, requests, expected = gate.profile_inputs(rows)
    profile = 'profile-launch/' + gate.zip219.preservation.PROFILE
    changed = 'profile-launch/altered.json'
    inputs = 'profile-launch/requests.jsonl'
    require((output / profile).read_bytes() == raw and (output / changed).read_bytes() == altered and
            compare(_rows(output / inputs), requests), 'substituted profile inputs')
    pin = gate.zip219.research_profile(output / profile)['sha256']
    try:
        gate.zip219.research_profile(output / changed)
    except ValueError as exc:
        require(str(exc) == 'wrong research base', 'unexpected profile check failure')
    else:
        raise ValueError('gate accepted changed research base')
    profiles = []
    for name in ('original', 'altered', 'restored'):
        label = 'fees-profile-' + name
        drift = name == 'altered'
        stage = launch(label, probe, original / 'profile-launch/lean', 60, stdin=inputs,
                       exit_code=1 if drift else 0,
                       extra={'profileSha256': sha256(output / changed) if drift else pin})
        out, err = output / (label + '.stdout.log'), output / (label + '.stderr.log')
        if drift:
            require(not out.stat().st_size and 'configured-regtest-nu7 profile identity mismatch' in err.read_text(),
                    'altered profile did not stop at identity checking')
        else:
            require(compare(_rows(out), expected) and
                    err.read_text() == f'fees baseSha256={pin} boundOverrides=activation,maxSubsidy\n',
                    f'{label}: incorrect profile response')
        profiles.append(stage)
    require(compare(report['profileLaunches'], profiles), 'substituted profile launches')
    requests, expected = gate.transport_sequence(rows)
    transport = dispatch('fees-transport', report['transport'], requests, expected)
    retry, expected = gate.continuation(rows)
    continuation = dispatch('fees-continuation', report['continuation'], retry, expected)

    require(run.corpus is not None and run.zip_output is not None and run.zip_original is not None,
            'missing separately verified ZIP 219 preservation')
    legacy = report['legacy']
    zip_file = lambda name: _original_file(run.zip_output, run.zip_original, name)
    require(report['zip219'] == zip_file('receipt.json') and
            legacy['preservationDirectory'] == str(run.zip_original) and
            legacy['preservationEvidence'] == zip_file('zip219-evidence.json') and
            legacy['probe'] == report['buildOutputs'][gate.PROBE] and
            legacy['scope'] == 'accepted historical legacy accounting observations; not NU8 block acceptance',
            'foreign legacy preservation or probe')
    # These are the exact original rows whose native sessions were consumed
    # by the enclosing ZIP 219 reader, not a copied range from the summary.
    require(history_rows[-1]['height'] == legacy['height'] == fees_history.HEIGHT and
            legacy['blockHash'] == history_rows[fees_history.HEIGHT]['blockHash'] and
            legacy['blockRawSha256'] == history_rows[fees_history.HEIGHT]['rawSha256'],
            'legacy history is not covered by the accepted continuation')
    observations = fees_history._observations(run.corpus, history_rows)
    require(compare(legacy['observations'], observations), 'legacy original-byte observations changed')
    history = dispatch('legacy-history', legacy['dispatch'], [r['request'] for r in observations],
                       [r['expected'] for r in observations], 120, 'legacy-history.requests.jsonl')

    mutations = report['mutations']
    require([r['fault'] for r in mutations['outcomes']] == [f.name for f in gate.faults.FAULTS],
            'mutation order changed')
    inventory = gate.faults.verify(ctx, rows, selected['fees_mutations'], mutations)

    def check_context(_directory, candidate, expected_binding):
        require(compare(candidate['context'], expected_binding), 'foreign accounting build')
    detections = gate.controls(rows, report, ctx, selected['fees_mutations'], check_context=check_context)
    require(compare(detections, report['controls']), 'substituted detection inventory')
    literal = run.control('fees_reference_controls')
    mutation_launches = [mutations['baseline']]
    for row in mutations['outcomes']:
        mutation_launches.append(row['execution'])
        if 'omission' in row:
            mutation_launches.append(row['omission'])
    mutation_launches.append(mutations['sourceOnly'])
    stages = [literal, *builds, *profiles, typed, reference, transport, continuation, history,
              *(row['invocation'] for row in mutation_launches)]
    require(compare(receipt['cases'], stages), 'missing, duplicate or reordered accounting invocation')
    artifacts = receipt['artifacts']
    require(report['audit'] in artifacts and run.file('fees-evidence.json') in artifacts and
            all(item in artifacts for item in report['buildOutputs'].values()),
            'unbound accounting evidence or build outputs')
    for stage in stages:
        for key in ('stdin', 'stdout', 'stderr'):
            if key in stage:
                require(stage[key] in artifacts, f"{stage['label']}: unbound {key}")
    for record in mutation_launches:
        for key in ('unit', 'audit'):
            if key in record:
                require(record[key] in artifacts, f'unbound mutation {key}')
    require(all(run.file(name) in artifacts for name in (profile, changed)), 'unbound profile artifacts')
    require(accounting['unit'] == 'experimental fee and reserve observations' and
            accounting['sourceSha256'] == run.source and accounting['contractDigest'] == run.digest and
            compare(accounting['requestSha256ById'], hashes) and accounting['audit'] == report['audit'] and
            accounting['evidence'] == run.file('fees-evidence.json') and
            accounting['probe'] == report['buildOutputs'][gate.PROBE] and
            compare(accounting['mutations'], inventory), 'accounting evidence association changed')
    families = {'fees-reference-controls': literal['testsRun'], 'fees-reference': len(rows),
                'fees-transparent-boundary': len(paired['observations']),
                'fees-models': len(report['models']), 'fees-transport': len(requests),
                'fees-profile': len(profiles), 'fees-history': len(observations),
                'fees-continuation': len(retry), 'fees-mutations': len(inventory['executed']),
                'fees-controls': len(detections), 'fees-source-only': 1,
                'fees-omission': sum('omission' in row for row in mutations['outcomes'])}
    require(sorted(families) == sorted(selected['required_families']) and all(families.values()) and
            compare(receipt['families'], families) and receipt['executions'] == sum(families.values()),
            'fee family accounting mismatch')
    return families


def verify(run, history_rows, shared):
    try:
        return _verify(run, history_rows, shared)
    except (KeyError, IndexError, TypeError, OSError, RuntimeError) as exc:
        raise ValueError(f'invalid retained fee evidence: {exc}') from exc
