"""Reconsume retained V7 envelope, shielded and transparent observations without replaying them."""
from collections import Counter
import json
import tomllib

import v7_cases
import v7_handoff as handoff
import v7_integrity
import v7_mutation_audit as audit_tools
import v7_mutations
import v7_qualification as envelope
import v7_shielded_cases
import v7_shielded_mutations
import v7_shielded_qualification as shielded
import v7_transparent_qualification as transparent
from observations import identity
from v7_reference import compare

require = envelope.require


def _json(run, name):
    return json.loads((run.output / name).read_bytes())


def _rows(run, name):
    with (run.output / name).open(encoding='utf-8') as stream:
        return [json.loads(line) for line in stream]


def _stage(run, label, command, timeout, *, stdin=None):
    result = {'label': label, 'command': command, 'exitCode': 0,
              'stdout': run.file(label + '.stdout.log'),
              'stderr': run.file(label + '.stderr.log'),
              'timedOut': False, 'timeoutSeconds': timeout}
    if stdin is not None:
        result['stdin'] = run.file(stdin)
    return result


def _baseline(run, context, invocation, checked, faults, parts, assemble, prefix):
    label = prefix + 'baseline'
    ids = sorted({case for f in faults for case in (f.control, f.witness, *f.companions)})
    by_id = {row['id']: row for row in checked}
    requests = [by_id[key]['request'] for key in ids]
    replies = _rows(run, 'mutation-' + label + '.stdout.log')
    require(len(replies) == len(ids), label + ': incomplete baseline')
    for key, actual in zip(ids, replies, strict=True):
        require(envelope.v7_reference.compare(by_id[key]['expected'], actual),
                label + ': baseline observation mismatch')
    evidence = {'unit': run.file(label + '.lean'), 'invocation': invocation, 'caseIds': ids,
                'audit': run.file(label + '.audit.json')}
    require(context.check(label, evidence, assemble(parts), ids, requests, replies),
            label + ': missing local proof')


def _handoff(run, report, audit):
    sealed = report['context']
    require(sealed['sourceSha256'] == run.source and report['contractDigest'] == run.digest,
            'handoff source or contract mismatch')
    lake = sealed['toolchain']['command']
    commands = handoff.commands(run.origin, run.original, lake, run.digest)
    stages = report['stages']
    require([row['label'] for row in stages] == list(commands), 'wrong handoff stage order')
    expected = []
    for label, (cwd, command) in commands.items():
        if label in ('v7-audit', 'v7-contract'):
            command[0] = run.python
        row = {'label': label, 'cwd': str(cwd), 'command': command, 'exitCode': 0,
               'stdout': run.file(label + '.stdout.log'), 'stderr': run.file(label + '.stderr.log')}
        if label == 'v7-build':
            row.update(probe=run.input(handoff.PROBE), proof=run.input(handoff.PROOF),
                       shieldedProbe=run.input(handoff.SHIELDED), transparentProbe=run.input(handoff.TRANSPARENT))
        elif label == 'v7-downstream':
            row.update(example=run.input(handoff.DOWNSTREAM), shieldedExample=run.input(handoff.SHIELDED_EXAMPLE),
                       transparentExample=run.input(handoff.TRANSPARENT_EXAMPLE))
        elif label == 'v7-audit':
            row['audit'] = run.file(handoff.AUDIT)
        expected.append(row)
    require(compare(stages, expected), 'handoff invocation or build artifacts differ')
    require(audit.get('binding') == sealed, 'audit belongs to another source or toolchain')
    v7_integrity.validate_report(audit, run.root)
    lines = (run.output / 'v7-contract.stdout.log').read_text().splitlines()
    require(any(line.strip() == f'integrity contract {run.digest} (external expectation checked)' for line in lines),
            'missing checked contract result')
    return expected, lake


def _verify(run):
    model = json.loads((run.root / 'requirements/model.json').read_bytes())
    scenarios = {s['id']: s for s in model['scenarios']}
    outer_scenario = scenarios['scenario:experimental-v7-envelope']
    inner_scenario = scenarios['scenario:experimental-v7-shielded']
    for scenario in (outer_scenario, inner_scenario):
        require(scenario['mode'] == 'investigative' and scenario['upgrades'] == ['experimental'],
                'nonexperimental V7 scope')
    outer = _json(run, 'v7-evidence.json')
    inner = _json(run, 'shielded-evidence.json')
    audit = _json(run, handoff.AUDIT)
    stages, lake = _handoff(run, outer['handoff'], audit)
    require(inner['handoff'] == outer['handoff'] and inner['envelopeEvidence'] == run.file('v7-evidence.json'),
            'shielded report belongs to another envelope run')
    for report in (outer, inner):
        require(report['source'] == envelope.SOURCE and report['zip'] == envelope.ZIP
                and report['productionComparison'] == 'unavailable for selected draft', 'wrong V7 provenance')
    normative = outer['handoff']['context']['normative']
    lock = json.loads((run.root / 'atlas/source/source.lock.json').read_bytes())
    manifest = json.loads((run.root / 'atlas/source/source-manifest.json').read_bytes())
    envelope.validate_pin(lock, manifest, normative[2])
    outer_rows = v7_cases.cases()
    outer_hashes = v7_cases.validate_inventory(outer_rows)
    inner_rows = v7_shielded_cases.cases()
    inner_hashes = v7_shielded_cases.validate_inventory(inner_rows)
    require(run.input(v7_cases.REQUESTS.relative_to(run.root))['sha256'] == outer_scenario['v7_requests_sha256']
            and run.input(v7_shielded_cases.REQUESTS.relative_to(run.root))['sha256'] == inner_scenario['v7_requests_sha256'],
            'unreviewed V7 corpus')
    require(compare(_rows(run, 'v7-requests.jsonl'), [r['request'] for r in outer_rows])
            and compare(_rows(run, 'shielded-requests.jsonl'), [r['request'] for r in inner_rows]),
            'raw request corpus differs')
    checked_outer = envelope.compare_rows(outer_rows, _rows(run, 'v7-reference.stdout.log'), outer_hashes)
    checked_inner = shielded.compare_rows(inner_rows, _rows(run, 'shielded-reference.stdout.log'))
    require(compare(outer['referenceCases'], checked_outer) and compare(inner['referenceCases'], checked_inner),
            'reported reference observations differ')
    outer_controls = envelope.evidence_controls(outer_rows, checked_outer, lock, manifest, normative[2])
    inner_controls = shielded.controls(inner_rows, checked_inner)
    require(outer['evidenceControls'] == outer_controls and inner['controls'] == inner_controls
            and outer['caseFamilies'] == dict(Counter(r['family'] for r in outer_rows))
            and inner['caseFamilies'] == dict(Counter(r['family'] for r in inner_rows))
            and inner['generated'] == v7_shielded_cases.distributions(inner_rows)
            and inner['pools'] == shielded.inventory(checked_inner), 'V7 inventory or controls differ')
    stable = (run.output / 'v7-stable.stdout.log').read_text().splitlines()
    guards = (run.output / 'shielded-guards.stdout.log').read_text().splitlines()
    require(len(stable) == len(envelope.STABLE_GUARDS) and set(stable) == envelope.STABLE_GUARDS
            and len(guards) == len(shielded.GUARDS) and set(guards) == shielded.GUARDS,
            'missing, duplicate or unexpected guards')
    stable_stage = _stage(run, 'v7-stable', [lake, 'env', 'lean', 'Tests/WireV7Stable.lean'], 120)
    require(outer['stable'] == {'guards': stable, 'invocation': stable_stage,
                                'source': run.input('lean/Tests/WireV7Stable.lean')}
            and inner['guards'] == guards, 'guard evidence differs')
    outer_dispatch = _stage(run, 'v7-reference', [str(run.origin / handoff.PROBE)], 60, stdin='v7-requests.jsonl')
    inner_dispatch = _stage(run, 'shielded-reference', [str(run.origin / handoff.SHIELDED)], 60,
                            stdin='shielded-requests.jsonl')
    require(outer['probe'] == stages[0]['probe'] and inner['probe'] == stages[0]['shieldedProbe']
            and outer['requests'] == run.file('v7-requests.jsonl')
            and inner['requests'] == run.file('shielded-requests.jsonl')
            and inner['dispatch'] == inner_dispatch, 'probe or dispatch association differs')
    context = audit_tools.Context(run.output, lake, audit, original_directory=run.original, original_root=run.origin)
    outer_required = outer_scenario['v7_mutations']
    inner_required = inner_scenario['v7_mutations']
    require([row['fault'] for row in outer['challenges']] == [f.name for f in v7_mutations.FAULTS]
            and [row['fault'] for row in inner['challenges']] == [f.name for f in v7_shielded_mutations.FAULTS],
            'missing or reordered mutation executions')
    outer_inventory = v7_mutations.verify_outcomes(outer_required, outer['mutationInventory']['planned'],
                                                     outer['challenges'], checked_outer, context=context)
    inner_inventory = v7_shielded_mutations.verify(inner_required, inner['mutationInventory']['planned'],
                                                    inner['challenges'], checked_inner, context=context)
    require(outer['mutationInventory'] == outer_inventory and inner['mutationInventory'] == inner_inventory,
            'mutation inventory differs')
    cases = list(stages)
    cases.extend([outer_dispatch, run.control('v7_reference_controls'), stable_stage])
    receipt_cases = run.receipt['cases']
    index = len(cases)
    _baseline(run, context, receipt_cases[index], checked_outer, v7_mutations.FAULTS,
              v7_mutations.sources(), v7_mutations.assemble, '')
    cases.append(receipt_cases[index])
    for challenge in outer['challenges']:
        cases.append(challenge['execution']['invocation'])
        if 'omission' in challenge:
            cases.append(challenge['omission']['invocation'])
    cases.append(run.control('v7_runner_controls', str(run.original / 'v7-evidence.json')))
    cases.extend([inner_dispatch, _stage(run, 'shielded-guards', [lake, 'env', 'lean', 'Tests/WireV7Shielded.lean'], 120),
                  run.control('v7_shielded_reference_controls')])
    index = len(cases)
    _baseline(run, context, receipt_cases[index], checked_inner, v7_shielded_mutations.FAULTS,
              v7_shielded_mutations.sources(), v7_shielded_mutations.assemble, 'shielded-')
    cases.append(receipt_cases[index])
    for challenge in inner['challenges']:
        cases.append(challenge['execution']['invocation'])
        if 'omission' in challenge:
            cases.append(challenge['omission']['invocation'])
    units = v7_shielded_mutations.context_units(v7_shielded_mutations.sources()['Sites'])
    context_results = {'baseline': ['true', 'true', 'false'], 'wrap': ['true', 'false', 'true']}
    for label, expected in context_results.items():
        name = 'context-' + label
        require((run.output / (name + '.lean')).read_text() == units[label]
                and (run.output / (name + '.stdout.log')).read_text().splitlines() == expected,
                name + ': invalid boundary experiment')
        cases.append(_stage(run, name, [lake, 'env', 'lean', str(run.original / (name + '.lean'))], 30))
    require(inner['contextChallenge'] == context_results, 'context challenge differs')
    cases.append(run.control('v7_shielded_runner_controls', str(run.original / 'shielded-evidence.json')))
    require(compare(cases, receipt_cases), 'missing, reordered or substituted V7 invocation')
    accounting = {'unit': 'mixed qualification checks (not transactions)', 'contractDigest': run.digest,
                  'sourceSha256': run.source, 'evidence': run.file('v7-evidence.json'),
                  'requests': run.file('v7-requests.jsonl'), 'requestSha256ById': outer_hashes,
                  'mutations': outer_inventory, 'probe': outer['probe'],
                  'shielded': {'evidence': run.file('shielded-evidence.json'),
                               'requests': run.file('shielded-requests.jsonl'), 'requestSha256ById': inner_hashes,
                               'mutations': inner_inventory, 'probe': inner['probe']}}
    require(compare(run.receipt['executionAccounting'], accounting), 'V7 accounting differs')
    families = {'v7-reference': len(checked_outer), 'v7-controls': len(outer_controls),
                'v7-mutations': len(outer['challenges']), 'v7-stable': len(stable),
                'v7-literals': next(c['testsRun'] for c in cases if c['label'] == 'v7_reference_controls'),
                'v7-runner-controls': next(c['testsRun'] for c in cases if c['label'] == 'v7_runner_controls'),
                'shielded-reference': len(checked_inner), 'shielded-controls': len(inner_controls),
                'shielded-mutations': len(inner['challenges']), 'shielded-guards': len(guards),
                'shielded-context-fault': 1,
                'shielded-literals': next(c['testsRun'] for c in cases if c['label'] == 'v7_shielded_reference_controls'),
                'shielded-runner-controls': cases[-1]['testsRun']}
    require({k for k in families if k.startswith('v7-')} == set(outer_scenario['required_families'])
            and set(families) == set(inner_scenario['required_families']) and all(families.values())
            and run.receipt['families'] == families and run.receipt['executions'] == sum(families.values()),
            'V7 family accounting differs')
    return families


def verify_transparent(run, prior):
    """The already verified shared gate owns the build, downstream example and audit."""
    report = _json(run, transparent.REPORT)
    predecessor = {**identity(prior.output / 'receipt.json'), 'path': str(prior.original / 'receipt.json')}
    executable = prior.input(handoff.TRANSPARENT)
    transparent.binding(report, prior.context, run.digest, predecessor, executable)
    require(compare(run.input(handoff.TRANSPARENT), executable), 'different transparent executable')
    rows = transparent.corpus.cases()
    require(compare(_rows(run, transparent.REQUESTS), [r['request'] for r in rows]) and
            compare(report['requests'], run.file(transparent.REQUESTS)), 'transparent request corpus differs')
    checked = transparent.compare_rows(rows, _rows(run, 'transparent-reference.stdout.log'))
    require(compare(report['referenceCases'], checked) and compare(report['controls'], transparent.controls(rows, checked))
            and compare(report['caseFamilies'], dict(Counter(r['family'] for r in rows))),
            'transparent retained observations differ')
    guards = (run.output / 'transparent-guards.stdout.log').read_text().splitlines()
    require(report['guards'] == guards == transparent.GUARDS, 'transparent guard inventory differs')
    lake = prior.context['toolchain']['command']
    dispatch = _stage(run, 'transparent-reference', [executable['path']], 60, stdin=transparent.REQUESTS)
    require(compare(report['dispatch'], dispatch), 'foreign transparent dispatch')
    context = audit_tools.Context(run.output, lake, _json(prior, handoff.AUDIT),
                                  original_directory=run.original, original_root=run.origin)
    literal = run.control('v7_transparent_reference_controls')
    cases = [dispatch, _stage(run, 'transparent-guards', [lake, 'env', 'lean', 'Tests/WireV7Transparent.lean'], 120),
             literal]
    receipt_cases = run.receipt['cases']
    require(len(receipt_cases) > len(cases), 'missing transparent invocations')
    baseline = receipt_cases[len(cases)]
    faults = transparent.mutations
    _baseline(run, context, baseline, checked, faults.FAULTS, faults.sources(), faults.assemble, 'transparent-')
    cases.append(baseline)
    cases.extend(transparent.verify_challenges(report, checked, context))
    runner = run.control('v7_transparent_runner_controls', str(run.original / transparent.REPORT), str(prior.original))
    cases.append(runner)
    require(compare(receipt_cases, cases), 'missing, reordered or substituted transparent invocation')
    require(compare(run.receipt['executionAccounting'], transparent.accounting(report, run.file(transparent.REPORT))),
            'transparent accounting differs')
    return transparent.families(report, literal['testsRun'], runner['testsRun'])


def verify(run):
    try:
        return _verify(run)
    except (OSError, KeyError, IndexError, TypeError) as error:
        raise ValueError(f'incomplete or malformed V7 retained evidence: {error}') from error
