"""Experimental mixed accounting gate. No global capability or block admission credit."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import sys

import fees_cases as corpus
import fees_history
import fees_integrity as audit
import fees_mutations as faults
import fees_transparent as boundary
import v7_transparent_qualification as transparent
import integrity
from observations import identity, sha256
from v7_handoff import require
import v7_integrity as kernel
import v7_mutation_audit as proof
import v7_mutations
from v7_reference import compare
import zip219_qualification as zip219

ROOT = Path(__file__).resolve().parents[1]
GATE = 'fees-nsm'
PROBE = 'lean/.lake/build/bin/fees_nsm_probe'
EXAMPLE = 'examples/downstream/.lake/build/lib/lean/FeesNsm.olean'
AUDIT = 'fees-integrity.json'
PINS = {
    'zip-0233.md': '7ff27d5df2f87ed694e759041f95e983e5cfa4d6bc4a5ae11a9f5f7175da924c',
    'zip-0235.md': '02ce57d0f3877a8224e84fa353a403c39e54ff39d93ec0ddd071deff2e55591a',
    'zip-0236.rst': '2962f79b55392d28c7df01e444209e532b8ddd96ad30a60ebb2e43fcbdb9ff4b',
    'zip-0237.md': 'fae0e26ebcc595d36b4f3bedc0636248eb068e7b27ba6b93ceb8b4f538f5143f',
    'zip-1018.md': '4dbba884ca85aa580e2cefba0a51ac5d91a7379357f6e43ee5a084f943634500',
    'zip-2002.rst': '3916a2ddd8a322166a7c76abd6ce5112a2eb95fb849883e68c1e81f9f20da3c1',
}


def scenario():
    model = json.loads((ROOT / 'requirements/model.json').read_bytes())
    row, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-fees']
    require(row['mode'] == 'investigative' and row['upgrades'] == ['experimental'] and
            row['owner'] == audit.OWNER, 'nonexperimental accounting scope')
    require(identity(corpus.FIXTURE)['sha256'] == row['fees_requests_sha256'], 'unreviewed accounting corpus')
    v7_mutations.verify_selection(row['fees_mutations'], v7_mutations.plan(faults.FAULTS), 'planned')
    return row


def context():
    binding = zip219.context()
    manifest = json.loads(Path(binding['normative'][1]['path']).read_bytes())
    for name, digest in PINS.items():
        info = identity(ROOT / 'atlas/source/zcash-zips-source/zips' / name)
        entry, = [r for r in manifest['files'] if r['path'] == 'zips/' + name]
        require(info['sha256'] == entry['sha256'] == digest, f'wrong draft: {name}')
        binding['normative'].append(info)
    binding['inventory'] = identity(corpus.FIXTURE)
    binding['auditTool'] = identity(Path(audit.__file__))
    return binding


def commands(lake, digest):
    return {
        'fees-build': (ROOT / 'lean', [lake, 'build', kernel.FACADE, 'fees_nsm_probe',
                       'Tests.FeesCoinbase', 'Tests.HistoricalNu7Accounting',
                       'Zcash.Meta.V7IntegrityAudit', 'Zcash.Meta.IntegrityExport', *kernel.STABLE]),
        'fees-downstream': (ROOT / 'examples/downstream', [lake, 'build', 'FeesNsm']),
        'fees-contract': (ROOT, [sys.executable, '-B', 'tools/zpoon.py', '--expected-contract-digest', digest, 'check']),
    }


def outputs():
    return {path: identity(ROOT / path, executable=path == PROBE) for path in (PROBE, EXAMPLE)}


def build_context(output, report, binding):
    require(compare(report['context'], binding) and report['buildOutputs'] == outputs(), 'foreign accounting build')
    digest = integrity.read_contract(ROOT / 'requirements/current-contract.json')['digest']
    require(report['contractDigest'] == digest, 'foreign contract')
    lake = binding['toolchain']['command']
    for (label, (cwd, cmd)), stage in zip(commands(lake, digest).items(), report['stages'], strict=True):
        zip219.verify_stage(output, stage, label, cwd, cmd)
    require(f'integrity contract {digest} (external expectation checked)' in
            (output / 'fees-contract.stdout.log').read_text().splitlines(), 'missing contract success')
    require(report['audit'] == identity(output / AUDIT), 'changed accounting audit')
    audited = json.loads((output / AUDIT).read_bytes())
    audit.validate(audited, binding)
    return proof.Context(output, lake, audited)


def qualify_history(directory, digest):
    receipt = json.loads((directory / 'receipt.json').read_bytes())
    evidence = directory / 'zip219-evidence.json'
    require(receipt['gate'] == zip219.GATE and receipt['status'] == 'passed' and
            identity(evidence) in receipt['artifacts'] and sorted(receipt['families']) ==
            sorted(zip219.scenario()['required_families']) and all(receipt['families'].values()),
            'missing current ZIP 219 qualification')
    report = json.loads(evidence.read_bytes())
    require(report['contractDigest'] == digest, 'ZIP 219 used a different accounting contract')
    ctx = zip219.verify_build(directory, report, zip219.context())
    zip219.verify_dispatch(directory, report)
    zip219.verify_mutations(directory, report, ctx)
    return identity(directory / 'receipt.json')


def compare_rows(rows, responses):
    corpus.validate_inventory(rows)
    result = []
    for row, actual in zip(rows, responses, strict=True):
        require(compare(row['expected'], actual), f"{row['id']}: different source, flow, stage or accounting result")
        result.append({**row, 'actual':actual})
    return result


def dispatch(output, name, requests, cases, *, probe=PROBE):
    from qualification import run_process
    path = output / f'{name}-requests.jsonl'
    with path.open('x') as stream:
        for request in requests:
            stream.write(json.dumps(request, separators=(',', ':')) + '\n')
    _, stdout, _ = run_process(ROOT / 'lean', output, name, [str(ROOT / probe)], cases, timeout=60, stdin=path)
    cases[-1]['cwd'] = str(ROOT / 'lean')
    return zip219.read_rows(Path(stdout))


def retained(output, name, stage, requests, *, probe=PROBE):
    zip219.verify_stage(output, stage, name, ROOT / 'lean', [str(ROOT / probe)])
    path = output / f'{name}-requests.jsonl'
    require(stage['stdin'] == identity(path) and compare(zip219.read_rows(path), requests), 'substituted accounting requests')
    return zip219.read_rows(output / f'{name}.stdout.log')


def profile_inputs(rows):
    good = next(row for row in rows if row['id'] == 'bound-reissue-600-parent-100')
    raw = (ROOT / zip219.preservation.PROFILE).read_bytes()
    altered = raw.replace(b'"nsmReissuanceHeight": 600', b'"nsmReissuanceHeight": 601')
    expected = json.loads(raw)
    expected['consensus']['nu7']['nsmReissuanceHeight'] = 601
    require(raw != altered and json.loads(altered) == expected and good['expected']['additional'] == '1',
            'profile control must isolate the H600 reissuance boundary')
    stale = deepcopy(good['request'])
    stale['context']['profile'] = stale['funding']['cut']['profile'] = zip219.preservation.native.digest(altered)
    return raw, altered, [good['request'], stale], [good['expected'], {'error': 'context'}]


def launch_profiles(output, rows, cases, artifacts):
    from qualification import run_process
    raw, altered, requests, _ = profile_inputs(rows)
    directory = output / 'profile-launch'
    cwd = directory / 'lean'
    cwd.mkdir(parents=True)
    profile = directory / zip219.preservation.PROFILE
    profile.parent.mkdir()
    inputs = directory / 'requests.jsonl'
    inputs.write_text(''.join(json.dumps(q) + '\n' for q in requests))
    stages = []
    for name, data in (('original', raw), ('altered', altered), ('restored', raw)):
        profile.write_bytes(data)
        before = sha256(profile)
        run_process(cwd, output, 'fees-profile-' + name, [str(ROOT / PROBE)], cases,
                    timeout=60, stdin=inputs, check=name != 'altered')
        require(sha256(profile) == before, 'profile changed during launch')
        cases[-1].update(cwd=str(cwd), profileSha256=before)
        stages.append(cases[-1])
        if name == 'altered':
            profile.replace(directory / 'altered.json')
    artifacts.extend((identity(profile), identity(directory / 'altered.json')))
    return stages


def verify_profiles(output, rows, stages):
    raw, altered, requests, expected = profile_inputs(rows)
    directory = output / 'profile-launch'
    path = directory / zip219.preservation.PROFILE
    changed = directory / 'altered.json'
    inputs = directory / 'requests.jsonl'
    require(path.read_bytes() == raw and changed.read_bytes() == altered and
            compare(zip219.read_rows(inputs), requests), 'substituted profile control inputs')
    pin = zip219.research_profile(path)['sha256']
    try:
        zip219.research_profile(changed)
    except ValueError as exc:
        require(str(exc) == 'wrong research base', 'unexpected profile check failure')
    else:
        raise ValueError('gate accepted changed research base')
    for name, stage in zip(('original', 'altered', 'restored'), stages, strict=True):
        label = 'fees-profile-' + name
        out, err = (output / f'{label}.{stream}.log' for stream in ('stdout', 'stderr'))
        drift = name == 'altered'
        require(compare(stage, {
            'label': label, 'command': [str(ROOT / PROBE)], 'cwd': str(directory / 'lean'),
            'profileSha256': sha256(changed) if drift else pin, 'stdin': identity(inputs),
            'stdout': identity(out), 'stderr': identity(err), 'exitCode': 1 if drift else 0,
            'timeoutSeconds': 60, 'timedOut': False}), f'{label}: substituted profile launch')
        if drift:
            require(not out.stat().st_size and 'configured-regtest-nu7 profile identity mismatch' in err.read_text(),
                    'altered profile did not stop at identity checking')
        else:
            require(compare(zip219.read_rows(out), expected) and
                    err.read_text() == f'fees baseSha256={pin} boundOverrides=activation,maxSubsidy\n',
                    f'{label}: incorrect H600 response, stale label or runtime policy')


def transport_sequence(rows):
    # Keep every malformed JSON value between two useful, identical successes
    # in a single process, independently of the frozen inventory's order.
    positive = next(r for r in rows if r['id'] == 'bound-legacy-mixed')
    sequence = [positive]
    for row in rows:
        if row['expected'] == {'error': 'transport'}:
            sequence.extend((row, positive))
    require(len(sequence) > 1 and positive['expected'].get('scope') == 'conditional-accounting',
            'missing transport witnesses or healthy control')
    return [r['request'] for r in sequence], [r['expected'] for r in sequence]


def continuation(rows):
    # The same parent is used before and after a late settlement failure. A
    # previous successful proposal is not an allowed input, even at this cut.
    by_id = {r['id']:r for r in rows}
    good = by_id['bound-witness-a']
    failed = by_id['bound-invalid-pool']
    same = deepcopy(good['request'])
    same['balances'] = failed['request']['balances']
    # Reuse that low balance with an affordable sequence and no changed cut.
    healthy = deepcopy(same)
    healthy['transactions'][3]['source'] = good['request']['transactions'][1]['source']
    expected = corpus.ref.observe(healthy)
    require(expected.get('scope') == 'conditional-accounting' and same == failed['request'],
            'continuation must isolate a late installed-pool failure')
    replay = {**healthy, 'proposal':good['expected']}
    return [healthy, same, replay, healthy], [expected, {'error':'pools'}, {'error':'transport'}, expected]


def controls(rows, report, ctx, required, *, check_context=build_context):
    detections = []
    def reject(name, check):
        try:
            check()
        except ValueError as exc:
            detections.append({'name':name, 'detection':str(exc)})
        else:
            raise ValueError(f'{name}: evidence substitution survived')
    by_id = {r['id']:i for i,r in enumerate(rows)}
    reject('omit-rounding-family', lambda: corpus.validate_inventory([r for r in rows if r['family'] != 'rounding-byte']))
    for name, donor in [('same-total-order','bound-reordered-occurrences'), ('same-size-source','same-size-same-fee')]:
        candidate = list(rows)
        original, other = by_id['bound-witness-a'], by_id[donor]
        require(rows[original]['expected']['grossFees'] == rows[other]['expected']['grossFees'] and
                rows[original]['request'] != rows[other]['request'], 'invalid substitution control')
        candidate[original] = {**rows[original], 'request': rows[other]['request']}
        reject(name, lambda: corpus.validate_inventory(candidate))
    changed = deepcopy(rows)
    changed[by_id[faults.A]]['expected']['childReserve'] = '114'
    reject('candidate-generated-expectation', lambda: corpus.validate_inventory(changed))
    responses = [r['actual'] for r in report['referenceCases']]
    for name in ('opposite-fees','wrong-previous','wrong-span','omitted-occurrence','false-completion'):
        altered = deepcopy(responses)
        a = altered[by_id[faults.A]]
        if name == 'opposite-fees':
            a['rows'][1]['fee'],a['rows'][2]['fee'] = '0','2'
        elif name == 'wrong-previous':
            txs = a['request']['transactions']
            txs[1]['previous'],txs[2]['previous'] = txs[2]['previous'],txs[1]['previous']
        elif name == 'wrong-span':
            a['rows'][3]['deltas'][0][3] = '18'
        elif name == 'omitted-occurrence':
            a['rows'].pop()
        else:
            a['scope'] = 'complete'
        reject(name, lambda: compare_rows(rows, altered))
    for key in ('sourceSha256','profile','toolchain','contract'):
        changed = {**report, 'context':{**report['context'],key:None}}
        reject('stale-'+key, lambda: check_context(ctx.directory, changed, ctx.audit['binding']))
    for name in ('missing-mutation','duplicate-mutation','stale-compilation','changed-response'):
        changed = deepcopy(report['mutations'])
        outcome = changed['outcomes'][0]
        if name == 'missing-mutation':
            changed['outcomes'].pop()
        elif name == 'duplicate-mutation':
            changed['outcomes'][-1] = outcome
        elif name == 'stale-compilation':
            outcome['execution']['invocation']['experimentSha256'] = '0'*64
        else:
            outcome['response'] = {'error':'framing'}
        reject(name, lambda: faults.verify(ctx, rows, required, changed))
    return detections


def verify(output, report, binding, selected):
    ctx = build_context(output, report, binding)
    rows = corpus.cases()
    replies = retained(output, 'fees', report['dispatch'], [r['request'] for r in rows])
    require(compare(compare_rows(rows, replies), report['referenceCases']), 'substituted accounting transcripts')
    paired = report['transparentBoundary']
    prior = Path(paired['shieldedReceipt']['path']).parent
    receipt, probe, _, _ = transparent.shared_build(ROOT, prior, report['contractDigest'])
    require(paired['shieldedReceipt'] == receipt and paired['probe'] == probe, 'foreign transparent fee build')
    queries = boundary.queries(rows)
    projections = retained(output, boundary.LABEL, paired['dispatch'], queries, probe=transparent.handoff.TRANSPARENT)
    require(compare(boundary.check(rows, queries, projections, replies), paired['observations']),
            'substituted transparent fee boundary')
    require(compare(corpus.model_cases(), report['models']), 'missing literal model')
    verify_profiles(output, rows, report['profileLaunches'])
    requests, expected = transport_sequence(rows)
    require(compare(retained(output, 'fees-transport', report['transport'], requests), expected),
            'missing or substituted malformed request or healthy neighbor')
    require(dict(Counter(r['family'] for r in rows)) == report['caseFamilies'], 'wrong accounting family coverage')
    retry, expected = continuation(rows)
    require(compare(retained(output, 'fees-continuation', report['continuation'], retry), expected),
            'failed proposal affected the same-parent continuation')
    legacy = report['legacy']
    require(report['zip219'] == qualify_history(Path(legacy['preservationDirectory']), report['contractDigest']),
            'wrong legacy preservation receipt')
    fees_history.verify(ROOT, output, ROOT / PROBE, legacy)
    required = selected['fees_mutations']
    inventory = faults.verify(ctx, rows, required, report['mutations'])
    require(compare(controls(rows, report, ctx, required), report['controls']), 'substituted detection inventory')
    return inventory


def run(root, output, arguments):
    from qualification import run_process, run_unittest_controls
    require(root == ROOT, 'wrong accounting tree')
    selected, binding = scenario(), context()
    partial = arguments.partial_qualification
    cases, artifacts = partial.cases, partial.artifacts
    partial.report = lambda: {'component':GATE}
    lake, digest = binding['toolchain']['command'], arguments.expected_contract_digest
    require(digest == integrity.read_contract(root / 'requirements/current-contract.json')['digest'],
            'wrong independently selected accounting contract')
    shared = arguments.shielded_output.resolve(strict=True)
    predecessor, executable, _, _ = transparent.shared_build(root, shared, digest)
    artifacts.append(executable)
    literal_counts, tests, _ = run_unittest_controls(root, output, gate=GATE,
        tests=('fees_reference_controls.py',), family='fees-reference-controls')
    cases.extend(tests)
    stages = []
    for label, (cwd, command) in commands(lake, digest).items():
        run_process(cwd, output, label, command, cases, timeout=1200)
        cases[-1]['cwd'] = str(cwd)
        stages.append(cases[-1])
    audit_path = output / AUDIT
    audit_path.write_text(json.dumps(audit.audit(binding), sort_keys=True, separators=(',', ':'))+'\n')
    report = {'context':binding, 'contractDigest':digest, 'buildOutputs':outputs(),
              'stages':stages, 'audit':identity(audit_path)}
    artifacts.extend([report['audit'], *report['buildOutputs'].values()])
    ctx = build_context(output, report, binding)
    rows = corpus.cases()
    hashes = corpus.validate_inventory(rows)
    report['profileLaunches'] = launch_profiles(output, rows, cases, artifacts)
    verify_profiles(output, rows, report['profileLaunches'])
    queries = boundary.queries(rows)
    projections = dispatch(output, boundary.LABEL, queries, cases, probe=transparent.handoff.TRANSPARENT)
    paired = {'shieldedReceipt': predecessor, 'probe': executable, 'dispatch': cases[-1]}
    responses = dispatch(output, 'fees', (r['request'] for r in rows), cases)
    paired['observations'] = boundary.check(rows, queries, projections, responses)
    report['transparentBoundary'] = paired
    report.update(dispatch=cases[-1], referenceCases=compare_rows(rows, responses), models=corpus.model_cases(),
                  caseFamilies=dict(Counter(r['family'] for r in rows)))
    requests, expected = transport_sequence(rows)
    require(compare(dispatch(output, 'fees-transport', requests, cases), expected), 'transport sequence mismatch')
    report['transport'] = cases[-1]
    retry, expected = continuation(rows)
    require(compare(dispatch(output,'fees-continuation',retry,cases),expected), 'continuation mismatch')
    report['continuation'] = cases[-1]
    prior = arguments.zip219_output.resolve(strict=True)
    report['zip219'] = identity(prior / 'receipt.json')
    report['legacy'] = fees_history.run(root, output, ROOT / PROBE, cases, prior)
    required = selected['fees_mutations']
    report['mutations'] = faults.run(ctx, rows, cases, artifacts, required)
    report['controls'] = controls(rows, report, ctx, required)
    evidence = output / 'fees-evidence.json'
    evidence.write_text(json.dumps(report, sort_keys=True, separators=(',', ':'))+'\n')
    sealed = identity(evidence)
    artifacts.append(sealed)
    inventory = verify(output, json.loads(evidence.read_bytes()), binding, selected)
    families = {**literal_counts, 'fees-reference':len(rows), 'fees-models':len(report['models']),
                'fees-transparent-boundary':len(paired['observations']),
                'fees-transport':len(requests), 'fees-profile':len(report['profileLaunches']),
                'fees-history':len(report['legacy']['observations']), 'fees-continuation':len(retry),
                'fees-mutations':len(inventory['executed']), 'fees-controls':len(report['controls']),
                'fees-source-only':1,
                'fees-omission':sum('omission' in row for row in report['mutations']['outcomes'])}
    require(sorted(families) == sorted(selected['required_families']) and all(families.values()),
            'wrong or empty accounting families')
    require(binding == context(), 'accounting source or toolchain changed during qualification')
    for case in cases:
        artifacts.extend(case[k] for k in ('stdin','stdout','stderr') if k in case)
    for item in artifacts:
        require(item == identity(Path(item['path'])), f"changed accounting artifact: {item['path']}")
    partial.execution_accounting = {'unit':'experimental fee and reserve observations',
        'sourceSha256':binding['sourceSha256'], 'contractDigest':digest, 'requestSha256ById':hashes,
        'transparentBoundary': paired,
        'audit':report['audit'], 'evidence':sealed, 'mutations':inventory, 'probe':report['buildOutputs'][PROBE]}
    return families, cases, artifacts
