"""Qualify the transparent projection against the shared audited V7 build."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path

from observations import canonical_hash, identity
import v7_handoff as handoff
import v7_mutation_audit as proof
import v7_mutations
import v7_qualification as envelope
from v7_qualification import require
import v7_transparent_cases as corpus
import v7_transparent_mutations as mutations
import v7_transparent_reference as oracle

ROOT = Path(__file__).resolve().parents[1]
GATE = 'v7-transparent'
REPORT = 'transparent-evidence.json'
REQUESTS = 'transparent-requests.jsonl'
GUARDS = ['transparent-' + name for name in '''writer-mixed writer-empty writer-short-legacy writer-short-pq
writer-wrong-kind writer-extra-auth writer-missing-auth writer-missing-lock writer-surplus-lock writer-surplus-auth
writer-empty-info writer-zero-extra writer-unknown-info writer-i64-low writer-i64-high writer-i64-underflow
writer-i64-overflow hash-width-short hash-width-exact hash-width-long index-last index-overflow callback-exact
callback-overrun callback-bytes callback-bound supplied-kind-match supplied-kind-mismatch supplied-outpoint-mismatch
money-negative money-max money-over pq-null pq-nonnull outputs-shared-ordinals outputs-local-indices local-legacy-values
local-pq-pair local-pq-value local-legacy-variant local-pq-variant local-coinbase-inputs local-noncoinbase-inputs'''.split()]


def scenario():
    model = json.loads((ROOT / 'requirements/model.json').read_bytes())
    row, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-v7-transparent']
    require(row['mode'] == 'investigative' and row['upgrades'] == ['experimental'] and
            row['owner'] == proof.TRANSPARENT.rstrip('.'), 'nonexperimental transparent scope')
    require(identity(corpus.REQUESTS)['sha256'] == row['v7_requests_sha256'], 'unreviewed transparent corpus')
    require(row['v7_mutations'] == v7_mutations.plan(mutations.FAULTS), 'wrong transparent fault selection')
    return row


def compare_rows(rows, responses):
    hashes = corpus.validate_inventory(rows)
    envelope.validate_responses(rows, responses)
    checked = []
    for row, actual in zip(rows, responses, strict=True):
        expected = oracle.observe(row['request'])
        require(oracle.compare(expected, actual), f"{row['id']}: transparent observation mismatch")
        checked.append({**row, 'requestSha256': hashes[row['id']], 'expected': expected, 'actual': actual})
    return checked


def controls(rows, checked):
    """Keep the receiving occurrence's absolute coordinates for byte substitutions."""
    actual = {r['id']: r['actual'] for r in checked}
    result = []
    for family in sorted({r['family'] for r in rows}):
        subset = [r for r in rows if r['family'] != family]
        result.append(envelope.rejected('omit-' + family, 'inventory mismatch', lambda: corpus.validate_inventory(subset)))
    result.append(envelope.rejected('duplicate', 'inventory mismatch',
                                    lambda: corpus.validate_inventory([rows[1], *rows[1:]])))
    for name in ('occurrence', 'effect', 'auth', 'delta', 'reorder', 'kind', 'ordinal', 'local-index',
                 'prefix', 'opaque', 'replay', 'unsupported'):
        key = 'opaque' if name == 'unsupported' else 'mixed'
        changed = deepcopy(actual[key])
        target = changed['transparent']
        donor = actual['mixed-other']['transparent']
        if name == 'occurrence':
            changed['transparent'] = donor
        elif name == 'effect':
            target['outputs'][-1]['commitment'][2] = donor['outputs'][-1]['commitment'][2]
        elif name == 'auth':
            target['pqInputs'][0]['auth']['scriptSig'][2] = donor['pqInputs'][0]['auth']['scriptSig'][2]
        elif name == 'delta':
            target['balance'] = donor['balance']
        elif name == 'reorder':
            a, b = [i['auth']['scriptSig'] for i in target['pqInputs'][:2]]
            a[2], b[2] = b[2], a[2]
        elif name == 'kind':
            out = target['outputs'][-1]
            for field in ('format', 'scheme', 'commitment'):
                del out[field]
            end = out['span'][1]
            out.update(kind='legacy', scriptLength=[str(int(end) - 1), end, '00'], scriptPubKey=[end, end, ''])
        elif name == 'ordinal':
            target['outputs'][-1]['ordinal'] = target['outputs'][-1]['index']
        elif name == 'local-index':
            target['pqInputs'][0]['index'] = str(len(target['inputs']))
        elif name == 'prefix':
            target['counts'][2][2] = '00'
        elif name == 'opaque':
            changed['opaque'].pop()
        elif name == 'replay':
            changed['reconstructed'] = changed['reconstructed'][:-2]
        else:
            changed['transparent'] = actual['absent']['transparent']
        require(not oracle.compare(actual[key], changed), 'accepted transparent substitution: ' + name)
        result.append({'id': name, 'case': key, 'poisonSha256': canonical_hash(changed), 'rejected': True})
    return result


def binding(report, context, digest, predecessor, probe):
    require(report['source'] == envelope.SOURCE and report['zip'] == envelope.ZIP and
            report['zip273'] == handoff.ZIP273 and report['productionComparison'] == 'unavailable for selected draft',
            'wrong transparent provenance')
    require(oracle.compare(report['context'], context) and report['contractDigest'] == digest and
            oracle.compare(report['shieldedReceipt'], predecessor), 'foreign transparent handoff')
    require(oracle.compare(report['probe'], probe), 'foreign transparent probe')


def verify_challenges(report, checked, context):
    required = scenario()['v7_mutations']
    challenges = report['challenges']
    require([r['fault'] for r in challenges] == [r['fault'] for r in required], 'wrong transparent mutation order')
    selection = mutations.verify(required, report['mutationInventory']['planned'], challenges, checked, context=context)
    require(oracle.compare(report['mutationInventory'], selection), 'wrong transparent mutation inventory')
    invocations = []
    for row in challenges:
        invocations.append(row['execution']['invocation'])
        if 'omission' in row:
            require('transparent-' + row['fault'] in proof.OMISSIONS, 'unexpected transparent proof omission')
            invocations.append(row['omission']['invocation'])
    return invocations + mutations.verify_source(context, report['sourceChallenge'])


def accounting(report, evidence):
    return dict(unit='mixed qualification checks (not transactions)', sourceSha256=report['context']['sourceSha256'],
                contractDigest=report['contractDigest'], evidence=evidence, probe=report['probe'], requests=report['requests'],
                requestSha256ById={r['id']: r['requestSha256'] for r in report['referenceCases']},
                mutations=report['mutationInventory'], shieldedReceipt=report['shieldedReceipt'])


def families(report, literals, runner):
    counts = {'transparent-reference': len(report['referenceCases']), 'transparent-controls': len(report['controls']),
              'transparent-guards': len(report['guards']), 'transparent-mutations': len(report['challenges']),
              'transparent-source-fault': sum(not oracle.compare(before, after) for before, after in zip(
                  report['sourceChallenge']['baseline']['responses'],
                  report['sourceChallenge']['mutant']['responses'], strict=True)),
              'transparent-literals': literals, 'transparent-runner-controls': runner}
    require(set(counts) == set(scenario()['required_families']) and all(counts.values()), 'transparent families differ')
    return counts


def shared_build(root, prior, digest):
    """Authenticate the same audited probe for projection and fee qualification."""
    predecessor = identity(prior / 'receipt.json')
    receipt = json.loads((prior / 'receipt.json').read_bytes())
    outer = json.loads((prior / 'v7-evidence.json').read_bytes())
    audit = json.loads((prior / handoff.AUDIT).read_bytes())
    stages = outer['handoff']
    require(receipt['gate'] == 'v7-shielded' and receipt['status'] == 'passed' and receipt['failure'] is None
            and receipt['executionAccounting']['evidence'] == identity(prior / 'v7-evidence.json')
            and receipt['cases'][:len(stages['stages'])] == stages['stages'] and stages['contractDigest'] == digest,
            'expected the shared V7 build and selected contract')
    sealed = handoff.context(root)
    handoff.verify(root, prior, stages, sealed, audit, outer['probe'])
    executable = identity(root / handoff.TRANSPARENT, executable=True)
    require(stages['stages'][0]['transparentProbe'] == executable, 'unbound transparent executable')
    return predecessor, executable, stages, audit


def run(root, output, arguments):
    from qualification import run_process, run_unittest_controls
    require(root == ROOT, 'wrong transparent source tree')
    partial = arguments.partial_qualification
    partial.report = lambda: {'component': GATE}
    cases, artifacts = partial.cases, partial.artifacts
    prior = arguments.shielded_output.resolve(strict=True)
    digest = arguments.expected_contract_digest
    predecessor, executable, stages, audit = shared_build(root, prior, digest)
    sealed = stages['context']
    lake = sealed['toolchain']['command']
    required = scenario()['v7_mutations']
    artifacts.extend([executable, *sealed['normative']])
    artifacts.extend(identity(path) for path in (
        Path(__file__), Path(corpus.__file__), Path(oracle.__file__), Path(mutations.__file__), corpus.REQUESTS,
        root / 'lean/Zcash/Runtime/WireV7/TransparentProbe.lean', root / 'lean/Tests/WireV7Transparent.lean',
        root / 'examples/downstream/V7Transparent.lean', root / 'tests/v7_transparent_reference_controls.py',
        root / 'tests/v7_transparent_runner_controls.py', *sorted((root / 'lean/Zcash/Transaction/V7/Transparent').glob('*.lean'))))
    rows = corpus.cases()
    corpus.validate_inventory(rows)
    requests = output / REQUESTS
    with requests.open('x') as stream:
        for row in rows:
            stream.write(json.dumps(row['request'], separators=(',', ':')) + '\n')
    request_id = identity(requests)
    require(request_id['bytes'] <= 16 * 1024 * 1024, 'transparent batch too large')
    _, stdout, _ = run_process(root, output, 'transparent-reference', [executable['path']], cases, timeout=60, stdin=requests)
    dispatch = cases[-1]
    require(dispatch['stdin'] == request_id, 'transparent dispatch changed')
    checked = compare_rows(rows, [json.loads(line) for line in Path(stdout).read_text().splitlines()])
    poisons = controls(rows, checked)
    transcript, _, _ = run_process(root / 'lean', output, 'transparent-guards',
                                  [lake, 'env', 'lean', 'Tests/WireV7Transparent.lean'], cases, timeout=120)
    guards = transcript.splitlines()
    require(guards == GUARDS, f'incomplete transparent guards: {guards}')

    def tests(label, *args):
        file = f'v7_transparent_{label}_controls.py'
        _, runs, _ = run_unittest_controls(root, output, gate=GATE, tests=(file,), family=label, script_args={file: args})
        cases.extend(runs)
        return runs[0]['testsRun']

    literals = tests('reference')
    context = proof.Context(output, lake, audit)
    selection, challenges = mutations.run(context, checked, cases, artifacts, required)
    source = mutations.run_source(context, cases, artifacts)
    report = dict(source=envelope.SOURCE, zip=envelope.ZIP, zip273=handoff.ZIP273, context=sealed,
                  contractDigest=digest, shieldedReceipt=predecessor, probe=executable, requests=request_id,
                  dispatch=dispatch, productionComparison='unavailable for selected draft', referenceCases=checked,
                  caseFamilies=dict(Counter(r['family'] for r in rows)), guards=guards, controls=poisons,
                  mutationInventory=selection, challenges=challenges, sourceChallenge=source)
    path = output / REPORT
    with path.open('x') as stream:
        json.dump(report, stream, sort_keys=True, separators=(',', ':'))
        stream.write('\n')
    evidence = identity(path)
    artifacts.append(evidence)
    runner = tests('runner', str(path), str(prior))
    require(predecessor == identity(prior / 'receipt.json') and stages['stages'][2]['audit'] == identity(prior / handoff.AUDIT)
            and sealed == handoff.context(root), 'changed shared V7 evidence or source')
    for invocation in cases:
        artifacts.extend(invocation[key] for key in ('stdin', 'stdout', 'stderr') if key in invocation)
    for item in artifacts:
        require(identity(Path(item['path'])) == item, 'changed transparent artifact: ' + item['path'])
    partial.execution_accounting = accounting(report, evidence)
    return families(report, literals, runner), cases, artifacts
