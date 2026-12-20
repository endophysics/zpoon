"""Deterministic original-block qualification and detached evidence consumption."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
import os
import re
import subprocess
import sys
import tomllib

import integrity
import orchard_action_reference as action
import sapling_reference as sapling
from observations import canonical_hash, sha256
from qualification_concurrency import mutation_jobs
from review_transport import archive_files, require
from v7_digest_json import encoded, equal, load, loads
from v7_digest_qualification import toolchain
import v7_block_cases as corpus
import v7_block_reference as reference
import v7_block_overlap as overlap
import v7_block_mutations as mutations
import v7_block_proofs as proofs
import v7_block_review as review

ROOT = Path(__file__).resolve().parents[1]
GATE = 'v7-block'
CONTROLS = 'fixtures/v7-block/controls.json'
PROFILE = overlap.PROFILE
ROUTES = ('pure', 'staged', 'local')
FAULTS = ('missing', 'surplus', 'width', 'reordered', 'foreign', 'ordinal', 'role', 'falseDigest')
AUDIT_CASES = ('opaque-late', 'late-bad-payload', 'late-transaction-truncated', 'late-old-truncated',
               'late-old-admission', 'count-budget', 'infeasible-count', 'payload-budget',
               'infeasible-count-low-budget', 'zero-count-computed', 'zero-count-exact-suffix',
               'prefix-computed-malformed', 'unsupported-then-truncated', 'unsupported-then-bad-payload')
CONTROL_TESTS = ('test_audit_rejects_any_exchange', 'test_complete_comparison_rejects_manifest_substitution',
                 'test_count_preserving_family_drop_is_rejected', 'test_false_digest_is_not_accepted_as_truth',
                 'test_owner_and_decoder_substitutions', 'test_resolver_transport_requires_exact_process_failure',
                 'test_stage_and_receipt_substitutions',
                 'test_strict_json_rejects_duplicate_fields')


def _check_cases(rows, controls):
    require(rows and all(type(i) is str and type(f) is str and type(q) is dict and q.get('id') == i
                         for i, f, q in rows) and len({i for i, _, _ in rows}) == len(rows),
            'invalid case inventory')
    require(equal(controls['cases'], [[i, f] for i, f, _ in rows]) and
            controls['canonical_case_json_sha256'] == canonical_hash(rows), 'different selected cases or families')


def selection(root):
    controls = load(root / CONTROLS)
    model = load(root / 'requirements/model.json')
    scenarios = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-v7-block']
    require(len(scenarios) == 1 and sha256(root / CONTROLS) == scenarios[0]['block_controls_sha256'],
            'wrong block controls identity')
    rows = corpus.cases()
    _check_cases(rows + corpus.transport_cases(rows), controls)
    expected_mutations = [{'fault': name, 'kind': 'behavioral-kill', 'witness': challenge, 'preserved': positive}
                          for name, (_, _, _, challenge, positive) in mutations.FAULTS.items()]
    expected_mutations.append({'fault': 'combined-input-width', 'kind': 'expected-proof-failure',
                               'witness': 'fixed-witness-rejected', 'preserved': 'fixed-witness-positive'})
    require(equal(scenarios[0]['block_mutations'], expected_mutations), 'wrong block mutation selection')
    return rows


def selected(root, contract_digest, executables, vendor):
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    require(contract['digest'] == contract_digest and re.fullmatch(r'[0-9a-f]{64}', contract_digest), 'wrong contract')
    claims = [c for c in contract['claims'] if c['rule'] == 'rule:transaction:experimental-v7-block']
    require(claims and all(set(c['axioms']) <= {'Classical.choice', 'propext', 'Quot.sound'} for c in claims), 'invalid block claims')
    require(type(executables) is dict and set(executables) == set(review.EXECUTABLES), 'wrong executable inventory')
    for value in executables.values():
        require(type(value) is dict and set(value) == {'bytes', 'sha256'} and type(value['bytes']) is int and value['bytes'] > 0 and
                type(value['sha256']) is str and re.fullmatch(r'[0-9a-f]{64}', value['sha256']), 'invalid executable identity')
    return {'sourceSha256': canonical_hash(review.sources(root, vendor)), 'contractDigest': contract_digest, 'executables': executables,
            'inputs': {name: review.content(root / name) for name in (*review.EXTRA, PROFILE, CONTROLS)},
            'claims': {c['declaration']: canonical_hash(c) for c in claims}, 'zipRevision': review.PIN}


def validate_tools(root, tools):
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    require(type(tools) is dict and set(tools) == {'version', 'lean', 'sysroot', 'lake', 'python', 'pythonVersion'} and
            type(tools['version']) is str and pin['source_commit'] in tools['version'] and pin['release'].lstrip('v') in tools['version'] and
            all(type(tools[k]) is str and re.fullmatch(r'[0-9a-f]{64}', tools[k]) for k in ('lean', 'sysroot', 'lake', 'python')) and
            type(tools['pythonVersion']) is str and re.fullmatch(r'3\.\d+\.\d+', tools['pythonVersion']), 'wrong toolchain')


def payload(rows):
    return b''.join(encoded(dict(q, shaRows=reference.sha_rows(q))) for _, _, q in rows)


def frames(path):
    data = path.read_bytes()
    require(data.endswith(b'\n') and all(data.splitlines()), 'invalid JSONL frames')
    return [loads(line) for line in data.splitlines()]


def _compare(expected, observed):
    require(type(observed) is list and len(expected) == len(observed), 'incomplete response inventory')
    for wanted, actual in zip(expected, observed, strict=True):
        require(equal(wanted, actual), wanted['id'] + ': independently derived block differs')


def compare(rows, observed):
    _compare([reference.expected(q) for _, _, q in rows], observed)


def challenge(rows, observations):
    expected = [reference.expected(q) for _, _, q in rows]
    _compare(expected, observations)
    def rejected(label, candidate):
        try:
            _compare(expected, candidate)
        except (ValueError, KeyError, TypeError, IndexError):
            return label
        raise ValueError('accepted ' + label)
    require(len(rows) > 2, 'insufficient comparator witnesses')
    controls = [rejected('omitted', observations[1:]), rejected('extra', observations + observations[:1]),
                rejected('reordered', [observations[1], observations[0], *observations[2:]])]
    by_id = {i: n for n, (i, _, _) in enumerate(rows)}
    a, b = by_id['three-distinct-v7'], by_id['same-width-substitution']
    manifest = observations[a]['occurrences']
    for label, replacement in (
            ('manifest-omitted', manifest[:-1]),
            ('manifest-surplus', manifest + manifest[:1]),
            ('manifest-reordered', manifest[::-1]),
            ('same-width-manifest-substitution', observations[b]['occurrences'])):
        altered = list(observations)
        altered[a] = dict(observations[a], occurrences=replacement)
        controls.append(rejected(label, altered))
    def altered_resolver(label, ident, change):
        i = by_id[ident]
        altered = list(observations)
        resolver = deepcopy(observations[i]['resolver'])
        change(resolver)
        altered[i] = dict(observations[i], resolver=resolver)
        controls.append(rejected(label, altered))

    for label, reason in [('unwrapped-frame-budget', 'budget'), ('later-unsupported', 'unsupported:2')]:
        altered_resolver(label, 'resolver-frame-before-unsupported', lambda r: r.update(error=reason))
    altered_resolver('wrapped-signing-budget', 'resolver-signing-budget',
                     lambda r: r.update(error='Zcash.Experimental.NU8.Block.Resolver.Error.frame 1 "budget"'))

    negative = 'resolver-shielded-false-first-proof'
    def covered(r):
        r['shielded']['attempts'][0]['outcome'] = 'covered'
    def relocate(r):
        first, second = r['shielded']['interpreted']
        first['calls'][0]['accepted'] = True
        second['calls'][0]['accepted'] = False
    altered_resolver('negative-covered', negative, covered)
    altered_resolver('negative-relocated', negative, relocate)
    def association(r):
        r['shielded']['attempts'][0]['outcome'] = 'association'
    for pool in ('orchard', 'ironwood'):
        ident = 'resolver-' + pool + '-coherent'
        altered_resolver(pool + '-coherent-as-association', ident, association)
        altered_resolver(pool + '-negative-as-covered', ident + '-false-proof', covered)
    altered_resolver('sapling-wrong-key-covered', 'resolver-sapling-coherent', covered)
    altered_resolver('orchard-epk-as-association', 'resolver-orchard-identity-epk', association)
    altered_resolver('orchard-nf-covered', 'resolver-orchard-noncanonical-nf', covered)
    altered_resolver('sapling-epk-covered', 'resolver-sapling-identity-epk', covered)
    # A process refusal produces no block frame, not an invalid completion.
    i = by_id[negative]
    controls.append(rejected('negative-as-transport', observations[:i] + observations[i+1:]))
    # Keep every id, byte, job and observation intact while losing a whole family.
    selected = {'cases': [[i, f] for i, f, _ in rows], 'canonical_case_json_sha256': canonical_hash(rows)}
    for family, label in [('typed', 'family-drop-count-preserving'), ('resolver-cut', 'cut-family-drop-count-preserving'),
                          ('resolver-frame', 'frame-family-drop-count-preserving'),
                          ('resolver-shielded', 'shielded-family-drop-count-preserving'),
                          ('resolver-binding', 'binding-family-drop-count-preserving'),
                          ('resolver-representation', 'representation-family-drop-count-preserving')]:
        changed = [(i, 'grammar' if f == family else f, q) for i, f, q in rows]
        try:
            _check_cases(changed, selected)
        except ValueError:
            controls.append(label)
        else:
            raise ValueError('accepted count-preserving family omission: ' + family)
    return controls


def _transport_inputs(rows):
    # runBatch terminates at the first transport error. Use one process per
    # request, never a partial success stream or a consensus refusal record.
    for ident, family, request in corpus.transport_cases(rows):
        try:
            reference.expected(request)
        except reference.ProcessError as error:
            stage = {reference.TransportError: 'resolver-transport', reference.PreparationError: 'shielded-preparation',
                     reference.EvidenceError: 'shielded-decoding'}[type(error)]
            require(stage == family, ident + ': wrong process failure stage')
            diagnostic = str(error)
        else:
            raise ValueError(ident + ': expected a process failure')
        for route in ROUTES:
            yield {'id': route + '-' + ident, 'family': 'block-' + family, 'cwd': '.',
                   'argv': [review.EXECUTABLES[0], PROFILE, route],
                   'stdin': payload([(ident, family, request)]).decode()}, diagnostic


def _check_transport(rows, records):
    expected = [dict(inputs, exit=1, stdout='', stderr=f'uncaught exception: {error}\n')
                for inputs, error in _transport_inputs(rows)]
    require(equal(records, expected), 'wrong resolver transport observations')
    return [{'id': row['id'], 'family': row['family'], 'outcome': row['stderr'].removeprefix('uncaught exception: ').rstrip('\n')}
            for row in expected]


def _run_transport(root, output, rows):
    records = []
    for inputs, _ in _transport_inputs(rows):
        result = subprocess.run(inputs['argv'], cwd=root, input=inputs['stdin'].encode(),
                                capture_output=True, timeout=30)
        records.append(dict(inputs, exit=result.returncode, stdout=result.stdout.decode(),
                            stderr=result.stderr.decode()))
    (output / 'resolver-transport.json').write_bytes(encoded(records))
    _check_transport(rows, records)


def fault_requests(rows):
    by_id = {i: q for i, _, q in rows}
    # Three leaves exercise ordering in the first authorization parent batch;
    # two distinct V7s exercise original ordinal/role association.
    return [dict(by_id['context-match' if f == 'falseDigest' else 'three-distinct-v7'],
                 shaRows=reference.sha_rows(by_id['context-match' if f == 'falseDigest' else 'three-distinct-v7']), fault=f)
            for f in FAULTS]


def check_faults(rows, actual):
    requests = fault_requests(rows)
    require(len(actual) == len(FAULTS), 'incomplete staged fault observations')
    for fault, request, result in zip(FAULTS, requests, actual, strict=True):
        if fault == 'falseDigest':
            # The independent oracle only accepts source requests.
            q = {k: v for k, v in request.items() if k not in ('shaRows', 'fault')}
            expected = reference.expected(q)
            require(expected['contextCheck'] == 'ok' and expected['combinedCommitment'] != '00' * 32, 'ineffective false digest witness')
            expected['combinedCommitment'] = '00' * 32
            expected['contextCheck'] = 'combined'
            expected['referenceLayers']['combinedCommitment']['digest'] = '00' * 32
            require(equal(result, expected), 'false digest was not exposed by independent comparison')
        else:
            require(type(result) is dict and set(result) == {'id', 'job', 'status', 'error'} and
                    result['id'] == request['id'] and type(result['job']) is int and result['job'] == request['job'] and result['status'] == 'error' and
                    type(result['error']) is dict and set(result['error']) == {'kind', 'code', 'ordinal'}, fault + ': invalid refusal')
            e = result['error']
            if fault in ('ordinal', 'role'):
                require(e['kind'] == 'v7Provider' and type(e['ordinal']) is int and e['ordinal'] == 1 and
                        e['code'] == 'Zcash.Transaction.Digest.V7.Staged.Error.transport',
                        fault + ': wrong association failure')
            else:
                kind = 'wrongCardinality' if fault in ('missing', 'surplus') else 'digestWidth' if fault == 'width' else 'requestMismatch'
                code = f'Zcash.Commitments.AuthorizationMerkle.Error.batch (Zcash.Primitives.Blake2b256.Batch.Error.{kind})'
                require(e['kind'] == 'authorization' and e['ordinal'] is None and e['code'] == code,
                        fault + ': wrong transport failure')


def audit_requests(rows):
    by_id = {i: q for i, _, q in rows}
    chosen = [by_id[i] for i in AUDIT_CASES]
    return [(q['id'], 'preflight', q) for q in chosen]


def check_audit(rows, actual, stderr):
    selected_rows = audit_requests(rows)
    compare(selected_rows, actual)
    require(all(x['status'] == 'error' for x in actual), 'preflight witness succeeded')
    require(not stderr, 'preflight performed an exchange')


def artifacts(output):
    return [{'path': name, **review.content(output / name)} for name in sorted(archive_files(output) - {'receipt.json'})]


def _input_comparison(request, block):
    """Report mathematical discrepancies separately from interpreted verdicts."""
    supplied = request['interpreted']
    try:
        mathematical = corpus.mathematical_answers(request, block)
    except (action.ReferenceError, sapling.ReferenceError) as error:
        return {'sourceRepresentationError': str(error)}
    comparisons = []
    for expected, answer in zip(mathematical, supplied, strict=True):
        require(equal(expected['request'], answer['request']), 'native input scope differs')
        comparisons.append({'pool': expected['request']['pool'], 'ordinal': expected['request']['scope']['ordinal'],
                            'computedKey': expected['derived'], 'derivedMatches': answer['derived'] == expected['derived'],
                            'bindingMatches': answer['calls'][-1]['args']['key'] == expected['derived']})
    return {'jobs': comparisons}


def observations(root, output, tools, selection_info):
    transcript = (output / 'controls.stderr').read_text()
    passed = re.findall(r'^(test_\w+) \(.+\) \.\.\. ok$', transcript, re.MULTILINE)
    require(not (output / 'controls.stdout').read_bytes() and passed == list(CONTROL_TESTS) and
            re.search(rf'^Ran {len(passed)} tests? in [0-9.]+s\n\nOK\n\Z', transcript, re.MULTILINE),
            'wrong qualification control transcript')
    rows = selection(root)
    require((output / 'requests.jsonl').read_bytes() == payload(rows), 'changed source requests')
    cases = [{'id': name, 'family': 'block-qualification-control', 'outcome': 'passed'} for name in CONTROL_TESTS]
    cases.extend(_check_transport(rows, load(output / 'resolver-transport.json')))
    # Use original source, not a probe observation, for this separate comparison.
    input_checks = {i: _input_comparison(q, reference.expected(q)) for i, family, q in rows
                    if family in ('resolver-shielded', 'resolver-binding', 'resolver-representation')}
    for route in ROUTES:
        require(not (output / (route + '.stderr')).read_bytes(), route + ': unexpected stderr')
        actual = frames(output / (route + '.stdout'))
        controls = challenge(rows, actual)
        require(equal(load(output / (route + '-controls.json')), controls), 'wrong comparator challenges')
        for (i, family, _), result in zip(rows, actual, strict=True):
            outcome = result.get('error', result['status'])
            if family in ('resolver-cut', 'resolver-frame', 'resolver-signing', 'resolver-capability'):
                require(result['contextCheck'] == 'ok', i + ': resolver witness stopped at header')
                outcome = result['resolver'].get('error', 'proposal')
            elif i in input_checks:
                require(result['contextCheck'] == 'ok', i + ': completion stopped at header')
                outcome = {a['name']: a['outcome'] for a in result['resolver']['shielded']['attempts']}
            case = {'id': route + '-' + i, 'family': 'block-' + family, 'outcome': outcome}
            if i in input_checks:
                case['interpretedInputComparison'] = input_checks[i]
            cases.append(case)
        cases.extend({'id': route + '-consumer-' + c, 'family': 'block-evidence-consumer', 'outcome': 'rejected'} for c in controls)
    require((output / 'faults.jsonl').read_bytes() == b''.join(map(encoded, fault_requests(rows))), 'changed fault witnesses')
    require(not (output / 'faults.stderr').read_bytes(), 'fault probe stderr')
    check_faults(rows, frames(output / 'faults.stdout'))
    cases.extend({'id': 'staged-' + f, 'family': 'block-staged-transport', 'outcome': 'independent-digest-mismatch' if f == 'falseDigest' else 'rejected'} for f in FAULTS)
    require((output / 'audit.jsonl').read_bytes() == payload(audit_requests(rows)), 'changed preflight witnesses')
    check_audit(rows, frames(output / 'audit.stdout'), (output / 'audit.stderr').read_bytes())
    cases.extend({'id': 'audit-' + i, 'family': 'block-preflight-no-call', 'outcome': 'rejected-before-exchange'} for i in AUDIT_CASES)
    positive = [row for row in rows if row[0] == 'three-distinct-v7']
    require(len(positive) == 1 and (output / 'audit-positive.jsonl').read_bytes() == payload(positive), 'wrong audit positive')
    compare(positive, frames(output / 'audit-positive.stdout'))
    trace = (output / 'audit-positive.stderr').read_text().splitlines()
    require('SHA exchange' in trace and 'BLAKE exchange' in trace and
            all(line in ('SHA exchange', 'BLAKE exchange') for line in trace), 'audit did not observe both providers')
    cases.append({'id': 'audit-provider-positive', 'family': 'block-preflight-no-call', 'outcome': 'both-providers-observed'})
    overlap_result = overlap.verify(root, output / 'overlap')
    capture = load(output / 'overlap/capture.json')
    for name, identity in selection_info['executables'].items():
        captured = capture['executables'].get(name)
        require(captured is not None and equal(captured, {'size': identity['bytes'], 'sha256': identity['sha256']}), 'overlap executable identity differs: ' + name)
    cases.extend({'id': 'old-overlap-' + i, 'family': 'block-old-overlap', 'outcome': 'production' if i in overlap_result['nativePositive'] else 'production-refused'} for i in overlap_result['cases'])
    cases.append({'id': 'nu8-stable-refusal', 'family': 'block-stable-refusal', 'outcome': 'unsupported'})
    cases.extend({'id': name, 'family': 'block-stable-refusal', 'outcome': 'passed'}
                 for name in overlap_result['cutoff'])
    mutation_result = mutations.verify(root, output / 'mutations', tools)
    cases.extend({'id': 'mutation-' + name, 'family': 'block-mutation', 'outcome': outcome} for name, outcome in sorted(mutation_result.items()))
    proof = proofs.verify(root, output / 'proofs', tools, selection_info['contractDigest'])
    require(equal(proof['claims'], selection_info['claims']), 'proof claim identities differ')
    cases.append({'id': 'fresh-proof-closure', 'family': 'block-proof', 'outcome': 'qualified'})
    cases.extend({'id': 'omit-' + reason.removeprefix('missing public registration: '),
                  'family': 'block-proof', 'outcome': 'integrity-detection'}
                 for reason in proof['registrationControls'])
    require(len({c['id'] for c in cases}) == len(cases), 'duplicate evidence cases')
    families = dict(Counter(c['family'] for c in cases))
    scenario, = [s for s in load(root / 'requirements/model.json')['scenarios']
                 if s['id'] == 'scenario:experimental-v7-block']
    require(set(families) == set(scenario['required_families']), 'wrong evidence families')
    return families, cases, proof, overlap_result, mutation_result


def verify(root, output, contract_digest, vendor):
    root, output = Path(root).resolve(), Path(output).resolve()
    names = {'requests.jsonl', 'faults.jsonl', 'audit.jsonl', 'audit-positive.jsonl', 'campaign.json', 'receipt.json', 'proofs', 'mutations', 'overlap',
             'controls.stdout', 'controls.stderr', 'resolver-transport.json'}
    names |= {route + suffix for route in ROUTES for suffix in ('.stdout', '.stderr', '-controls.json')}
    names |= {route + suffix for route in ('faults', 'audit', 'audit-positive') for suffix in ('.stdout', '.stderr')}
    require(output.is_dir() and {p.name for p in output.iterdir()} == names, 'wrong gate inventory')
    report = load(output / 'campaign.json')
    require(type(report) is dict and set(report) == {'selection', 'tools', 'proof', 'overlap', 'mutations'}, 'wrong campaign schema')
    tools = report['tools']; validate_tools(root, tools)
    selected_info = selected(root, contract_digest, report['selection']['executables'], vendor)
    require(equal(report['selection'], selected_info), 'changed source or executable selection')
    families, cases, proof, overlap_result, mutation_result = observations(root, output, tools, selected_info)
    require(equal(report['proof'], proof) and equal(report['overlap'], overlap_result) and equal(report['mutations'], mutation_result), 'wrong component summaries')
    receipt = {'schemaVersion': 1, 'gate': GATE, 'status': 'passed', 'families': families,
               'executions': len(cases), 'cases': cases, 'artifacts': artifacts(output), 'failure': None}
    require(equal(load(output / 'receipt.json'), receipt), 'wrong block receipt')
    return {**selected_info, 'tools': tools, 'proof': proof, 'overlap': overlap_result, 'mutations': mutation_result,
            'families': families, 'executions': len(cases), 'receiptSha256': sha256(output / 'receipt.json')}


def run(root, output, arguments):
    root, output = Path(root).resolve(), Path(output).resolve()
    require(root == ROOT and not output.is_relative_to(root) and output.is_dir() and not any(output.iterdir()), 'fresh external gate required')
    probe, native = arguments.probe.resolve(strict=True), arguments.native.resolve(strict=True)
    require(probe == root / review.EXECUTABLES[0] and native == root / review.EXECUTABLES[1], 'wrong selected executables')
    executables = {name: review.content(root / name) for name in review.EXECUTABLES}
    require(all(os.access(root / name, os.X_OK) for name in review.EXECUTABLES), 'missing executable permission')
    vendor = root / 'vendor/zebra'
    info = selected(root, arguments.expected_contract_digest, executables, vendor)
    rows = selection(root); tools = toolchain(root); validate_tools(root, tools)
    (output / 'requests.jsonl').write_bytes(payload(rows))
    (output / 'faults.jsonl').write_bytes(b''.join(map(encoded, fault_requests(rows))))
    (output / 'audit.jsonl').write_bytes(payload(audit_requests(rows)))
    (output / 'audit-positive.jsonl').write_bytes(payload([row for row in rows if row[0] == 'three-distinct-v7']))
    controls = subprocess.run([sys.executable, '-B', 'tests/v7_block_qualification_controls.py', '-v'],
                              cwd=root, capture_output=True, timeout=300)
    (output / 'controls.stdout').write_bytes(controls.stdout)
    (output / 'controls.stderr').write_bytes(controls.stderr)
    require(controls.returncode == 0, 'qualification controls failed')
    _run_transport(root, output, rows)
    for label, route, input_name in [(r, r, 'requests.jsonl') for r in ROUTES] + [
            ('faults', 'staged', 'faults.jsonl'), ('audit', 'audit', 'audit.jsonl'),
            ('audit-positive', 'audit', 'audit-positive.jsonl')]:
        result = subprocess.run([str(probe), str(root / PROFILE), route], cwd=root,
                                input=(output / input_name).read_bytes(), capture_output=True, timeout=600)
        (output / (label + '.stdout')).write_bytes(result.stdout)
        (output / (label + '.stderr')).write_bytes(result.stderr)
        require(result.returncode == 0, label + ': probe failed')
        if label in ROUTES:
            (output / (label + '-controls.json')).write_bytes(encoded(challenge(rows, frames(output / (label + '.stdout')))))
    overlap.run(root, output / 'overlap', probe, native)
    # Neither closure reads the other's output or uses the package build cache.
    with ThreadPoolExecutor(max_workers=mutation_jobs()) as pool:
        mutants = pool.submit(mutations.run, root, output / 'mutations', probe, tools)
        proof = pool.submit(proofs.run, root, output / 'proofs', tools, arguments.expected_contract_digest)
        mutants.result()
        proof.result()
    families, cases, proof, overlap_result, mutation_result = observations(root, output, tools, info)
    final = selected(root, arguments.expected_contract_digest,
                     {name: review.content(root / name) for name in review.EXECUTABLES}, vendor)
    require(equal(info, final) and equal(tools, toolchain(root)), 'inputs changed during qualification')
    (output / 'campaign.json').write_bytes(encoded({'selection': info, 'tools': tools, 'proof': proof, 'overlap': overlap_result, 'mutations': mutation_result}))
    return families, cases, artifacts(output)
