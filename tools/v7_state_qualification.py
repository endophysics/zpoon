"""Original-block candidate effects, provider controls and detached qualification."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

import integrity
from observations import canonical_hash, sha256
from qualification_concurrency import mutation_jobs
from review_transport import archive_files, require
from v7_block_qualification import frames, validate_tools
from v7_block_overlap import PROFILE
from v7_block_reference import sha_rows
from v7_digest_json import encoded, equal, load, loads
from v7_digest_qualification import toolchain
import v7_state_boundary as boundary
import v7_state_case_checks as checks
import v7_state_cases as corpus
import v7_state_faults as faults
import v7_state_mutations as mutations
import v7_state_proofs as proofs
import v7_state_reference as reference
import v7_state_review as review
from v7_state_tree_reference import Trees

ROOT = Path(__file__).resolve().parents[1]
GATE = 'v7-shielded-state'
CONTROLS = 'fixtures/' + GATE + '/controls.json'
AUDIT = 'fixtures/' + GATE + '/audit.json'
DRIVER = 'tools/v7_state_faults.py'
TRACE = boundary.TRACE


def state_input(q):
    return {k: v for k, v in q.items() if k != 'shaRows'}


def selection(root):
    scenario, = [s for s in load(root / 'requirements/model.json')['scenarios']
                 if s['id'] == 'scenario:experimental-' + GATE]
    controls = load(root / CONTROLS)
    require(scenario['state_controls_sha256'] == sha256(root / CONTROLS) and
            controls['auditSha256'] == sha256(root / AUDIT) and
            equal(scenario['state_mutations'], mutations.inventory()), 'wrong state control selection')
    return scenario, controls


def selected(root, contract_digest, binaries, vendor):
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    require(contract['digest'] == contract_digest and re.fullmatch('[0-9a-f]{64}', contract_digest), 'wrong state contract')
    claims = [c for c in contract['claims'] if c['rule'] == 'rule:transaction:experimental-' + GATE]
    require(claims and all(set(c['axioms']) <= {'Classical.choice', 'propext', 'Quot.sound'} for c in claims),
            'invalid state claims')
    require(set(binaries) == set(review.EXECUTABLES) and all(set(b) == {'bytes', 'sha256'} and
            type(b['bytes']) is int and b['bytes'] > 0 and re.fullmatch('[0-9a-f]{64}', b['sha256'])
            for b in binaries.values()), 'wrong state executable inventory')
    return {'sourceSha256': canonical_hash(review.sources(root, vendor)), 'contractDigest': contract_digest,
            'executables': binaries, 'zipRevision': review.PIN,
            'inputs': {name: review.content(root / name) for name in (*review.EXTRA, PROFILE, CONTROLS, AUDIT)},
            'claims': {c['declaration']: canonical_hash(c) for c in claims}}


def derive(output, controls, trees):
    # The factory responses supply public proof material, never verification verdicts.
    path = output / 'factory.jsonl'
    require(sha256(path) == controls['fixturesSha256'], 'wrong public fixture transcript')
    supplied = frames(path)
    values = {encoded(row['request']): row['result'] for row in supplied}
    require(len(values) == len(supplied), 'duplicate fixture request')
    used = set()

    def fixture(name, messages):
        key = encoded(dict(fixture=name, messages=messages))
        used.add(key)
        return deepcopy(values[key])

    generated = corpus.cases(fixture, trees)
    by_id = {i: (f, q) for i, f, q in generated}
    order = [i for i, _, _ in controls['cases']]
    require(used == values.keys() and len(by_id) == len(generated) == len(order) and set(order) == by_id.keys(),
            'state case inventory differs')
    rows = [(i, *by_id[i]) for i in order]
    require(canonical_hash(rows) == controls['requestsSha256'], 'wrong original requests')
    checks.check_cases(rows, trees)
    requests = [dict(q, shaRows=sha_rows({k: v for k, v in q.items() if k not in ('retained', 'authorize')}))
                for _, _, q in rows]
    expected = {i: reference.expected(q, trees) for i, _, q in rows}
    checks.check_results(rows, expected)
    outcomes = [[i, f, expected[i].get('error', expected[i].get('scope'))] for i, f, _ in rows]
    require(equal(outcomes, controls['cases']), 'state case outcome or family differs')
    for failed, healthy in corpus.CONTINUATIONS:
        require(order[order.index(failed) + 1] == healthy and 'error' in expected[failed] and
                'pools' in expected[healthy], failed + ': wrong continuation')
    mutations.prime(trees, requests)
    return requests, expected


def check_results(requests, results, expected, trees, transcript):
    require(len(requests) == len(results), 'state results differ: cardinality')
    for index, (q, actual) in enumerate(zip(requests, results, strict=True), 1):
        ident = q['id']
        require(type(actual) is dict and equal({k: v for k, v in actual.items() if k not in TRACE}, expected[ident]),
                'state results differ: ' + ident)
        try:
            reference.verify_observation(state_input(q), actual, trees, job=index, transcript=transcript)
        except ValueError as exc:
            raise ValueError('state results differ: ' + ident + ': ' + str(exc)) from exc


def challenge(requests, results, trees, transcript):
    """Change one field in a checked result, preserving counts where possible."""
    positions = {q['id']: i for i, q in enumerate(requests)}
    rejected = []

    def reject(label, ident, alter):
        index = positions[ident]
        changed = deepcopy(results[index])
        alter(changed)
        try:
            reference.verify_observation(state_input(requests[index]), changed, trees,
                                         job=index + 1, transcript=transcript)
        except ValueError as exc:
            require(str(exc) == 'different state observation', label + ': wrong comparator failure')
            rejected.append(label)
            return
        raise ValueError('accepted altered result: ' + label)

    mixed = 'mixed-5-7-6-7'
    reject('old-obligation-dropped', mixed, lambda r: r['obligations'].pop())
    reject('same-count-format-substitution', mixed, lambda r: r['obligations'].__setitem__(1, r['obligations'][0]))
    reject('event-omission', mixed, lambda r: r['events'].pop())
    reject('event-duplication', mixed, lambda r: r['events'].__setitem__(2, r['events'][1]))
    reject('event-order', mixed, lambda r: r['events'].reverse())
    reject('omitted-coinbase', 'coinbase-ironwood-effects', lambda r: r['events'][0].update(ironwood=None))
    reject('missing-native-pool', 'native-three-pool', lambda r: r['native'].pop())
    reject('substituted-native-pool', 'native-three-pool', lambda r: r['native'].__setitem__(1, r['native'][0]))
    reject('authorization-upgrade', mixed, lambda r: r.update(scope='v7-shielded'))
    for pool in corpus.POOLS:
        def fields(r):
            return next(e[pool]['commitments'] for e in r['events'] if e[pool] and len(e[pool]['commitments']) > 1)
        reject('leaf-order-' + pool, 'context-three-pool', lambda r: fields(r).reverse())
        reject('last-position-' + pool, 'context-three-pool', lambda r: fields(r)[-1].__setitem__(4, 0))
        for field in ('anchors', 'nullifiers'):
            def wrong_value(r):
                # Mutate only this map's audit to a cardinality comparison.
                # It must wrongly admit the substitution the real reader kills.
                before = results[positions['unrelated-map-preserved']]
                entry = r['pools'][pool][field][0]
                entry[1] = '01' * 32 if entry[1] != '01' * 32 else '02' * 32
                def count_only(row):
                    selected = row['pools'][pool]
                    return dict(row, pools={**row['pools'], pool: {**selected, field: len(selected[field])}})
                require(equal(count_only(r), count_only(before)) and not equal(r, before),
                        'not a distinguishing count-only audit control')
            reject('same-count-' + field + '-' + pool, 'unrelated-map-preserved', wrong_value)
    return rejected


def invoke(root, tree, payload, timeout):
    probe, _, native = review.EXECUTABLES
    proc = subprocess.run([root / probe, tree, root / native], input=payload, cwd=root,
                          capture_output=True, timeout=timeout)
    require(proc.returncode == 0 and not proc.stderr and proc.stdout.endswith(b'\n'),
            'state probe failure: ' + proc.stderr.decode(errors='replace')[-1200:])
    return proc.stdout


def provider_controls(root, output, requests, results, live):
    # The healthy schedule has already passed independent, input-keyed replay.
    index = next(i for i, q in enumerate(requests) if q['id'] == 'native-three-pool')
    q, baseline = requests[index], results[index]
    require(baseline.get('scope') == 'v7-shielded' and baseline['native'], 'empty provider positive')
    before, healthy = (boundary.attempt(baseline, job) for job in (1, 3))
    for fault in faults.FAULTS:
        middle = boundary.attempt(baseline, 2)
        last = middle['actionTrace'][-1]
        req = last['request']
        require(req['pool'] == 'ironwood' and req['phase'] == 'next' and req['level'] == 31,
                'wrong last-pool challenge site')
        reply = faults.change(fault, last['replies'][0])
        if fault == 'false-root':
            # A correctly associated lie is outside primitive truth, not a rule
            # rejection. Require its exact effect and the independent distinction.
            last['replies'] = [reply]
            pool = middle['pools']['ironwood']
            anchors = dict(q['retained']['pools']['ironwood']['anchors'])
            anchors[reply['result']] = reply['result']
            pool.update(root=reply['result'], anchors=reference._sorted_map(anchors))
            require(pool['root'] != healthy['pools']['ironwood']['root'], 'unchanged false root')
        else:
            reason = {'width': 'malformedReply', 'echo': 'association', 'role': 'association',
                      'timeout': 'transportFailure'}[fault]
            middle = dict(id=q['id'], retained=q['retained'], error='provider', native=[],
                          detail=dict(category='provider', stage='trees', reason=reason),
                          saplingTrace=middle['saplingTrace'], actionTrace=middle['actionTrace'][:-1])
        sessions = {k: [dict(job=1, fresh=True), dict(job=2, fresh=False),
                        dict(job=3, fresh=fault != 'false-root')] for k in TRACE}
        path = output / ('provider-' + fault + '.json')
        if live:
            with tempfile.TemporaryDirectory() as work:
                directory = Path(work)
                driver = directory / 'provider'
                shutil.copyfile(root / DRIVER, driver)
                driver.chmod(0o700)
                plan = {k: baseline[k] for k in TRACE}
                (directory / 'plan.json').write_bytes(encoded(dict(plan, fault=fault)))
                data = invoke(root, driver, encoded(q) * 3, 30)
                path.write_bytes(encoded(dict(fault=fault, request=q['id'], injected=load(directory / 'injected.json'),
                                              sessions={k: frames(directory / (k + '.jsonl')) for k in TRACE},
                                              results=[loads(line) for line in data.splitlines()])))
        require(equal(load(path), dict(fault=fault, request=q['id'], injected=dict(request=req, reply=reply),
                                      sessions=sessions, results=[before, middle, healthy])),
                'wrong provider result or continuation: ' + fault)


def inventory(scenario, controls, comparator, proof, mutants, boundary_cases):
    cases = [dict(id=i, family='state-' + f, outcome=o) for i, f, o in controls['cases']]
    cases.extend(boundary_cases)
    cases += [dict(id='provider-' + f, family='state-provider',
                   outcome='detected-false-root-then-healthy' if f == 'false-root' else 'provider-then-healthy')
              for f in faults.FAULTS]
    cases += [dict(id='reject-' + label, family='state-consumer', outcome='rejected') for label in comparator]
    cases += [dict(id='proof-' + name, family='state-proof', outcome='audited') for name in sorted(proof['claims'])]
    cases += [dict(id=name, family='state-mutation', outcome=mutants[name]) for name in sorted(mutants)]
    families = dict(Counter(c['family'] for c in cases))
    require(set(families) == set(scenario['required_families']) and len({c['id'] for c in cases}) == len(cases),
            'wrong state case families or duplicate identity')
    return families, cases


def artifacts(output):
    return {name: review.content(output / name) for name in sorted(archive_files(output) - {'receipt.json'})}


def campaign(info, tools, proof, mutants, comparator):
    def invocation(source, response):
        return dict(argv=list(review.EXECUTABLES), cwd='.', stdin=source, stdout=response, stderr='', exit=0)
    return dict(selection=info, tools=tools, proof=proof, mutations=mutants, comparator=comparator,
                invocation=invocation('requests.jsonl', 'results.jsonl'),
                boundary=invocation('boundary.stdin', 'boundary.jsonl'))


def verify(root, output, contract_digest, vendor):
    root, output = Path(root).resolve(), Path(output).resolve()
    scenario, controls = selection(root)
    report, receipt = load(output / 'campaign.json'), load(output / 'receipt.json')
    identity = report['selection']
    require(all(equal(receipt[k], identity[k]) for k in ('contractDigest', 'sourceSha256', 'executables')),
            'state identity differs')
    require(set(receipt['families']) == set(scenario['required_families']), 'state receipt differs')
    results = frames(output / 'results.jsonl')
    require([r['id'] for r in results] == [i for i, _, _ in controls['cases']], 'state results differ: identity')
    names = {'requests.jsonl', 'factory.jsonl', 'primitives.json', 'expected.json', 'results.jsonl',
             'boundary.stdin', 'boundary.jsonl',
             'campaign.json', 'receipt.json', 'proofs', 'mutations'} | {'provider-' + f + '.json' for f in faults.FAULTS}
    require({p.name for p in output.iterdir()} == names, 'wrong state gate inventory')
    tools = report['tools']
    validate_tools(root, tools)
    info = selected(root, contract_digest, identity['executables'], vendor)
    require(equal(info, identity), 'state identity differs')
    transcript = load(output / 'primitives.json')
    with Trees(transcript=transcript) as trees:
        requests, expected = derive(output, controls, trees)
        require(equal(frames(output / 'requests.jsonl'), requests) and equal(load(output / 'expected.json'), expected),
                'state inputs or independently derived expectations differ')
        check_results(requests, results, expected, trees, transcript)
        boundary_cases = boundary.check(output, controls['boundary'], requests, results, trees)
        comparator = challenge(requests, results, trees, transcript)
    provider_controls(root, output, requests, results, False)
    proof = proofs.verify(root, output / 'proofs', tools, contract_digest)
    mutants = mutations.verify(root, output / 'mutations', tools, requests, results)
    require(equal(report, campaign(info, tools, proof, mutants, comparator)), 'state campaign differs')
    families, cases = inventory(scenario, controls, comparator, proof, mutants, boundary_cases)
    require(equal(receipt, dict(schemaVersion=1, gate=GATE, status='passed', families=families,
                                executions=len(cases), cases=cases, artifacts=artifacts(output), failure=None, **info)),
            'state receipt differs')
    return {**info, 'tools': tools, 'families': families, 'executions': len(cases), 'mutations': mutants,
            'receiptSha256': sha256(output / 'receipt.json')}


def run(root, output, arguments):
    root, output = Path(root).resolve(), Path(output).resolve()
    require(root == ROOT and not output.is_relative_to(root) and not any(output.iterdir()), 'fresh external gate required')
    for arg, name in zip((arguments.probe, arguments.tree, arguments.native), review.EXECUTABLES, strict=True):
        require(arg.resolve(strict=True) == root / name and os.access(arg, os.X_OK), 'wrong executable: ' + name)
    digest = arguments.expected_contract_digest

    def inputs():
        return selected(root, digest, {n: review.content(root / n) for n in review.EXECUTABLES}, root / 'vendor/zebra')

    scenario, controls = selection(root)
    info, tools = inputs(), toolchain(root)
    validate_tools(root, tools)
    shutil.copyfile(arguments.fixtures, output / 'factory.jsonl')
    tree = root / review.EXECUTABLES[1]
    with Trees(tree) as trees:
        requests, expected = derive(output, controls, trees)
        payload = b''.join(map(encoded, requests))
        (output / 'requests.jsonl').write_bytes(payload)
        (output / 'expected.json').write_bytes(encoded(expected))
        (output / 'results.jsonl').write_bytes(invoke(root, tree, payload, 300))
        results = frames(output / 'results.jsonl')
        for result in results:
            for channel in TRACE:
                trees.record_runtime_inputs(result[channel])
        transcript = trees.export()
        (output / 'primitives.json').write_bytes(encoded(transcript))
    with Trees(transcript=transcript) as replay:
        check_results(requests, results, expected, replay, transcript)
        boundary_cases = boundary.check(output, controls['boundary'], requests, results, replay,
                                        lambda batch: invoke(root, tree, batch, 300))
        comparator = challenge(requests, results, replay, transcript)
    provider_controls(root, output, requests, results, True)
    with ThreadPoolExecutor(max_workers=mutation_jobs()) as pool:
        changed = pool.submit(mutations.run, root, output / 'mutations', tools, requests, results)
        audited = pool.submit(proofs.run, root, output / 'proofs', tools, digest)
        proof = audited.result()
        mutants = changed.result()
    require(equal(mutants, mutations.verify(root, output / 'mutations', tools, requests, results)),
            'mutation replay differs')
    require(equal(info, inputs()) and equal(tools, toolchain(root)), 'inputs changed during state qualification')
    (output / 'campaign.json').write_bytes(encoded(campaign(info, tools, proof, mutants, comparator)))
    families, cases = inventory(scenario, controls, comparator, proof, mutants, boundary_cases)
    arguments.state_identity = info
    return families, cases, artifacts(output)
