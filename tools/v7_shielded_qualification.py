"""Opt-in paired V7 payload qualification on the actual envelope build."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path

from observations import canonical_hash, identity
import v7_handoff as handoff
import v7_mutations
import v7_mutation_audit
import v7_qualification as envelope
from v7_qualification import require
import v7_shielded_cases as corpus
import v7_shielded_mutations as mutations
import v7_shielded_reference as oracle

GATE = 'v7-shielded'
GUARDS = set('''writer-output-only writer-no-extra-anchor writer-missing-anchor writer-ciphertext-tail
writer-missing-output-proof writer-short-spend-proof writer-zero-extra writer-disabled writer-ironwood-cross
writer-orchard-cross writer-reserved writer-short-proof writer-missing-action-sig writer-short-binding
writer-empty-info writer-unknown-info binding-empty index-zero index-order index-last index-overflow
unknown-context raw-empty-info checked-empty-info nu8-v5-only nu8-v6-only'''.split())


def compare_rows(rows, responses):
    hashes = corpus.validate_inventory(rows)
    envelope.validate_responses(rows, responses)
    checked = []
    for row, actual in zip(rows, responses, strict=True):
        expected = oracle.observe(row['request'])
        require(oracle.compare(expected, actual), f"{row['id']}: shielded observation mismatch")
        checked.append({**row, 'requestSha256': hashes[row['id']], 'expected': expected, 'actual': actual})
    return checked


def inventory(checked):
    pools = {}
    for key in ('2', '3', '4'):
        grouped = {k: [] for k in ('projected', 'opaque', 'absent', 'refused')}
        sites = {}
        for row in checked:
            actual = row['actual']
            if 'error' in actual:
                if actual['pool'] == key:
                    grouped['refused'].append(row['id'])
                continue
            pool = actual['pools'][int(key) - 2]
            grouped[pool['status']].append(row['id'])
            if pool['status'] == 'projected':
                sites[row['id']] = dict(Counter(r['role'] for r in [*pool['signatures'], pool['binding']]))
        pools[key] = {**grouped, 'sitesById': sites,
                      'roles': dict(sum((Counter(x) for x in sites.values()), Counter()))}
    return pools


def controls(rows, checked):
    """Change the bytes alone, keeping destination coordinates and keys repaired."""
    by_id = {r['id']: r['actual'] for r in checked}
    result = []

    def reject(name, case, poisoned):
        require(not oracle.compare(by_id[case], poisoned), f'comparator accepted {name}')
        result.append({'id': name, 'case': case, 'rejected': True, 'poisonSha256': canonical_hash(poisoned)})

    for label, field in [('anchor', lambda p: p['anchor']), ('proof', lambda p: p['proof']),
                         ('signature', lambda p: p['signatures'][1]['signature']),
                         ('binding', lambda p: p['binding']['signature']),
                         ('scalar', lambda p: p['actions'][0][1][2]),
                         ('ciphertext-tail', lambda p: p['actions'][1][1][-1])]:
        for swap in (False, True):
            changed = deepcopy(by_id['distinct'])
            a, b = [field(p) for p in changed['pools'][1:]]
            require(len(a[2]) == len(b[2]) and a[2] != b[2], f'{label}: indistinguishable controls')
            a[2], b[2] = b[2], a[2] if swap else b[2]
            reject(('swap-' if swap else 'copy-') + label, 'distinct', changed)
    # Donor from another envelope, same Action count and record size. Keep
    # receiver type, ordinal, effect/proof association and absolute coordinates.
    changed = deepcopy(by_id['all-pools'])
    receiver = changed['pools'][1]['signatures'][0]['signature']
    donor = by_id['alternate-signers']['pools'][1]['signatures'][0]['signature']
    require(receiver[2] != donor[2] and len(receiver[2]) == len(donor[2]), 'indistinct signer')
    receiver[2] = donor[2]
    reject('other-envelope-signer', 'all-pools', changed)
    for field in ('balance', 'signatures', 'opaque', 'role', 'context', 'proof', 'endpoint', 'replay'):
        changed = deepcopy(by_id['all-pools'])
        s, o, i = changed['pools']
        if field == 'balance':
            o['balance'], i['balance'] = i['balance'], o['balance']
        elif field == 'signatures':
            s['signatures'].reverse()
        elif field == 'opaque':
            changed['opaque'].pop()
        elif field == 'role':
            s['binding']['role'] = 'spend'
        elif field == 'context':
            i['signatures'][0]['context'] = ''
        elif field == 'proof':
            s['signatures'][0]['proof'] = s['spendProofs'][1][:2]
        elif field == 'endpoint':
            changed['stop'] = str(int(changed['stop']) - 1)
        else:
            changed['reconstructed'] = changed['reconstructed'][:-2]
        reject('wrong-' + field, 'all-pools', changed)
    for family in sorted({r['family'] for r in rows}):
        subset = [r for r in rows if r['family'] != family]
        result.append(envelope.rejected('omit-' + family, 'inventory mismatch', lambda: corpus.validate_inventory(subset)))
    replacement = [{**rows[0], 'request': rows[1]['request']}, *rows[1:]]
    result.append(envelope.rejected('substitute-request', 'inventory mismatch',
                                    lambda: corpus.validate_inventory(replacement)))
    return result


def run(root, output, arguments):
    from qualification import run_process, run_unittest_controls
    require(root == Path(__file__).resolve().parents[1], 'wrong shielded source tree')
    probe = arguments.shielded_probe
    require(probe.absolute() == root / handoff.SHIELDED and not probe.is_symlink(), 'wrong shielded probe target')
    model = json.loads((root / 'requirements/model.json').read_bytes())
    scenario, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-v7-shielded']
    require(scenario['mode'] == 'investigative' and scenario['upgrades'] == ['experimental'], 'nonexperimental scope')
    require(identity(corpus.REQUESTS)['sha256'] == scenario['v7_requests_sha256'], 'unreviewed corpus')
    required = scenario['v7_mutations']
    v7_mutations.verify_selection(required, v7_mutations.plan(mutations.FAULTS), 'planned')
    # Run, rather than load, all envelope controls and the pure build on this tree.
    arguments.v7_probe = root / handoff.PROBE
    families, cases, artifacts = envelope.run(root, output, arguments)
    partial = arguments.partial_qualification
    partial.report = lambda: {'component': GATE}
    start = len(cases)
    outer = json.loads((output / 'v7-evidence.json').read_bytes())
    stages = outer['handoff']
    executable = identity(probe, executable=True)
    require(stages['stages'][0]['shieldedProbe'] == executable, 'unbound shielded executable')
    lake = stages['context']['toolchain']['command']
    paths = [Path(__file__), Path(corpus.__file__), Path(oracle.__file__), Path(mutations.__file__), corpus.REQUESTS,
             root / 'lean/Zcash/Runtime/WireV7/Transport.lean', root / 'lean/Zcash/Runtime/WireV7/ShieldedProbe.lean',
             root / 'examples/downstream/V7Shielded.lean', root / 'lean/Tests/WireV7Shielded.lean',
             root / 'tests/v7_shielded_reference_controls.py', root / 'tests/v7_shielded_runner_controls.py',
             *sorted((root / 'lean/Zcash/Transaction/V7/Shielded').glob('*.lean'))]
    artifacts.extend(identity(path) for path in paths)
    rows = corpus.cases()
    hashes = corpus.validate_inventory(rows)
    requests = output / 'shielded-requests.jsonl'
    with requests.open('x') as stream:
        for row in rows:
            stream.write(json.dumps(row['request'], separators=(',', ':')) + '\n')
    request_id = identity(requests)
    require(request_id['bytes'] <= 16 * 1024 * 1024, 'shielded corpus needs bound transport batches')
    _, stdout, _ = run_process(root, output, 'shielded-reference', [executable['path']], cases, timeout=60, stdin=requests)
    require(cases[-1]['stdin'] == request_id, 'shielded dispatch changed')
    dispatch = cases[-1]
    checked = compare_rows(rows, [json.loads(line) for line in Path(stdout).read_text().splitlines()])
    poisons = controls(rows, checked)
    transcript, _, _ = run_process(root / 'lean', output, 'shielded-guards',
                                   [lake, 'env', 'lean', 'Tests/WireV7Shielded.lean'], cases, timeout=120)
    guards = transcript.splitlines()
    require(len(guards) == len(GUARDS) and set(guards) == GUARDS, f'incomplete shielded guards: {guards}')
    counts, tests, _ = run_unittest_controls(root, output, gate=GATE, tests=('v7_shielded_reference_controls.py',),
                                             family='shielded-literals')
    cases.extend(tests)
    families.update(counts)
    audit = json.loads((output / handoff.AUDIT).read_bytes())
    proof_context = v7_mutation_audit.Context(output, lake, audit)
    selection, challenges, context = mutations.run(proof_context, checked, cases, artifacts, required)
    report = {'source': envelope.SOURCE, 'zip': envelope.ZIP, 'handoff': stages, 'probe': executable,
              'envelopeEvidence': partial.execution_accounting['evidence'], 'requests': request_id, 'dispatch': dispatch,
              'productionComparison': 'unavailable for selected draft', 'referenceCases': checked,
              'caseFamilies': dict(Counter(r['family'] for r in rows)), 'generated': corpus.distributions(rows),
              'pools': inventory(checked), 'guards': guards, 'controls': poisons, 'mutationInventory': selection,
              'challenges': challenges, 'contextChallenge': context}
    path = output / 'shielded-evidence.json'
    with path.open('x') as stream:
        json.dump(report, stream, sort_keys=True, separators=(',', ':'))
        stream.write('\n')
    evidence = identity(path)
    artifacts.append(evidence)
    runner = 'v7_shielded_runner_controls.py'
    counts, tests, _ = run_unittest_controls(root, output, gate=GATE, tests=(runner,),
                                             family='shielded-runner-controls', script_args={runner: (str(path),)})
    cases.extend(tests)
    families.update(counts)
    families.update({'shielded-reference': len(checked), 'shielded-controls': len(poisons),
                     'shielded-mutations': len(challenges), 'shielded-guards': len(guards), 'shielded-context-fault': 1})
    require(sorted(families) == sorted(scenario['required_families']) and all(families.values()),
            'missing, empty or unexpected shielded family')
    handoff.verify(root, output, stages, handoff.context(root), audit, outer['probe'])
    for invocation in cases[start:]:
        artifacts.extend(invocation[key] for key in ('stdin', 'stdout', 'stderr') if key in invocation)
    for before in artifacts:
        require(identity(Path(before['path'])) == before, f"changed shielded input or output: {before['path']}")
    partial.execution_accounting['shielded'] = {'evidence': evidence, 'requests': request_id,
                                                'requestSha256ById': hashes, 'mutations': selection, 'probe': executable}
    return families, cases, artifacts
