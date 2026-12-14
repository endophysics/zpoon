"""Opt-in experimental ZIP 219 qualification; no full-epoch success credit."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import sys

import integrity
from observations import identity
import v7_handoff as handoff
import v7_integrity as kernel
import v7_mutation_audit as proof
import v7_mutations
from v7_qualification import require, validate_pin, validate_responses
from v7_reference import compare
import zip219_cases as corpus
import zip219_integrity as audit
import zip219_mutations as faults
import zip219_preservation as preservation
import zip219_reference as oracle

ROOT = Path(__file__).resolve().parents[1]
GATE = 'zip219'
PROBE = preservation.PROBE
EXAMPLE = 'examples/downstream/.lake/build/lib/lean/Zip219.olean'
AUDIT = 'zip219-integrity.json'
PINS = {'zip-0219.md': 'a994b2331342d131f552a9de3989b1c36a6edc8062f6c8b8b45ab5769492448d',
        'zip-0280.md': '34d8406e65845979a2ceb5a0562f49b109e227a8a9b326ed9e9d1381d4a92db5'}


def scenario():
    model = json.loads((ROOT / 'requirements/model.json').read_bytes())
    row, = [s for s in model['scenarios'] if s['id'] == 'scenario:experimental-zip219']
    require(row['mode'] == 'investigative' and row['upgrades'] == ['experimental'] and
            row['owner'] == audit.OWNER, 'nonexperimental ZIP 219 scope')
    require(identity(corpus.FIXTURE)['sha256'] == row['zip219_requests_sha256'], 'unreviewed ZIP 219 corpus')
    v7_mutations.verify_selection(row['zip219_mutations'], v7_mutations.plan(faults.FAULTS), 'planned')
    return row


def research_profile(path):
    profile = identity(path)
    require(profile['sha256'] == preservation.native.MANIFEST_SHA_PROFILE, 'wrong research base')
    return profile


def context():
    binding = handoff.context(ROOT)
    lock, manifest, zip248, protocol, _ = binding['normative']
    manifest_data = json.loads(Path(manifest['path']).read_bytes())
    validate_pin(json.loads(Path(lock['path']).read_bytes()), manifest_data, zip248)
    require(protocol['sha256'] == 'a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8',
            'wrong protocol revision')
    for name, digest in PINS.items():
        info = identity(ROOT / 'atlas/source/zcash-zips-source/zips' / name)
        entry, = [r for r in manifest_data['files'] if r['path'] == 'zips/' + name]
        require(info['sha256'] == entry['sha256'] == digest, f'wrong draft: {name}')
        binding['normative'].append(info)
    binding['inventory'] = identity(corpus.FIXTURE)
    binding['auditTool'] = identity(Path(audit.__file__))
    binding['profile'] = research_profile(ROOT / preservation.PROFILE)
    # The native build runs cargo from PATH. Record both entry points (which
    # can be rustup proxies) and the tools in the selected Rust installation.
    install = Path(subprocess.check_output(['rustc', '--print', 'sysroot'], cwd=ROOT, text=True).strip())
    native = {}
    for tool in ('cargo', 'rustc'):
        command = shutil.which(tool)
        require(command, f'missing native tool: {tool}')
        native[tool] = {'command': str(Path(command).absolute()),
                        'launcher': identity(Path(command), executable=True),
                        'binary': identity(install / 'bin' / tool, executable=True),
                        'version': subprocess.check_output([tool, '-vV'], cwd=ROOT, text=True).strip()}
    binding['nativeToolchain'] = native
    return binding


def commands(lake, digest):
    return {
        'zip219-build': (ROOT / 'lean', [lake, 'build', kernel.FACADE, 'zip219_probe', 'historical_nu8_raw_probe',
                         'Tests.HistoricalSourceDomain', 'Tests.WireV7Shielded', 'Zcash.Meta.V7IntegrityAudit',
                         'Zcash.Meta.IntegrityExport', *kernel.STABLE]),
        'zip219-downstream': (ROOT / 'examples/downstream', [lake, 'build', 'Zip219']),
        'zip219-native-build': (ROOT, ['cargo', 'build', '--offline', '--locked', '--release', '--manifest-path',
                                 'crates/offline-native/Cargo.toml', '--bin', 'historical-canopy-reference']),
        'zip219-contract': (ROOT, [sys.executable, '-B', 'tools/zpoon.py', '--expected-contract-digest', digest, 'check']),
    }


def outputs():
    return {path: identity(ROOT / path, executable=path in (PROBE, preservation.NATIVE, preservation.RAW))
            for path in (PROBE, preservation.NATIVE, preservation.RAW, EXAMPLE, str(handoff.PROOF))}


def read_rows(path):
    with path.open() as stream:
        return [json.loads(line) for line in stream]


def compare_rows(rows, responses):
    corpus.validate_inventory(rows)
    validate_responses(rows, responses)
    frozen = json.loads(corpus.FIXTURE.read_bytes())['requests']
    checked = []
    for row, actual, pin in zip(rows, responses, frozen, strict=True):
        expected = oracle.observe(row['request'])
        require(corpus.digest(expected) == pin['expectedHash'], f"{row['id']}: reference drift")
        require(compare(expected, actual), f"{row['id']}: source, decision or amount mismatch")
        checked.append({**row, 'expected': expected, 'actual': actual})
    return checked


def controls(rows):
    # Repair the putative observation's ordinal/coordinates or dependent totals
    # where appropriate. Only exact source association may discharge a slot.
    responses = {r['id']: r['actual'] for r in rows}
    result = []
    def reject(name, ident, changed):
        require(not compare(oracle.observe(next(r['request'] for r in rows if r['id'] == ident)), changed),
                f'{name}: source substitution survived')
        result.append({'control': name, 'case': ident, 'poison': changed})
    for fault in ('swap-facts', 'copy-source', 'ordinal', 'default-zero', 'wrong-count', 'wrong-order'):
        ident = 'batch-equal-distinct' if fault in ('copy-source', 'ordinal') else 'batch-ordered-unequal'
        changed = deepcopy(responses[ident])
        first, second = changed['transactions']
        if fault == 'swap-facts':
            first['facts'], second['facts'] = second['facts'], first['facts']
            first['delta'], second['delta'] = second['delta'], first['delta']
            changed['amount']['balances'] = ['1','0']
        elif fault == 'copy-source': second['source'] = first['source']
        elif fault == 'ordinal': second['ordinal'] = '0'
        elif fault == 'default-zero':
            first['facts'].update(physical=None, balance='0')
            first['delta'] = '0'
            changed['amount']['balances'] = ['3','1']
        elif fault == 'wrong-count': second['facts']['outputs'] = '1'
        else: changed['transactions'].reverse()
        reject(fault, ident, changed)
    for ident, donor in [('mixed-input','absent-sapling'), ('v7-output-no-delta','v7-no-sapling'),
                         ('v7-coinbase-effecting','v7-output-no-delta'), ('v7-sapling-negative','v7-sapling-positive-other-negative')]:
        changed = deepcopy(responses[donor])
        changed['transactions'][0]['source'] = responses[ident]['transactions'][0]['source']
        reject('repaired-' + ident, ident, changed)
    return result


def verify_stage(output, stage, label, cwd, command):
    require(stage['label'] == label and stage['cwd'] == str(cwd) and stage['command'] == command
            and stage['exitCode'] == 0 and stage['timedOut'] is False, f'{label}: failed or foreign invocation')
    for stream in ('stdout', 'stderr'):
        require(stage[stream] == identity(output / f'{label}.{stream}.log'), f'{label}: changed {stream}')


def verify_build(output, report, binding):
    require(report['context'] == binding and report['buildOutputs'] == outputs(), 'source, toolchain or probe changed')
    digest = integrity.read_contract(ROOT / 'requirements/current-contract.json')['digest']
    require(report['contractDigest'] == digest, 'foreign integrity contract')
    lake = binding['toolchain']['command']
    for (label, (cwd, command)), stage in zip(commands(lake, digest).items(), report['stages'], strict=True):
        verify_stage(output, stage, label, cwd, command)
    require(f'integrity contract {digest} (external expectation checked)' in
            (output / 'zip219-contract.stdout.log').read_text().splitlines(), 'missing contract success')
    require(report['audit'] == identity(output / AUDIT), 'changed audit')
    audited = json.loads((output / AUDIT).read_bytes())
    audit.validate(audited, binding)
    return proof.Context(output, lake, audited)


def verify_dispatch(output, report):
    verify_stage(output, report['dispatch'], 'zip219-reference', ROOT / 'lean', [report['buildOutputs'][PROBE]['path']])
    require(report['dispatch']['stdin'] == identity(output / 'zip219-requests.jsonl'), 'changed dispatch input')
    verify_observations(output, report)


def verify_observations(output, report):
    records = report['referenceCases']
    path = output / 'zip219-requests.jsonl'
    rows = corpus.cases()
    require(compare(read_rows(path), [r['request'] for r in rows]), 'substituted dispatch input')
    expected = compare_rows(rows, read_rows(output / 'zip219-reference.stdout.log'))
    require(compare(expected, records), 'missing or substituted reference observation')
    require(compare(report['controls'], controls(records)), 'missing or substituted source controls')
    require(report['caseFamilies'] == dict(Counter(r['family'] for r in rows)), 'wrong case family accounting')


def verify_mutations(output, report, ctx):
    require(ctx.directory == output and ctx.audit['binding'] == report['context'], 'foreign mutation run')
    checked = report['referenceCases']
    inventory = report['mutationInventory']
    result = faults.verify_outcomes(scenario()['zip219_mutations'], inventory['planned'], report['challenges'],
                                    checked, context=ctx)
    require(result == inventory, 'missing mutation receipts')


def run(root, output, arguments):
    from qualification import run_process, run_unittest_controls
    require(root == ROOT, 'wrong ZIP 219 tree')
    selected = scenario()
    partial = arguments.partial_qualification
    cases, artifacts = partial.cases, partial.artifacts
    partial.report = lambda: {'component': GATE}
    binding = context()
    lake = binding['toolchain']['command']
    digest = arguments.expected_contract_digest
    require(digest == integrity.read_contract(root / 'requirements/current-contract.json')['digest'],
            'wrong independently selected contract')
    for label, (cwd, command) in commands(lake, digest).items():
        run_process(cwd, output, label, command, cases, timeout=1200)
        cases[-1]['cwd'] = str(cwd)
    built = outputs()
    artifacts.extend(built.values())
    stages = list(cases)
    audited = audit.audit(binding)
    audit_path = output / AUDIT
    audit_path.write_text(json.dumps(audited, separators=(',', ':'), sort_keys=True) + '\n')
    report = {'context': binding, 'contractDigest': digest, 'buildOutputs': built,
              'stages': stages, 'audit': identity(audit_path)}
    artifacts.append(report['audit'])
    ctx = verify_build(output, report, binding)
    rows = corpus.cases()
    hashes = corpus.validate_inventory(rows)
    path = output / 'zip219-requests.jsonl'
    with path.open('x') as stream:
        for row in rows:
            stream.write(json.dumps(row['request'], separators=(',', ':')) + '\n')
    _, stdout, _ = run_process(root / 'lean', output, 'zip219-reference', [built[PROBE]['path']], cases,
                               timeout=60, stdin=path)
    cases[-1]['cwd'] = str(root / 'lean')
    checked = compare_rows(rows, read_rows(Path(stdout)))
    report.update(dispatch=cases[-1], referenceCases=checked, controls=controls(checked),
                  caseFamilies=dict(Counter(r['family'] for r in rows)))
    verify_dispatch(output, report)
    families, tests, _ = run_unittest_controls(root, output, gate=GATE, tests=('zip219_reference_controls.py',),
                                               family='zip219-literals')
    cases.extend(tests)
    required = selected['zip219_mutations']
    planned, challenges = faults.run(ctx, checked, cases, artifacts, required=required)
    inventory = faults.verify_outcomes(required, planned, challenges, checked, context=ctx)
    report.update(mutationInventory=inventory, challenges=challenges)
    guards = preservation.run(root, output, lake, cases, artifacts, arguments.corpus)
    report['preservation'] = guards
    evidence = output / 'zip219-evidence.json'
    evidence.write_text(json.dumps(report, sort_keys=True, separators=(',', ':')) + '\n')
    sealed = identity(evidence)
    artifacts.append(sealed)
    runner = 'zip219_runner_controls.py'
    counts, tests, _ = run_unittest_controls(root, output, gate=GATE, tests=(runner,),
        family='zip219-runner-controls', script_args={runner: (str(evidence),)})
    cases.extend(tests)
    families.update(counts)
    families.update({'zip219-reference': len(checked), 'zip219-controls': len(report['controls']),
                     'zip219-mutations': len(challenges), 'zip219-guards': sum(len(guards[k])
                        for k in ('shieldedGuards','rawCases','nativeCases','bypass','deposit'))})
    require(sorted(families) == sorted(selected['required_families']) and all(families.values()),
            'wrong or empty ZIP 219 families')
    require(context() == binding, 'source or toolchain changed during qualification')
    for invocation in cases:
        artifacts.extend(invocation[key] for key in ('stdin','stdout','stderr') if key in invocation)
    for saved in artifacts:
        require(identity(Path(saved['path'])) == saved, f"changed ZIP 219 artifact: {saved['path']}")
    partial.execution_accounting = {'unit': 'experimental component and preservation observations',
        'sourceSha256': binding['sourceSha256'], 'contractDigest': digest,
        'evidence': sealed, 'audit': report['audit'], 'requestSha256ById': hashes,
        'mutations': inventory, 'probe': built[PROBE]}
    return families, cases, artifacts
