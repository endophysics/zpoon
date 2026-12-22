"""Historical transparent spending. A sealed run is rechecked without running its binaries."""
from collections import Counter
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import historical_script_qualification as historical

from historical_capture import records
from historical_v5_bytes import _strict_equal
from integrity import read_contract
from observations import identity, source_closure
from qualification import require, run_process
from script_sigops_exchange import wire
import script_vm_history as history
import script_vm_instrument as instrument
import script_vm_mutations as mutations
import script_vm_native as native
import script_vm_reference as reference

GATE = 'script-vm'
TARGET = 'script_vm_probe'
NATIVE = 'script-vm-observe'
SOURCES = (
    'tools/script_vm_qualification.py', 'tools/script_vm_history.py', 'tools/script_vm_reference.py',
    'tools/script_vm_composed.py', 'tools/script_vm_fork.py', 'tools/v4_signature_digest_cases.py',
    'tools/historical_script_history.py', 'tools/historical_script_reference.py', 'tools/sprout_cases.py',
    'tools/v3_signature_digest_cases.py', 'tests/historical_script_cases.json',
    'tools/historical_script_qualification.py', 'tests/test_historical_script_reference.py',
    *('lean/Zcash/Transaction/SignatureDigest/Sprout/' + f + '.lean' for f in
      ('Context','Spec','Exec','Proofs','WireBounds','NoninterferenceProofs')),
    *('lean/Zcash/Transaction/SignatureDigest/ScriptZip' + f + '.lean' for f in ('Spec','Exec','Proofs')),
    'tools/mixed_block_reference.py', history.composed.POW,
    'tools/script_vm_native.py', 'tools/script_vm_instrument.py', 'tools/script_vm_mutations.py',
    'tools/lean_header.py', 'tools/lean_artifacts.py', 'tools/v5_wire_mutations.py',
    'tools/historical_mutation.py',
    'tools/script_caller_witness.py', 'lean/Tests/ScriptCallerWitness.lean',
    'tools/script_vm_capsule.py', 'tools/review_transport.py', 'tools/script_sigops_exchange.py',
    'tools/script_sigops_jobs.py', 'tools/script_sigops_route.py', 'tools/utxo_provenance_reference.py',
    'tools/zip244_reference.py', 'tools/zip229_reference.py', 'tools/qualification.py', 'tools/execution.py',
    'tests/test_script_vm_reference.py', 'tests/test_script_vm_capsule.py',
    'lean/Tests/ScriptVM.lean', 'lean/Tests/ScriptVMMutationWitness.lean', 'lean/Tests/ScriptVMDependencies.lean',
    'lean/Tests/UtxoMixedExecution.lean', 'examples/downstream/ScriptExecution.lean',
    'examples/downstream/ScriptExecutionExamples.lean', 'examples/downstream/lakefile.toml',
    'examples/downstream/lean-toolchain', 'lean/Zcash/Runtime/Historical/ScriptProbe.lean',
    'lean/Zcash/Runtime/Historical/SaplingTree.lean', 'lean/Zcash/Runtime/Historical/SaplingTreePureReplay.lean',
    'lean/Zcash/Validation/Historical/SaplingTreeValidation.lean', 'lean/Zcash/Validation/Historical/SaplingTreeStaged.lean',
    'crates/offline-native/src/historical/note_tree_probe.rs',
    'lean/Zcash/Runtime/Historical/ScriptBackend.lean', 'lean/Zcash/Runtime/Historical/ScriptTrace.lean',
    'lean/Zcash/Runtime/Historical/MixedBlockProbe.lean', 'lean/Zcash/Primitives/Historical/Types.lean',
    'lean/Zcash/Validation/Historical/MixedBlockValidationExec.lean',
    'lean/Zcash/Validation/Historical/MixedBlockValidationProofs.lean',
    'lean/Zcash/Chain/Historical/ScriptExecutionProofs.lean',
    *('lean/Zcash/Validation/Historical/Script' + file + '.lean' for file in
      ('DigestSpec', 'DigestExec', 'DigestProofs', 'ExecutionSpec', 'ExecutionExec', 'ExecutionProofs', 'StagedProofs')),
    *('lean/Zcash/Pools/Transparent/Script/VM/' + file + '.lean' for file in
      ('Types','Values','Local','Plan','Meaning','Replay','SigningSpec','SigningExec','SigningProofs','Spec','Exec',
       'Witness','CoreProofs','LocalProofs','PushProofs','SkipProofs','IfProofs','EndProofs','TimeProofs',
       'PlainProofs','CryptoProofs','Proofs','DemandProofs')),
    'crates/offline-native/Cargo.lock', 'crates/offline-native/Cargo.toml',
    'crates/offline-native/src/bin/script-vm-observe.rs', 'crates/offline-native/src/historical/script_primitives.rs',
    'crates/offline-native/src/historical/main.rs', 'crates/offline-native/src/historical/nu5_primitives.rs',
    'requirements/vendor-zebra.json', 'profiles/configured-regtest-nu7.json', 'toolchains.lock.toml',
)
REPLAY = {'missing':'missing', 'surplus':'surplus', 'reorder':'foreign', 'foreign':'foreign',
          'width':'width', 'stale':'foreign', 'ignored':'foreign', 'false':'semantic'}
FAMILIES = {'script-' + name for name in ('framing_push_limits', 'numeric_stack', 'control_disabled',
            'hash_verify', 'phases_p2sh', 'cltv', 'signature_der_keys', 'multisignature', 'digest_modes',
            'native-v5', 'native-v6', 'discrepancy', 'policy', 'continuation', 'mutations', 'evidence')}
FAMILIES.update(history.CASES.values())
FAMILIES.update(('script-downstream', 'script-historical-raw', 'script-historical-execution', 'script-v4-overlap'))
EXAMPLES = ((300, 5), (425, 6))
EXE = 'script_execution_examples'
CONTROLS = ('same-count-family', 'same-count-case', 'substituted-stage', 'copied-digest', 'repaired-occurrence')


def arguments(parser):
    for arg in ('inputs', 'native-dir', 'sha-backend', 'blake-backend'):
        parser.add_argument('--' + arg, type=Path, required=True)
    parser.set_defaults(run_component=run)


def _schedule():
    components = reference.cases()
    families = reference.families()
    fixtures = native.fixture_requests()
    refusals = native.refusal_requests()
    inputs, expected, inventory = [], [], []
    for row in components:
        key = row['id']
        family = next((name for name, ids in families.items() if key in ids), None)
        require(family is not None, 'unassigned Script witness: ' + key)
        inputs.append(row)
        predicted = reference.expected(row)
        expected.append(predicted)
        inventory.append((key, 'script-' + family, 'component', 'component.json'))
        # Real cryptographic trials and the prohibited-message discrepancy
        # have their own signed fixtures. No fabricated result enters C++.
        if not row['results'] and predicted['status'] not in ('hashType', 'single'):
            fixtures.append(native.program_request(row, predicted))
    for case in fixtures:
        request = case['request']
        key = request['id']
        events = case['events']
        status = case.get('failure', 'ok' if case['valid'] else 'falseTop')
        family = 'script-native-' + key[:2]
        if 'normativeFailure' in case:
            status = {'undefined':'hashType', 'single-missing':'single'}[case['normativeFailure']]
            family, events = 'script-discrepancy', events[:-1]
        response = dict(id=key, status=status, events=events)
        stage = 'native-program' if case['family'] == 'native-program' else 'signing'
        inventory.append((key, family, stage, 'component.json'))
        if case['family'] == 'p2sh-trials-followup':
            request = {**request, 'challenge':True}
            response = dict(original=response, replay=REPLAY)
            inventory.extend((key + '-' + name, 'script-continuation', 'replay', 'component.json') for name in REPLAY)
        inputs.append(request)
        expected.append(response)
    for request in refusals:
        inputs.append(request)
        expected.append(dict(id=request['id'], status='source', events=[]))
        inventory.append((request['id'], 'script-policy', 'source', 'component.json'))
    for row in historical.ref.cases():
        raw = row['family'] == 'raw'
        inventory.append((row['id'], 'script-historical-raw' if raw else 'script-historical-execution',
                          'preimage' if raw else 'signed-inputs', 'historical/output.jsonl'))
    inventory.extend((r['request']['id'], 'script-v4-overlap', 'native-trial', 'historical/instrumented.json')
                     for r in historical.zebra_cases())
    inventory.extend((name, family, history.stage(name), 'history/report.json') for name, family in history.CASES.items())
    inventory.extend((f'downstream-v{v}-h{h}', 'script-downstream', 'accepted-example', 'examples.json')
                     for h, v in EXAMPLES)
    inventory.extend((name, 'script-mutations', 'mutant', 'mutations/report.json') for name in mutations.IDS)
    inventory.extend((name, 'script-evidence', 'reader', 'controls.json') for name in CONTROLS)
    require(len({i[0] for i in inventory}) == len(inventory) and {i[1] for i in inventory} == FAMILIES,
            'duplicate Script witness or missing mandatory family')
    return inputs, expected, fixtures, refusals, inventory


def _inventory(inventory, cases, families):
    _strict_equal([{k:v for k,v in c.items() if k != 'evidence'} for c in cases],
                  [dict(id=name, family=family, stage=stage, executions=1) for name,family,stage,_ in inventory],
                  'ordered Script VM inventory')
    _strict_equal(families, dict(Counter(c[1] for c in inventory)), 'Script VM family totals')


def _control_results(inventory, cases, families, fixtures, plain, traced, build):
    changed = dict(families)
    changed['foreign'] = changed.pop('script-native-v5')
    duplicate = [cases[1], *cases[1:]]
    wrong_stage = [{**cases[0], 'stage':'checked-history'}, *cases[1:]]
    wrong_digest = deepcopy(traced)
    rows = wrong_digest['observations']
    rows[0]['events'][-1]['digest'] = rows[1]['events'][-1]['digest']
    # Repair both response and echo in both routes, but not the selected original.
    a,b = deepcopy(plain), deepcopy(traced)
    for run in (a, b):
        first = run['observations'][0]
        first['request']['occurrence'] += 1
        first['response']['source']['occurrence'] += 1
    refused = []
    for name, action, args in (
        ('same-count-family', _inventory, (inventory, cases, changed)),
        ('same-count-case', _inventory, (inventory, duplicate, families)),
        ('substituted-stage', _inventory, (inventory, wrong_stage, families)),
        ('copied-digest', native.compare, (fixtures, plain, wrong_digest, build)),
        ('repaired-occurrence', native.compare, (fixtures, a, b, build)),
    ):
        try:
            action(*args)
        except ValueError as exc:
            refused.append({'id':name, 'refusal':str(exc)})
        else:
            raise ValueError('accepted Script evidence mutation: ' + name)
    return refused


def _build(output):
    # Keep the actual C++ diff inputs and both lockfiles; no writes to the
    # vendor tree, Cargo source cache or selected first-party workspace.
    dest = output / 'instrumentation'
    dest.mkdir()
    with tempfile.TemporaryDirectory(prefix='zpoon-script-build-') as tmp:
        workspace = Path(tmp) / 'patched'
        instrument.prepare_instrumented_copy(workspace)
        target = Path(tmp) / 'target'
        if os.environ.get('CARGO_TARGET_DIR'):
            external = Path(os.environ['CARGO_TARGET_DIR']).resolve()
            if not external.is_relative_to(instrument.ROOT):
                target = external.parent / 'vm-target'
        build = instrument.build_instrumented(workspace, target)
        binary = dest / NATIVE
        shutil.copy2(build['binary'], binary)
        build['binary'] = str(binary)
        cargo = Path(os.environ.get('CARGO_HOME', Path.home()/'.cargo'))
        original, = (cargo/'registry/src').glob('index.crates.io-*/libzcash_script-0.2.0')
        cpp = 'depend/zcash/src/script/interpreter.cpp'
        shutil.copyfile(original / cpp, dest / 'original.cpp')
        shutil.copyfile(workspace / 'libzcash_script' / cpp, dest / 'instrumented.cpp')
        shutil.copyfile(workspace / 'workspace/crates/offline-native/Cargo.lock', dest / 'Cargo.lock')
    return build


def _build_examples(root, output, commands):
    # Like zpoon.pure_check, don't generate a Lake manifest in the source closure.
    with tempfile.TemporaryDirectory(prefix='zpoon-script-consumer-') as tmp:
        consumer = Path(tmp)
        original = root / 'examples/downstream'
        config = (original/'lakefile.toml').read_text().replace('"../../lean"', json.dumps(str(root/'lean')))
        (consumer/'lakefile.toml').write_text(config)
        for name in ('lean-toolchain', 'ScriptExecution.lean', 'ScriptExecutionExamples.lean'):
            shutil.copyfile(original/name, consumer/name)
        run_process(consumer, output, 'examples-build', [os.environ.get('ZPOON_LAKE', 'lake'), 'build', EXE], commands)
        return shutil.copy2(consumer/'.lake/build/bin'/EXE, output/EXE)


def _example_command(binary, directory):
    return [binary, str(directory/'script-history.stdout.jsonl'),
            *(str(directory/f'original-{h}-1-0.json') for h, _ in EXAMPLES)]


def _check_examples(output, programs, original, checked):
    report, = records((output/'examples.json').read_bytes())
    build, run = report['commands']
    require(build['command'][1:] == ['build', EXE] and run['command'] == _example_command(
        programs['examples']['path'], original/'history'), 'downstream invocation')
    for command, label in ((build, 'examples-build'), (run, 'examples')):
        require(command['label'] == label and command['exitCode'] == 0, 'downstream command failed')
        for stream in ('stdout', 'stderr'):
            checked(command[stream], output/f'{label}.{stream}.log')
    expected = []
    with (output/'history/script-history.stdout.jsonl').open('rb') as rows:
        wanted = {f'original-{h}': (h, v) for h, v in EXAMPLES}
        for line in rows:
            row = json.loads(line)
            selected = wanted.get(row.get('request', {}).get('id'))
            if selected is None: continue
            h, v = selected
            trace, = [t for t in row['scriptTrace'] if t['job']['txIndex'] == 1]
            first, = trace['inputs']
            event = first['events'][2]
            require(row['status'] == 'ok' and trace['version'] == v and first['inputIndex'] == 0 and
                    event['kind'] == 'verify' and event['result'] is True, 'not a checked verification')
            expected.append(dict(height=h, version=v, txIndex=1, inputIndex=0, eventIndex=2, event=event,
                                 refused=['request', 'key', 'digest']))
    require(len(expected) == len(EXAMPLES), 'incomplete downstream inventory')
    _strict_equal(records((output/'examples.stdout.log').read_bytes()), expected, 'accepted downstream events')


def _programs(root, args):
    lean = root / 'lean/.lake/build/bin'
    lake = os.environ.get('ZPOON_LAKE', 'lake')
    prefix = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()
    return dict(python=Path(sys.executable), lean=Path(prefix) / 'bin/lean',
                worker=lean/'historical_worker', probe=lean/'mixed_block_commitments_probe',
                script=lean/TARGET, native=args.native_dir/'historical-canopy-reference',
                observer=args.native_dir/NATIVE, instrumented=args.instrumented, sha=args.sha_backend,
                blake=args.blake_backend, examples=args.examples)


def _check_native(component, fixtures, refusals, programs, build):
    for group, requests, compare in [('transactions',fixtures,native.compare),('policy',refusals,native.compare_refusals)]:
        a, b = component[group]
        for role, run in (('observer', a),('instrumented', b)):
            require(run['binary'] == programs[role]['path'] and run['binarySha256'] == programs[role]['sha256'],
                    'wrong native Script image')
        require(not any(row['events'] for row in a['observations']), 'trace attributed to plain image')
        compare(requests, a, b, build)


def run(root, output, args):
    from zpoon import toolchain_identities
    root, output = root.resolve(strict=True), output.resolve(strict=True)
    source = source_closure(root)
    contract = read_contract(root / 'requirements/current-contract.json')['digest']
    inputs, expected, fixtures, refusals, inventory = _schedule()
    build = args.build_identity = _build(output)
    args.instrumented = Path(build['binary'])
    examples = []
    args.examples = _build_examples(root, output, examples)
    programs = {k:identity(v, executable=True) for k,v in _programs(root, args).items()}
    args.worker, args.mixed_probe = Path(programs['worker']['path']), Path(programs['probe']['path'])
    sources = [identity(root / p) for p in (*SOURCES, 'requirements/current-contract.json')]
    files = [*sources, *programs.values()]
    deps = dict(sourceSha256=source, contractDigest=contract, toolchains=toolchain_identities(native=True),
                files=files, programs=programs, build=build)
    (output/'dependencies.json').write_bytes(wire(deps))
    stdin = output / 'component.input.jsonl'
    stdin.write_bytes(b''.join(map(wire, inputs)))
    commands = []
    argv = [programs[key]['path'] for key in ('script','native')]
    _, stdout, _ = run_process(root, output, 'component', argv, commands, stdin=stdin, timeout=120)
    _strict_equal(records(Path(stdout).read_bytes()), expected, 'candidate Script results and requests')
    component = {'commands':commands}
    for name, requests in [('transactions', [case['request'] for case in fixtures]), ('policy', refusals)]:
        component[name] = [native.run_observations(programs['observer']['path'], requests),
                           native.run_observations(args.instrumented, requests, trace=True)]
    _check_native(component, fixtures, refusals, programs, build)
    (output/'component.json').write_bytes(wire(component))
    instrumentation = output/'instrumentation/producer.json'
    instrumentation.write_bytes(wire(build))
    historical.run(SimpleNamespace(output=output/'historical', probe=Path(programs['script']['path']),
                     provider=Path(programs['native']['path']), observer=Path(programs['observer']['path']),
                     instrumentation=instrumentation))
    history.run(root, output/'history', args)
    run_process(root, output, 'examples', _example_command(programs['examples']['path'], output/'history'), examples)
    (output/'examples.json').write_bytes(wire(dict(commands=examples)))
    mutations.run(root, output)
    cases = [dict(id=key, family=family, stage=stage, executions=1) for key,family,stage,_ in inventory]
    families = dict(Counter(row['family'] for row in cases))
    controls = _control_results(inventory, cases, families, fixtures, *component['transactions'], build)
    (output/'controls.json').write_bytes(wire(dict(controls=controls)))
    artifacts = [identity(p) for p in sorted(output.rglob('*')) if p.is_file()]
    by_path = {a['path']:a for a in artifacts}
    for case, (_,_,_,suffix) in zip(cases, inventory, strict=True):
        case['evidence'] = by_path[str(output/suffix)]
    require(source_closure(root) == source, 'Script source changed during capture')
    check_evidence(output, cases, families)
    return families, cases, artifacts


def check_evidence(output, cases, families, resolve=lambda path: Path(path)):
    output = Path(output)
    inputs, expected, fixtures, refusals, inventory = _schedule()
    _inventory(inventory, cases, families)
    def checked(item, at=None):
        path = Path(resolve(item['path']))
        if at is not None:
            require(path == at, 'substituted Script evidence role')
        _strict_equal({**identity(path), 'path':item['path']}, item, 'Script evidence bytes')
        return path
    for suffix in dict.fromkeys(i[3] for i in inventory):
        group = [c['evidence'] for c, i in zip(cases, inventory, strict=True) if i[3] == suffix]
        require(all(item == group[0] for item in group), 'inconsistent case evidence')
        checked(group[0], output/suffix)
    deps, = records((output/'dependencies.json').read_bytes())
    programs, build = deps['programs'], deps['build']
    require(list(programs) == ['python','lean','worker','probe','script','native','observer','instrumented','sha','blake','examples'],
            'wrong Script program inventory')
    sources = deps['files'][:len(SOURCES)+1]
    require(deps['files'] == [*sources,*programs.values()], 'missing executable dependency')
    root = Path(sources[0]['path']).parents[1]
    for item, name in zip(sources, (*SOURCES,'requirements/current-contract.json'), strict=True):
        require(item['path'] == str(root/name), 'wrong Script source role: ' + name)
        checked(item)
    for item in programs.values(): checked(item)
    require(read_contract(Path(resolve(sources[-1]['path'])))['digest'] == deps['contractDigest'], 'contract mismatch')
    if output == Path(cases[0]['evidence']['path']).parent:
        require(source_closure(root) == deps['sourceSha256'], 'stale Script source')
    inst = output/'instrumentation'
    require(programs['instrumented']['sha256'] == build['binarySha256'] and
            programs['instrumented']['path'] == build['binary'] and Path(resolve(build['binary'])) == inst/NATIVE,
            'wrong instrumented binary')
    require(instrument._instrument((inst/'original.cpp').read_text()) == (inst/'instrumented.cpp').read_text(),
            'not the pinned instrumentation')
    for field, path in [('originalCppSha256', inst/'original.cpp'), ('instrumentedCppSha256', inst/'instrumented.cpp'),
                        ('isolatedLockSha256', inst/'Cargo.lock'), ('instrumenterSha256', Path(instrument.__file__)),
                        ('originalLockSha256', Path(resolve(str(root/'crates/offline-native/Cargo.lock')))),
                        ('observerSha256', Path(resolve(str(root/'crates/offline-native/src/bin/script-vm-observe.rs')))),
                        ('manifestSha256', Path(resolve(str(root/'crates/offline-native/Cargo.toml'))))]:
        require(identity(path)['sha256'] == build[field], 'instrumentation mismatch: ' + field)
    component, = records((output/'component.json').read_bytes())
    command, = component['commands']
    require(command['command'] == [programs[k]['path'] for k in ('script','native')] and command['exitCode'] == 0,
            'wrong Script probe invocation')
    stdin = checked(command['stdin'], output/'component.input.jsonl')
    stdout = checked(command['stdout'], output/'component.stdout.log')
    checked(command['stderr'], output/'component.stderr.log')
    _strict_equal(records(stdin.read_bytes()), inputs, 'Script probe requests')
    _strict_equal(records(stdout.read_bytes()), expected, 'Script verdict, trace and reply association')
    _check_native(component, fixtures, refusals, programs, build)
    report, = records((output/'history/report.json').read_bytes())
    _strict_equal(report['buildIdentity'], build, 'checked history native build')
    _strict_equal(report['executables'], {k:v for k,v in programs.items() if k not in ('python','lean','script','examples')},
                  'history binaries')
    _strict_equal(report['inputs']['solutions'], next(
        item for item in sources if item['path'] == str(root/history.composed.POW)), 'sibling solution source')
    _strict_equal(json.loads((inst/'producer.json').read_bytes()), build, 'instrumentation record')
    old = json.loads((output/'historical/producer.json').read_bytes())
    _strict_equal(old['instrumentation'], build, 'historical observer build')
    for role, name in [('probe','script'), ('provider','native'), ('observer','observer')]:
        _strict_equal(old[role], programs[name], 'historical '+role)
    historical.check(output/'historical')
    history.check(output/'history', resolve)
    checked(programs['examples'], output/EXE)
    _check_examples(output, programs, Path(cases[0]['evidence']['path']).parent, checked)
    _strict_equal(mutations.check(output, resolve, compiler=programs['lean']), list(mutations.IDS), 'Script mutation controls')
    retained, = records((output/'controls.json').read_bytes())
    _strict_equal(retained, dict(controls=_control_results(inventory, cases, families, fixtures,
                                                           *component['transactions'], build)), 'evidence controls')
