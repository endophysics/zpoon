"""Mandatory local SHA checks and separately provisioned native qualification."""
from pathlib import Path
import sys

import concrete_sha_script as script
import concrete_sha_vectors as vectors
from historical_mutation import lean_inventory
from integrity import verify_artifact_groups
from lean_artifacts import checked_lean_toolchain, selected_lake
from lean_header import private_imports
from observations import canonical_hash, identity, sha256
from qualification import (MANDATORY_CASES, SHA_TESTS, discovery_identities, parse_unittest_count,
                           require, run_process, run_unittest_controls, unittest_identities)
from review_transport import archive_files, load

FAST = 'concrete-sha-fast'
NATIVE = 'concrete-sha-native'
AUDIT = 'Tests.ConcreteShaDependencies'
BUILD = ['build', '+' + AUDIT, 'sha256_vectors', 'script_vm_probe']
PRIVATE = ['env', 'lean', 'Tests/ConcreteShaDependencies.lean']
ROOT = Path(__file__).resolve().parents[1]
SHA = 'Zcash.Primitives.Sha256.'
HIST = 'Zcash.Validation.Historical.'
ACTOR = 'Zcash.Runtime.Historical.'
PRE = 'Zcash.Transaction.Identity.PreV5.'
CLAIMS = [SHA + name for name in ('hash_eq_model', 'double_eq_model', 'lengthBytes_no_wrap',
                                    'bytes_bits_roundtrip', 'Batch.localExchange_iff')] + [
    PRE + 'original_batch', HIST + 'ConcreteSha.validateExact_source', HIST + 'ConcreteSha.validateExactM_installed',
    HIST + 'ConcreteSha.Installed.input_source', HIST + 'ScriptSha.signing_dispatch', HIST + 'ScriptSha.hash160_binding']
PATHS = [ACTOR + 'MixedBlockProbe.serveCheckedHistory', HIST + 'ConcreteSha.prepareObservedM',
         HIST + 'ConcreteSha.finishObservedM', ACTOR + 'SaplingTreePureReplay.shaExact',
         ACTOR + 'ScriptTrace.answer', SHA + 'hash']
RUNTIME = [ACTOR + 'MixedBlockProbe.run', SHA + 'hash', SHA + 'Model.hash',
           HIST + 'ConcreteSha.validateExactM', PRE + 'decodeLocal']


def arguments(commands):
    fast = commands.add_parser(FAST, help='private SHA audit, compiled vectors, local VM and reader controls')
    fast.set_defaults(run_component=run_fast)
    native = commands.add_parser(NATIVE, help='paired Script and history, compiled runtime mutations')
    for key in ('script-capsule', 'sha-backend', 'blake-backend', 'note-tree-backend'):
        native.add_argument('--' + key, type=Path, required=True)
    native.add_argument('--expected-contract-digest', required=True)
    native.add_argument('--timeout', type=int, default=1800, help='seconds per history actor')
    from concrete_sha_native import run
    native.set_defaults(run_component=run)


def audit_inventory(text):
    lines = text.splitlines()
    require('sorryAx' not in text and 'error:' not in text, 'unproved or failed SHA audit')
    require([line for line in lines if line.startswith('CONCRETE_SHA_TIMING ')] ==
            ['CONCRETE_SHA_TIMING replay publish clock 9', 'CONCRETE_SHA_TIMING refusal publish clock 9'],
            'missing deterministic timing witnesses')
    observed = {}
    for kind, expected in [('AUDIT', CLAIMS), ('TYPE', CLAIMS), ('PATH', PATHS), ('RUNTIME', RUNTIME)]:
        rows = [line.split() for line in lines if line.startswith('CONCRETE_SHA_' + kind + ' ')]
        names = [row[1].removesuffix(':') for row in rows]
        require(names == expected, 'missing or substituted SHA ' + kind)
        if kind == 'RUNTIME':
            require(all(int(row[2]) > 0 for row in rows), 'empty runtime closure')
        observed[kind] = names
    return observed


def check_tests(cases):
    required = {Path(f).stem: names for f, names in MANDATORY_CASES.items()
                if f.startswith('test_concrete_sha_') or f == 'test_sha_delivery.py'}
    require(required and sorted(c['label'] for c in cases) == sorted(required), 'missing SHA test family')
    total = 0
    for case in cases:
        label = case['label']
        passed = case['passedTestIds']
        require(case['exitCode'] == case['skipped'] == 0 and
                case['testsRun'] == case['executions'] == len(set(passed)) == len(passed) > 0 and
                {label + '.' + name for name in required[label]} <= set(passed), label + ': required tests not run')
        total += len(passed)
    return total


def fast_families(audit, vectors_result, direct, tests):
    # The counts come from checked observations, never a successful process exit.
    work = {'private-theorems': len(audit['AUDIT']), 'runtime-paths': len(audit['PATH']),
            'runtime-closures': len(audit['RUNTIME']), 'vectors': len(vectors_result['rows']),
            'batch': len(vectors_result['batch']), 'lengths': len(vectors_result['lengths']),
            'direct-vm': direct['requests'], 'reader-controls': check_tests(tests)}
    require(all(type(n) is int and n > 0 for n in work.values()), 'SHA gate omitted required work')
    return work


def _log(output, case):
    require(case['exitCode'] == 0, 'failed SHA command: ' + case['label'])
    parts = []
    for stream in ('stdout', 'stderr'):
        path = output / (case['label'] + '.' + stream + '.log')
        original = case[stream]
        require(identity(path) | {'path': original['path']} == original, 'changed SHA ' + stream)
        parts.append(path.read_text())
    return ''.join(parts)


def verify_vectors(data, build, private, binary):
    """Check fresh and detached evidence identically, without executing recorded paths."""
    producer = vectors.verify(data)
    lake = build[0]
    require(isinstance(lake, str) and lake and build == [lake, *BUILD] and private == [lake, *PRIVATE]
            and producer['lean_command'] == [lake, 'env', 'lean', '--version'], 'inconsistent SHA Lake selection')
    checked_lean_toolchain(ROOT, producer['lean_version'])
    require(producer['command'] == [binary['path']] and producer['binary_path'] == binary['path']
            and producer['binary_sha256'] == binary['sha256'] and
            producer['source_sha256'] == sha256(ROOT/'lean/Tests/Sha256Vectors.lean'), 'vector executable mismatch')


def verify_fast(output):
    """Reconsume an issued fast receipt without executing tools from the evidence."""
    receipt = load(output / 'receipt.json')
    require(receipt['gate'] == FAST and receipt['status'] == 'passed' and receipt['failure'] is None,
            'not a passing fast SHA receipt')
    build, private, execution, vm, *tests = receipt['cases']
    require([c['label'] for c in (build, private, execution, vm)] == ['build', 'private', 'vectors', 'direct-vm'],
            'missing SHA execution')
    _log(output, build)
    audit = audit_inventory(_log(output, private))
    require(private['inventory'] == audit and private['source'] == sha256(ROOT/'lean/Tests/ConcreteShaDependencies.lean')
            and build['leanSources'] == canonical_hash(lean_inventory(ROOT/'lean')), 'private SHA source mismatch')
    _log(output, execution)
    data = output / 'vectors'
    verify_vectors(data, build['command'], private['command'], execution['binary'])
    direct = script.verify_local(output/'direct')
    require(vm['producer'] == load(output/'direct/producer.json') and vm['observations'] == direct,
            'direct VM producer mismatch')
    for case in tests:
        source = ROOT/'tests'/(case['label'] + '.py')
        require(sha256(source) == case['script']['sha256'], 'changed reader control')
        discovered = discovery_identities(source, _log(output, case['discovery']))
        result = _log(output, case)
        total, skipped = parse_unittest_count(result, source.stem)
        require((total, skipped) == (case['testsRun'], 0) and case['passedTestIds'] == discovered ==
                unittest_identities(result, source.stem, total, source.stem), 'wrong reader control inventory')
    work = fast_families(audit, load(data/'observation.json'), direct, tests)
    require(work == receipt['families'] and sum(work.values()) == receipt['executions'], 'SHA work mismatch')
    return work


def run_fast(root, output, args):
    require(root == ROOT, 'SHA qualification must run from the selected checkout')
    package = root/'lean'
    lake = selected_lake()
    cases = []
    run_process(package, output, 'build', [lake, *BUILD], cases)
    modules = [name.removeprefix('import all ') for name in
               private_imports(package, [AUDIT, 'Tests.Sha256Vectors', 'Tests.ScriptVM'])]
    verify_artifact_groups(root, modules, lake=lake)
    cases[-1].update(leanSources=canonical_hash(lean_inventory(package)), modules=modules)
    text, _, _ = run_process(package, output, 'private', [lake, *PRIVATE], cases)
    audit = audit_inventory(text)
    cases[-1].update(inventory=audit, source=sha256(package/'Tests/ConcreteShaDependencies.lean'))
    binaries = package/'.lake/build/bin'
    binary = identity(binaries/'sha256_vectors', executable=True)
    data = output/'vectors'
    run_process(root, output, 'vectors', [sys.executable, '-B', str(root/'tools/concrete_sha_vectors.py'),
                'run', '--probe', binary['path'], '--output', str(data)], cases)
    # Re-read complete work, even if a producer was replaced by a zero-exit command.
    verify_vectors(data, cases[0]['command'], cases[1]['command'], binary)
    cases[-1].update(binary=binary)
    direct = script.run_local(binaries/'script_vm_probe', output/'direct')
    cases.append(dict(label='direct-vm', producer=load(output/'direct/producer.json'), observations=direct))
    _, controls, _ = run_unittest_controls(root, output, gate=FAST, tests=SHA_TESTS, family='SHA readers')
    work = fast_families(audit, load(data/'observation.json'), direct, controls)
    artifacts = [identity(output/name) for name in sorted(archive_files(output)) if not name.endswith('.log')]
    return work, cases + controls, artifacts
