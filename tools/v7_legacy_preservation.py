#!/usr/bin/env python3
"""Portable, externally pinned preservation evidence for V7 legacy authorization.

The index is an inventory, not an authenticity anchor. Its digest must be bound
by the independently communicated legacy delivery descriptor. Verification reads
observations with the installed readers and never executes retained programs.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import review_transport as transport
import script_vm_capsule
import typed_coin_qualification
import v7_digest_qualification
import v7_legacy_qualification as legacy
from nu8_capability_qualification import RAW_CASES, raw_cases
from qualification import CATALOG_TESTS, MANDATORY_CASES, parse_unittest_count, unittest_identities
from v7_digest_json import load

ROOT = Path(__file__).resolve().parents[1]
INDEX = 'index.json'
RAW = 'lean/.lake/build/bin/historical_nu8_raw_probe'
DRIVER = 'Tests/V7LegacyPreservation.lean'
IMPACT = {
    'Script.VM.{Types,Spec,Exec,Proofs,SigningSpec,SigningExec,SigningProofs}': ['script', 'legacy', 'pure'],
    'Historical.ScriptExecutionSpec, ScriptExecutionProofs and ScriptTrace': ['script', 'coins', 'digests', 'pure'],
    'Authorization.Scope, submit_iff and bound': ['coins', 'digests', 'legacy', 'pure'],
    'Legacy.Authorized.{row,groups_exact,empty} and every_input': ['coins', 'digests', 'legacy', 'pure'],
    'Legacy.OriginalJob.{operands,verification} and Execution.trial': ['script', 'legacy', 'pure'],
    'Legacy.replay_iff, construct, scan_success and check_iff': ['legacy', 'pure'],
    'Legacy.finish_script_iff, check_script_ne_ok and failure_preserves': ['legacy', 'pure'],
    'Legacy.rejected_input, rejected_verification and downstream consumer': ['legacy', 'pure'],
    'V7LegacyDriver.response, V7LegacyProbe.run and V7LegacyOutcomes': ['legacy', 'pure'],
    'HistoricalSourceDomain, HistoricalNu8RawProbe and V7LegacyPreservation': ['capability', 'pure'],
    'V7LegacyDependencies, contract, public import graph and catalog': ['legacy', 'pure', 'config', 'docs', 'catalog'],
}
require = transport.require
content = script_vm_capsule.content


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()


def selection(root, vendor, probe, native, contract):
    selected = legacy.inputs(root, probe, vendor, native)
    require(selected['contractDigest'] == contract, 'external contract differs')
    return selected


def standard_commands(contract):
    return {
        'pure': ['python3', '-B', 'tools/zpoon.py', '--expected-contract-digest', contract, 'check'],
        'config': ['python3', '-B', 'tools/zpoon.py', 'config', 'check'],
        'docs': ['python3', '-B', 'tools/zpoon.py', 'docs', '--check'],
        'catalog': ['python3', '-B', 'tools/qualification.py', '--root', '.', '--output', '<catalog>', 'catalog-integrity'],
    }


def invoke(root, output, label, command, *, env=None):
    result = subprocess.run(command, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    (output / (label + '.stdout')).write_bytes(result.stdout)
    (output / (label + '.stderr')).write_bytes(result.stderr)
    require(result.returncode == 0, label + ': command failed, inspect retained logs')


def checks(root, output, vendor, probe, native, contract):
    root = root.resolve(strict=True)
    output = output.resolve()
    require(root == ROOT and not output.is_relative_to(root) and not output.exists(), 'checks requires fresh external output')
    before = selection(root, vendor, probe, native, contract)
    tools = v7_digest_qualification.toolchain(root)
    output.mkdir(parents=True)
    env = dict(os.environ, CARGO_NET_OFFLINE='true', ZPOON_EXPECTED_CONTRACT_SHA256=contract)
    commands = standard_commands(contract)
    for key, command in commands.items():
        actual = [str(output / 'catalog') if arg == '<catalog>' else arg for arg in command]
        invoke(root, output, key, actual, env=env)
    require(before == selection(root, vendor, probe, native, contract) and
            tools == v7_digest_qualification.toolchain(root), 'inputs changed during checks')
    (output / 'checks.json').write_bytes(encoded({'selection': before, 'tools': tools, 'commands': commands,
                                                  'cargoNetOffline': True, 'exit': 0}))


def catalog_check(root, output):
    receipt = load(output / 'receipt.json')
    require(receipt['schemaVersion'] == 1 and receipt['gate'] == 'catalog-integrity' and
            receipt['status'] == 'passed' and receipt['failure'] is None, 'catalog receipt failed')
    cases = receipt['cases']
    require(len(cases) == len(CATALOG_TESTS), 'catalog case inventory differs')
    executions = 0
    for name, row in zip(CATALOG_TESTS, cases, strict=True):
        stem = Path(name).stem
        require(row['label'] == stem and row['exitCode'] == 0 and row.get('timedOut', False) is False and
                row['command'][1:] == ['-B', row['script']['path'], '-v'],
                'catalog case failure: ' + name)
        require({k: row['script'][k] for k in ('bytes', 'sha256')} == content(root / 'tests' / name),
                'catalog script differs: ' + name)
        stdout = output / (stem + '.stdout.log')
        stderr = output / (stem + '.stderr.log')
        for stream, path in (('stdout', stdout), ('stderr', stderr)):
            require({k: row[stream][k] for k in ('bytes', 'sha256')} == content(path), 'catalog log changed')
        text = stdout.read_text() + stderr.read_text()
        total, skipped = parse_unittest_count(text, stem)
        identities = unittest_identities(text, stem, total, stem)
        passed = sorted({case.rsplit('.', 1)[-1] for case in identities})
        require(skipped == 0 and row['testsRun'] == row['executions'] == total and row['skipped'] == 0 and
                row['passedCases'] == passed and
                {stem + '.' + case for case in MANDATORY_CASES.get(name, set())} <= set(identities),
                'catalog observations differ: ' + name)
        executions += total
    require(receipt['families'] == {'catalog-structural': executions} and receipt['executions'] == executions,
            'catalog accounting differs')
    return [{'id': row['label'], 'passedCases': row['passedCases']} for row in cases]


def check_checks(root, directory, selected, tools, contract):
    data = load(directory / 'checks.json')
    require(data == {'selection': selected, 'tools': tools, 'commands': standard_commands(contract),
                     'cargoNetOffline': True, 'exit': 0}, 'standard check selection differs')
    for name in standard_commands(contract):
        content(directory / (name + '.stdout'))
        content(directory / (name + '.stderr'))
    require((directory / 'pure.stdout').read_text().splitlines()[-1] ==
            f'integrity contract {contract} (external expectation checked)', 'pure contract not checked')
    require((directory / 'catalog.stdout').read_text().strip().startswith('catalog-integrity: '),
            'missing catalog result')
    return catalog_check(root, directory / 'catalog')


def script_capture(root, output, vendor, probe, native, contract, inputs, native_dir, sha_backend, blake_backend):
    root, output = root.resolve(strict=True), output.resolve()
    require(root == ROOT and not output.is_relative_to(root) and not output.exists(), 'fresh external Script output required')
    selected = selection(root, vendor, probe, native, contract)
    tools = v7_digest_qualification.toolchain(root)
    output.mkdir(parents=True)
    command = ['python3', '-B', 'tools/qualification.py', '--root', str(root), '--output',
               str(output / 'gate'), 'script-vm', '--inputs', str(inputs.resolve(strict=True)),
               '--native-dir', str(native_dir.resolve(strict=True)), '--sha-backend', str(sha_backend.resolve(strict=True)),
               '--blake-backend', str(blake_backend.resolve(strict=True))]
    invoke(root, output, 'script', command, env=dict(os.environ, CARGO_NET_OFFLINE='true'))
    manifest = script_vm_capsule.export(output / 'gate', output / 'script-vm.tar.gz', root)
    require(selected == selection(root, vendor, probe, native, contract) and
            tools == v7_digest_qualification.toolchain(root), 'inputs changed during Script gate')
    result = _script(output / 'script-vm.tar.gz', manifest, vendor, selected, tools)
    record = {'selection': selected, 'tools': tools, 'scriptManifestSha256': manifest,
              'archive': content(output / 'script-vm.tar.gz'), 'result': result,
              'command': command, 'exit': 0}
    (output / 'script-run.json').write_bytes(encoded(record))


def script_record(directory, archive, manifest, selected, tools, result):
    record = load(directory / 'script-run.json')
    require(record['selection'] == selected and record['tools'] == tools and
            record['scriptManifestSha256'] == manifest and record['archive'] == content(archive) and
            record['result'] == result and record['exit'] == 0, 'foreign Script run wrapper')
    command = record['command']
    require(len(command) == 16 and command[0:3] == ['python3', '-B', 'tools/qualification.py'] and
            command[3] == '--root' and command[5] == '--output' and command[7:9] == ['script-vm', '--inputs'] and
            command[10] == '--native-dir' and command[12] == '--sha-backend' and command[14] == '--blake-backend',
            'wrong Script command')
    content(directory / 'script.stdout')
    content(directory / 'script.stderr')


def cutoff(root, output):
    output.mkdir()
    invoke(root / 'lean', output, 'build', ['lake', 'build', 'historical_nu8_raw_probe', '+Tests.HistoricalSourceDomain'])
    invoke(root / 'lean', output, 'old', ['lake', 'env', 'lean', DRIVER])
    invoke(root, output, 'raw', [str(root / RAW)])
    shutil.copyfile(root / RAW, output / 'raw-probe')
    (output / 'commands.json').write_bytes(encoded({
        'commands': [['lake', 'build', 'historical_nu8_raw_probe', '+Tests.HistoricalSourceDomain'],
                     ['lake', 'env', 'lean', DRIVER], ['<raw-probe>']],
        'exit': [0, 0, 0], 'rawProbe': content(output / 'raw-probe')}))
    cutoff_check(output)


def cutoff_driver(output):
    expected = [f'{v}-{height}:pure=unsupportedNu8:staged=unsupportedNu8'
                for v in ('v5', 'v6') for height in (600, 601)]
    expected.extend(['raw-unflagged-7-600:preflight=format', 'v4-joinsplit-600:preflight=format'])
    require((output / 'old.stdout').read_text().splitlines() == expected and not (output / 'old.stderr').read_bytes(),
            'old-format capability results differ')
    return expected


def cutoff_check(output):
    require(load(output / 'commands.json') == {
        'commands': [['lake', 'build', 'historical_nu8_raw_probe', '+Tests.HistoricalSourceDomain'],
                     ['lake', 'env', 'lean', DRIVER], ['<raw-probe>']],
        'exit': [0, 0, 0], 'rawProbe': content(output / 'raw-probe')}, 'capability command identity differs')
    expected = cutoff_driver(output)
    ids = list(raw_cases(output / 'raw.stdout'))
    require(len(ids) == len(RAW_CASES) + 1 and set(ids) == set(RAW_CASES) | {'draft-registries'} and
            not (output / 'raw.stderr').read_bytes(), 'raw capability observations differ')
    return expected + ids


def _script(archive, manifest_sha256, vendor, selected, tools):
    with tempfile.TemporaryDirectory() as temp:
        issued = Path(temp) / 'script'
        transport.unpack(archive, issued, script_vm_capsule.MANIFEST, manifest_sha256)
        result = script_vm_capsule.verify(issued, manifest_sha256, vendor)
        require(result['sourceSha256'] == selected['sourceSha256'] and
                result['contractDigest'] == selected['contractDigest'], 'foreign historical Script source or contract')
        manifest = load(issued / script_vm_capsule.MANIFEST)
        deps = load(issued / manifest['dependencies'])
        programs = deps['programs']
        require(programs['lean']['sha256'] == tools['lean'] and deps['toolchains']['lean'] == tools['version']
                and {k: programs['native'][k] for k in ('bytes', 'sha256')} == selected['native'],
                'historical Script compiler or provider differs')
        return result


def _gate_results(root, sidecar, vendor, selected, tools):
    # Qualification readers require their probe at the selected source's canonical
    # path. A disposable byte-for-byte source copy supplies those files without
    # ever loading code or executables from the evidence directory.
    with tempfile.TemporaryDirectory() as temp:
        clone = Path(temp).resolve() / 'source'
        names = {path for path, _ in legacy.review.sources(root, vendor) if path != 'vendor/zebra'}
        for name in names | set(legacy.review.EXTRA):
            path = clone / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / name, path)
        for name in ('typed_coin_probe', 'v7_digest_probe'):
            dest = clone / 'lean/.lake/build/bin' / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(sidecar / 'probes' / name, dest)
        coin = typed_coin_qualification.verify(clone, sidecar / 'coins', clone / typed_coin_qualification.review.PROBE, vendor)
        digest = v7_digest_qualification.verify(clone, sidecar / 'digests', clone / v7_digest_qualification.review.PROBE, vendor)
    for result in (coin, digest):
        require(result['sourceSha256'] == selected['sourceSha256'] and result['contractDigest'] == selected['contractDigest']
                and result['tools'] == tools, 'foreign component qualification')
    return {'coins': coin, 'digests': digest}


def verify(root, output, probe, vendor, native, contract, expected_index_sha256):
    root, output, vendor = (Path(p).resolve(strict=True) for p in (root, output, vendor))
    require(transport.digest(output / INDEX) == expected_index_sha256, 'wrong external preservation index pin')
    index = load(output / INDEX)
    require(index['schema'] == 'zpoon.v7-legacy-preservation.v1' and index['impact'] == IMPACT,
            'wrong preservation schema or impact matrix')
    files = index['files']
    require(transport.archive_files(output) == set(files) | {INDEX}, 'sidecar inventory differs')
    for name, identity in files.items():
        require(content(output / transport.relative(name)) == identity, 'sidecar member differs: ' + name)
    selected = selection(root, vendor, Path(probe), Path(native), contract)
    require(index['selection'] == selected, 'preservation source or executable selection differs')
    tools = index['tools']
    cases = check_checks(root, output / 'checks', selected, tools, contract)
    script = _script(output / 'script-vm.tar.gz', index['scriptManifestSha256'], vendor, selected, tools)
    script_record(output / 'script-run', output / 'script-vm.tar.gz', index['scriptManifestSha256'], selected, tools, script)
    gates = _gate_results(root, output, vendor, selected, tools)
    boundary = cutoff_check(output / 'cutoff')
    require(index['results'] == {'script': script, **gates, 'catalog': cases, 'capability': boundary},
            'preservation results differ')
    return {'sourceSha256': selected['sourceSha256'], 'contractDigest': contract, 'tools': tools,
            'scriptManifestSha256': index['scriptManifestSha256'],
            'executions': {k: v['executions'] for k, v in {'script': script, **gates}.items()},
            'indexSha256': expected_index_sha256, 'scope': 'retained observations; no archived executable run'}


def create(root, output, probe, vendor, native, contract, checks_dir, coins, digests, script_run):
    root, vendor, probe, native = (Path(p).resolve(strict=True) for p in (root, vendor, probe, native))
    output = Path(output).resolve()
    require(root == ROOT and not output.is_relative_to(root) and not output.exists(), 'fresh external sidecar required')
    selected = selection(root, vendor, probe, native, contract)
    tools = v7_digest_qualification.toolchain(root)
    output.mkdir(parents=True)
    for name, source in (('checks', checks_dir), ('coins', coins), ('digests', digests)):
        shutil.copytree(source, output / name)
    script_run = Path(script_run)
    script_manifest = load(script_run / 'script-run.json')['scriptManifestSha256']
    shutil.copyfile(script_run / 'script-vm.tar.gz', output / 'script-vm.tar.gz')
    (output / 'script-run').mkdir()
    for name in ('script-run.json', 'script.stdout', 'script.stderr'):
        shutil.copyfile(script_run / name, output / 'script-run' / name)
    (output / 'probes').mkdir()
    for name in ('typed_coin_probe', 'v7_digest_probe'):
        shutil.copyfile(root / 'lean/.lake/build/bin' / name, output / 'probes' / name)
    cases = check_checks(root, output / 'checks', selected, tools, contract)
    historical = _script(output / 'script-vm.tar.gz', script_manifest, vendor, selected, tools)
    script_record(output / 'script-run', output / 'script-vm.tar.gz', script_manifest, selected, tools, historical)
    gates = _gate_results(root, output, vendor, selected, tools)
    cutoff(root, output / 'cutoff')
    boundary = cutoff_check(output / 'cutoff')
    require(selected == selection(root, vendor, probe, native, contract) and tools == v7_digest_qualification.toolchain(root),
            'inputs changed during preservation')
    index = {'schema': 'zpoon.v7-legacy-preservation.v1', 'impact': IMPACT, 'selection': selected, 'tools': tools,
             'scriptManifestSha256': script_manifest,
             'results': {'script': historical, **gates, 'catalog': cases, 'capability': boundary},
             'files': {name: content(output / name) for name in sorted(transport.archive_files(output))}}
    (output / INDEX).write_bytes(encoded(index))
    return verify(root, output, probe, vendor, native, contract, transport.digest(output / INDEX))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='operation', required=True)
    for op in ('checks', 'create', 'script'):
        p = sub.add_parser(op)
        for flag in ('output', 'vendor', 'probe', 'native'):
            p.add_argument('--' + flag, type=Path, required=True)
        p.add_argument('--contract', required=True)
        if op == 'create':
            for flag in ('checks', 'coins', 'digests', 'script-run'):
                p.add_argument('--' + flag, type=Path, required=True)
        if op == 'script':
            for flag in ('inputs', 'native-dir', 'sha-backend', 'blake-backend'):
                p.add_argument('--' + flag, type=Path, required=True)
    args = parser.parse_args()
    if args.operation == 'checks':
        checks(ROOT, args.output, args.vendor, args.probe, args.native, args.contract)
    elif args.operation == 'script':
        script_capture(ROOT, args.output, args.vendor, args.probe, args.native, args.contract,
                       args.inputs, args.native_dir, args.sha_backend, args.blake_backend)
    else:
        result = create(ROOT, args.output, args.probe, args.vendor, args.native, args.contract,
                        args.checks, args.coins, args.digests, args.script_run)
        sys.stdout.buffer.write(encoded(result))


if __name__ == '__main__':
    main()
