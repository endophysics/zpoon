"""Capture and check the locked native SDK-byte comparison control.

The retained build and execution transcripts are producer observations, not a
cryptographic proof of execution. Cold checking never runs an archived program.
"""
from pathlib import Path
import json
import re

from observations import identity
from review_transport import load, require

TARGET = 'historical-canopy-reference'
TEST = 'nu5_primitives::sapling_recovery::sapling_recovery_checks_all_sdk_bytes'
FAMILY = 'sapling-recovery-native-comparison'
MANIFEST = 'crates/offline-native/Cargo.toml'


def issue(root, output):
    # Import locally: execution itself imports the qualification machinery.
    from execution import rust_tests

    root, output = Path(root).resolve(), Path(output).resolve()
    work = output / 'native-test'
    work.mkdir()
    counts, executable, receipt = rust_tests(
        root, work, ['--manifest-path', str(root / MANIFEST), '--bin', TARGET],
        TARGET, {TEST: FAMILY})
    require(counts == {FAMILY: 1}, 'missing native SDK comparison')
    record = {
        'executable': executable,
        'receipt': receipt,
        'buildStdout': identity(work / (TARGET + '.build.jsonl')),
        'buildStderr': identity(work / (TARGET + '.build.log')),
        'buildExitCode': 0,
    }
    check(output, {'root': str(root), 'output': str(output), 'nativeTest': record})
    require(identity(Path(executable['path']), executable=True) == executable,
            'native test executable changed after execution')
    return record


def check(output, deps):
    output = Path(output)
    original_output = Path(deps['output'])
    root = Path(deps['root'])
    record = deps['nativeTest']
    require(set(record) == {'executable', 'receipt', 'buildStdout', 'buildStderr', 'buildExitCode'}
            and type(record['buildExitCode']) is int and record['buildExitCode'] == 0,
            'missing native test build record')
    work = output / 'native-test'
    for key, name in (('receipt', TARGET + '.tested.json'),
                      ('buildStdout', TARGET + '.build.jsonl'),
                      ('buildStderr', TARGET + '.build.log')):
        item = record[key]
        require(item == (identity(work / name) | {'path': str(original_output / 'native-test' / name)}),
                'changed native test evidence: ' + key)

    report = load(work / (TARGET + '.tested.json'))
    binary = record['executable']
    require(set(binary) == {'path', 'bytes', 'sha256'} and Path(binary['path']).is_absolute()
            and type(binary['bytes']) is int and binary['bytes'] > 0
            and re.fullmatch(r'[0-9a-f]{64}', binary['sha256']) is not None,
            'invalid native test executable identity')
    build = report['buildCommand']
    require(isinstance(build, list) and len(build) == 11 and isinstance(build[0], str) and build[0]
            and build[1:] == ['test', '--offline', '--locked', '--release', '--manifest-path',
                              str(root / MANIFEST), '--bin', TARGET, '--no-run', '--message-format=json'],
            'wrong native test build command')
    require(report['executedTests'] == [TEST] and report['executionsByFamily'] == {FAMILY: 1}
            and report['executable'] == binary and len(report['results']) == 1,
            'missing or substituted native comparison execution')
    result = report['results'][0]
    require(set(result) == {'test', 'command', 'exitCode', 'stdout'} and result['test'] == TEST
            and result['command'] == [binary['path'], '--exact', TEST, '--test-threads=1', '--show-output']
            and type(result['exitCode']) is int and result['exitCode'] == 0
            and isinstance(result['stdout'], str), 'wrong native comparison command or status')
    lines = result['stdout'].splitlines()
    require(lines.count('running 1 test') == 1 and lines.count(f'test {TEST} ... ok') == 1
            and len([line for line in lines if line.startswith('test ') and ' ... ' in line]) == 1
            and len([line for line in lines if re.fullmatch(
                r'test result: ok\. 1 passed; 0 failed; 0 ignored; 0 measured; \d+ filtered out; finished in [\d.]+s', line)]) == 1
            and len([line for line in lines if line.startswith('test result:')]) == 1,
            'native comparison transcript does not show exactly one passing test')
    with (work / (TARGET + '.build.jsonl')).open() as stream:
        messages = [json.loads(line) for line in stream]
    artifacts = [row for row in messages if row.get('reason') == 'compiler-artifact'
                 and row.get('profile', {}).get('test') and row.get('target', {}).get('name') == TARGET
                 and row.get('executable')]
    require(len(artifacts) == 1 and artifacts[0]['executable'] == binary['path']
            and artifacts[0].get('manifest_path') == str(root / MANIFEST)
            and artifacts[0]['target'].get('kind') == ['bin']
            and [row.get('success') for row in messages if row.get('reason') == 'build-finished'] == [True],
            'native test build did not produce the selected package and target')
    return TEST
