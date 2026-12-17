"""Focused preservation observations for the experimental ZIP 219 component.

The native continuation ends before the configured NU8 cutoff; it does not
establish an accepted NU8 block or complete NU8 validation.
"""
from pathlib import Path
import hashlib
import json
import sys

from observations import identity
from lean_artifacts import module_files
from qualification import require, run_process
import nu8_native_controls as native
from nu8_capability_qualification import RAW_CASES, raw_cases, native_cases, native_observations, fixture_profiles
from v7_shielded_qualification import GUARDS
from v7_reference import compare
import zip219_reference as oracle
import native_session_review

PROFILE = 'profiles/configured-regtest-nu7.json'
RAW = 'lean/.lake/build/bin/historical_nu8_raw_probe'
PROBE = 'lean/.lake/build/bin/zip219_probe'
NATIVE = 'crates/offline-native/target/release/historical-canopy-reference'
SOURCE = 'lean/Zcash/Validation/Historical/MixedBlockValidationExec.lean'
TEST = 'lean/Tests/WireV7Shielded.lean'
DOMAIN = 'lean/Tests/HistoricalSourceDomain.lean'
SOURCES = (PROFILE, SOURCE, TEST, DOMAIN, 'lean/Tests/HistoricalNu8RawProbe.lean',
           'tools/nu8_native_controls.py', 'tools/nu8_capability_qualification.py',
           'tools/v7_shielded_qualification.py', 'tools/zip219_preservation.py', 'tools/native_session_review.py')
MUTANT = 'mutant/Zcash/Validation/Historical/MixedBlockValidationExec.lean'
DRIVER = 'guard-bypass.lean'
OLD_FORMAT = 'preservation-old-format'
OLD_INPUT = 'historical-block.hex'


def _overlay(root, output):
    base = root / 'lean/.lake/build/lib/lean'
    overlay = output / 'mutant'
    # Lean commits to the first module prefix it finds. Mirror the remaining
    # compiled dependency tree with read-only symlinks, shadowing one module.
    parts = ('Zcash', 'Validation', 'Historical')
    (overlay / 'Tests').symlink_to(base / 'Tests', target_is_directory=True)
    source, dest = base, overlay
    for part in parts:
        for entry in source.iterdir():
            if entry.name != part:
                target = dest / entry.name
                if not target.exists():
                    target.symlink_to(entry, target_is_directory=entry.is_dir())
        source, dest = source / part, dest / part
        dest.mkdir(exist_ok=True)
    for entry in source.iterdir():
        if not entry.name.startswith('MixedBlockValidationExec.'):
            (dest / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())


def _mutant(root):
    text = (root / SOURCE).read_text()
    require(text.count('def prepareExactM [Monad m]') == 1 and
            text.count('\n/-- Decode original bytes once') == 1, 'guard boundary changed')
    start = text.index('def prepareExactM [Monad m]')
    end = text.index('\n/-- Decode original bytes once', start)
    original = text[start:end]
    require(original.count('if nu8Preflight state then') == 1, 'guard mutation anchor changed')
    changed = original.replace('if nu8Preflight state then', 'if false then', 1)
    text = text[:start] + changed + text[end:]
    # This theorem states precisely the property being deliberately falsified.
    # Remove it from the isolated mutant, not from the production source.
    require(text.count('theorem prepareExactM_nu8 ') == 1 and
            text.count('\n/-- Full pure source-bound validation.') == 1, 'guard theorem boundary changed')
    start = text.index('theorem prepareExactM_nu8 ')
    line = text.rfind('\n', 0, start) + 1
    require(text[line:start] in ('', 'public '), 'guard theorem modifier changed')
    end = text.index('\n/-- Full pure source-bound validation.', start)
    return text[:line] + text[end:]


DRIVER_TEXT = '''module
import Tests.HistoricalSourceDomain
meta import Tests.HistoricalSourceDomain
import Zcash.Validation.Historical.MixedBlockValidationExec
meta import Zcash.Validation.Historical.MixedBlockValidationExec
open Zcash.Encoding.Fields Zcash.Validation.Historical
open Tests.HistoricalSourceDomain (nu8Parent)
namespace Zcash.Validation.Historical.MixedBlockValidation
private def stable (v6 : Bool) : ByteArray :=
  if v6 then ByteArray.mk #[6,0,0,128,152,182,132,216,227,23,70,55] ++ ⟨Array.replicate 14 0⟩
  else ByteArray.mk #[5,0,0,128,10,39,167,38,180,208,214,194] ++ ⟨Array.replicate 13 0⟩
private def checkBypass (v6 : Bool) : IO Unit := do
  let block := (ByteArray.mk (Array.replicate 140 0)) ++ ByteArray.mk #[0,1] ++ stable v6
  let c : Cursor := ⟨block,0,block.size⟩
  unless (MixedBlockProjection.planExact c).isOk do throw (IO.userError "framing prerequisite")
  let mutant := prepareExactM (m := Id) (fun _ => []) (fun _ => []) 0 nu8Parent c 0
  match mutant with
  | .error (.staged _) =>
      IO.println (if v6 then "bypass-v6-dispatched" else "bypass-v5-dispatched")
  | _ => throw (IO.userError "bypass failed to separate capability from staged dispatch")
#eval checkBypass false
#eval checkBypass true
end Zcash.Validation.Historical.MixedBlockValidation
'''


def _lines(path):
    return path.read_text().splitlines()


def _deposit(corpus, rows):
    # First transaction of the exact native continuation block. The independent
    # whole-block and interval pins keep this link separate from the probe.
    row = rows[108]
    require(row['height'] == 108 and row['rawSha256'] ==
            '64919c50671edfa0f601485b0927a54c2c8d39afc6342ef54c5192b2fe4eaf78',
            'changed historical deposit')
    tx = {'bytes': native.block(corpus, row).hex(), 'start': '1488', 'limit': '8690'}
    requests = [{'transactions': [tx], 'balance': '0', 'activation': '482',
                 'parent': str(h-1), 'candidate': str(h)} for h in (108, 482)]
    expected = [oracle.observe(req) for req in requests]
    before, after = [item['transactions'][0] for item in expected]
    require(before['facts'] == after['facts'] == {
        'version': '5', 'branch': '3268858036', 'present': True, 'physical': '-166666667',
        'balance': '-166666667', 'spends': '0', 'outputs': '1', 'coinbase': True, 'legacyInputs': '1'}
        and before['decision'] == 'inactive' and after['decision'] == 'negative'
        and expected[0]['amount'] == {'balances': ['166666667']} and expected[1]['amount'] is None,
        'historical deposit oracle drift')
    return requests, expected


def _raw_cases(output, requests):
    raw = list(raw_cases(output / 'preservation-raw.stdout.log'))
    require(len(raw) == len(RAW_CASES) + 1 and set(raw) == set(RAW_CASES) | {'draft-registries'},
            'raw capability observations missing or substituted')
    source = requests[0]['transactions'][0]['bytes']
    require((output / OLD_INPUT).read_bytes() == (source + '\n').encode(), 'foreign historical cutoff block')
    below = dict(stage='decode', kind='provider', code='unexpected-sha', stateUnchanged=True,
                 shaCalls=1, blakeCalls=0, providerCalls=1)
    staged = dict(stage='prepare', kind='capability', code='nu8', stateUnchanged=True,
                  shaCalls=0, blakeCalls=0, providerCalls=0)
    expected = [dict(id=f'old-format-{height+1}', below=below, parentHeight=height,
                     pure='unsupportedNu8', staged=staged) for height in (599, 600)]
    require(not (output / f'{OLD_FORMAT}.stderr.log').read_bytes() and
            compare([json.loads(s) for s in _lines(output / f'{OLD_FORMAT}.stdout.log')], expected),
            'old-format capability refusal or provider work differs')
    return raw + [row['id'] for row in expected]


def _check(root, output, report):
    root, output = root.resolve(), output.resolve()
    require(report.get('scope') == 'pure-staged-raw and native historical continuation; not NU8 consensus',
            'preservation scope changed')
    lake = report['lake']
    lake_command = report['lakeCommand']
    require(Path(lake_command).is_absolute() and identity(Path(lake_command), executable=True) == lake,
            'lake identity changed')
    binary = identity(root / RAW, executable=True)
    require(report['rawProbe'] == binary, 'raw probe changed')
    require(report['sources'] == [identity(root / p) for p in SOURCES], 'preservation sources changed')
    mutant = output / MUTANT
    driver = output / DRIVER
    olean = mutant.with_suffix('.olean')
    require(mutant.read_text() == _mutant(root) and report['mutantSource'] == identity(mutant)
            and driver.read_text() == DRIVER_TEXT and report['driver'] == identity(driver)
            and report['mutantArtifacts'] == {role: identity(path) for role, path in module_files(olean).items()},
            'guard mutant inputs changed')
    lean_path = f"{output / 'mutant'}:{root / 'lean/.lake/build/lib/lean'}"
    corpus = Path(report['corpus'])
    require(corpus.is_absolute(), 'corpus path must be absolute')
    profiles = {key: output / f'profile-{key}.json' for key in ('scheduled', 'omitted', 'null')}
    require(report['profiles'] == {key: identity(path) for key, path in profiles.items()}, 'profiles changed')
    rows, _ = native.checked_inputs(corpus, profiles['scheduled'])
    for row in rows:
        native.block(corpus, row)
    native_binary = identity(root / NATIVE, executable=True)
    require(report['nativeBinary'] == native_binary, 'native binary changed')
    require(report['corpusInputs'] == [identity(corpus / name) for name in ('manifest.json', 'prefix.index.jsonl')],
            'corpus identity changed')
    python = report['python']
    require(identity(Path(report['pythonCommand']), executable=True) == python, 'Python identity changed')
    deposit_file = output / 'historical-deposit.jsonl'
    require(report['commands'] and report['commands'][0].get('stdin') == identity(deposit_file),
            'changed historical deposit input')
    commands = [
        ('historical-deposit', [identity(root / PROBE, executable=True)['path']]),
        ('preservation-domain', [lake_command, 'env', 'lean', 'Tests/HistoricalSourceDomain.lean']),
        ('preservation-shielded', [lake_command, 'env', 'lean', 'Tests/WireV7Shielded.lean']),
        ('preservation-raw', [binary['path']]),
        (OLD_FORMAT, [binary['path'], 'old-format']),
        ('preservation-mutant-build', [lake_command, 'env', '/usr/bin/env', f'LEAN_PATH={lean_path}',
                                       'lean', f'--root={output / "mutant"}', '-o', str(olean), str(mutant)]),
        ('preservation-bypass', [lake_command, 'env', '/usr/bin/env', f'LEAN_PATH={lean_path}',
                                 'lean', str(driver)]),
        ('preservation-native', [report['pythonCommand'], '-B', str(root / 'tools/nu8_native_controls.py'),
                                 '--binary', native_binary['path'], '--profile', str(profiles['scheduled']),
                                 '--corpus', str(corpus), '--output', str(output / 'native')]),
    ]
    records = report['commands']
    require(len(records) == len(commands), 'missing preservation command')
    for record, (label, argv) in zip(records, commands, strict=True):
        require(record.get('label') == label and record.get('command') == argv and record.get('exitCode') == 0
                and record.get('timedOut') is False
                and record.get('timeoutSeconds') == (600 if label == 'preservation-native' else 120),
                f'{label}: command identity or execution changed')
        if label == OLD_FORMAT:
            require(record.get('stdin') == identity(output / OLD_INPUT), 'changed historical cutoff input')
        for stream in ('stdout', 'stderr'):
            path = output / f'{label}.{stream}.log'
            require(record.get(stream) == identity(path), f'{label}: {stream} changed')
    verify_observations(output, report, corpus, rows, native_binary['sha256'])
    scheduled = json.loads((output / 'native/native-controls.json').read_bytes())['scheduled']
    candidates = output / 'native/scheduled/state/candidates'
    candidate_files = {str(path.relative_to(candidates)): native.file_digest(path)
                       for path in sorted(candidates.rglob('*')) if path.is_file()}
    require(len(candidate_files) == len(rows[106:])
            and hashlib.sha256(native.canonical(candidate_files)).hexdigest() == scheduled['candidateFilesSha256'],
            'native candidate dispatch evidence changed')
    native_files = [output / 'native/native-controls.json', output / 'native/configured-nu8-null.json',
                    output / 'native/scheduled/stderr.log', output / 'native/null-positive/stderr.log',
                    output / 'native/scheduled/session.jsonl', output / 'native/null-positive/session.jsonl']
    require(report['nativeFiles'] == [identity(path) for path in native_files], 'native evidence changed')
    return True


def verify_observations(output, report, corpus, rows, binary_sha256):
    """Transcript checks shared with portable review; no process or state access."""
    requests, expected = _deposit(corpus, rows)
    require(compare([json.loads(s) for s in _lines(output / 'historical-deposit.jsonl')], requests)
            and compare([json.loads(s) for s in _lines(output / 'historical-deposit.stdout.log')], expected)
            and compare(report['deposit'], expected), 'missing or substituted historical deposit')
    shielded = _lines(output / 'preservation-shielded.stdout.log')
    require(len(shielded) == len(GUARDS) and set(shielded) == GUARDS, 'shielded guards missing or substituted')
    raw = _raw_cases(output, requests)
    bypass = _lines(output / 'preservation-bypass.stdout.log')
    require(bypass == ['bypass-v5-dispatched', 'bypass-v6-dispatched'], 'guard bypass was not behaviorally detected')
    native_report = output / 'native/native-controls.json'
    null_profile = output / 'native/configured-nu8-null.json'
    native_ids = list(native_observations(native_report, output / 'profile-scheduled.json', null_profile, binary_sha256, rows))
    expected_native = ['native-below-scheduled', 'native-below-null',
                       'native-old-claimed-481', 'native-malformed-hex',
                       'native-malformed-bytes', 'native-old-claimed-481-repeat']
    require(native_ids == expected_native, 'native continuation or cutoff observations missing')
    native_session_review.check_pair(output / 'native', output / 'profile-scheduled.json', corpus, rows,
                                     report['nativeBinary'], report['profiles']['scheduled']['path'],
                                     report['corpus'], Path(report['nativeFiles'][0]['path']).parent)
    require(report['shieldedGuards'] == shielded and report['rawCases'] == raw and report['bypass'] == bypass
            and report['nativeCases'] == native_ids, 'preservation observations substituted')
    return True


def run(root, output, lake, cases, artifacts, corpus):
    root, output = Path(root).resolve(), Path(output).resolve()
    lake = Path(lake)
    require(lake.is_absolute(), 'lake command must be absolute')
    lake_id = identity(lake, executable=True)
    binary = identity(root / RAW, executable=True)
    corpus = Path(corpus).resolve(strict=True)
    native_binary = identity(root / NATIVE, executable=True)
    python_command = sys.executable
    python = identity(Path(python_command), executable=True)
    sources = [identity(root / p) for p in SOURCES]
    profiles = fixture_profiles(root, output)
    rows, _ = native.checked_inputs(corpus, profiles['scheduled'])
    requests, _ = _deposit(corpus, rows)
    deposit_file = output / 'historical-deposit.jsonl'
    deposit_file.write_text(''.join(json.dumps(req) + '\n' for req in requests))
    (output / OLD_INPUT).write_text(requests[0]['transactions'][0]['bytes'] + '\n')
    mutant = output / MUTANT
    mutant.parent.mkdir(parents=True)
    _overlay(root, output)
    with mutant.open('x') as stream:
        stream.write(_mutant(root))
    driver = output / DRIVER
    with driver.open('x') as stream:
        stream.write(DRIVER_TEXT)
    mutant_id = identity(mutant)
    olean = mutant.with_suffix('.olean')
    lean_path = f"{output / 'mutant'}:{root / 'lean/.lake/build/lib/lean'}"
    start = len(cases)
    _, deposit_log, _ = run_process(root / 'lean', output, 'historical-deposit',
                                   [str(root / PROBE)], cases, timeout=120, stdin=deposit_file)
    for label, argv in [
        ('preservation-domain', [str(lake), 'env', 'lean', 'Tests/HistoricalSourceDomain.lean']),
        ('preservation-shielded', [str(lake), 'env', 'lean', 'Tests/WireV7Shielded.lean']),
        ('preservation-raw', [binary['path']]),
        (OLD_FORMAT, [binary['path'], 'old-format']),
        ('preservation-mutant-build', [str(lake), 'env', '/usr/bin/env', f'LEAN_PATH={lean_path}',
                                       'lean', f'--root={output / "mutant"}', '-o', str(olean), str(mutant)]),
        ('preservation-bypass', [str(lake), 'env', '/usr/bin/env', f'LEAN_PATH={lean_path}',
                                 'lean', str(driver)]),
        ('preservation-native', [python_command, '-B', str(root / 'tools/nu8_native_controls.py'),
                                 '--binary', native_binary['path'], '--profile', str(profiles['scheduled']),
                                 '--corpus', str(corpus), '--output', str(output / 'native')]),
    ]:
        run_process(root / 'lean', output, label, argv, cases,
                    stdin=output / OLD_INPUT if label == OLD_FORMAT else None,
                    timeout=600 if label == 'preservation-native' else 120)
    records = cases[start:]
    native_files = [output / 'native/native-controls.json', output / 'native/configured-nu8-null.json',
                    output / 'native/scheduled/stderr.log', output / 'native/null-positive/stderr.log',
                    output / 'native/scheduled/session.jsonl', output / 'native/null-positive/session.jsonl']
    report = {'scope': 'pure-staged-raw and native historical continuation; not NU8 consensus',
              'lake': lake_id, 'lakeCommand': str(lake), 'python': python, 'pythonCommand': python_command,
              'deposit': [json.loads(s) for s in _lines(Path(deposit_log))],
              'corpus': str(corpus), 'corpusInputs': [identity(corpus / name) for name in ('manifest.json', 'prefix.index.jsonl')],
              'profiles': {key: identity(path) for key, path in profiles.items()}, 'nativeBinary': native_binary,
              'nativeFiles': [identity(path) for path in native_files],
              'nativeCases': list(native_cases(native_files[0], profiles['scheduled'], native_files[1], root / NATIVE, rows)),
              'rawProbe': binary, 'sources': sources, 'mutantSource': mutant_id,
              'mutantArtifacts': {role: identity(path) for role, path in module_files(olean).items()},
              'driver': identity(driver), 'commands': records,
              'shieldedGuards': _lines(output / 'preservation-shielded.stdout.log'),
              'rawCases': _raw_cases(output, requests),
              'bypass': _lines(output / 'preservation-bypass.stdout.log')}
    _check(root, output, report)
    artifacts.extend([lake_id, binary, native_binary, python, *sources, mutant_id, identity(driver),
                      *report['mutantArtifacts'].values(),
                      *report['corpusInputs'], *report['profiles'].values(), *report['nativeFiles']])
    artifacts.extend(record[stream] for record in records for stream in ('stdout', 'stderr'))
    return report


def verify(root, output, report):
    return _check(Path(root), Path(output), report)
