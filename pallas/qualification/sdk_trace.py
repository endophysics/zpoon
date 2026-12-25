#!/usr/bin/env python3
"""Observe Orchard 0.16.0's private public-input queues in an isolated replay.

The production binary, registries, lockfile, and installed SDK are not edited.
Cargo's `paths` override selects the checksum-verified crate plus the two
read-only taps below. A tap never constructs a replacement verdict or key.
"""

import argparse
import difflib
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import tomllib

from history_cases import frames, identity, require, wire
from historical_checked import equal
from history_qualification import verify

ROOT = Path(__file__).resolve().parents[2]
CRATE = ROOT / "crates/offline-native"
PACKAGE = "orchard-0.16.0"
CHECKSUM = "4ae7ceb7b5387bd76cf3c0712f57708795c925cecf097036cedb60b5c3706e8f"

# Keep the instrumented values on the very path into create_batch_item and
# add_proof. Log only public verification data, never prover or secret state.
BINDING = '''        self.signatures.push(BundleSignature {
            signature: bundle
                .binding_validating_key()
                .create_batch_item(bundle.authorization().binding_signature().clone(), &sighash),'''
TAP_BINDING = '''        let key = bundle.binding_validating_key();
        let signature = bundle.authorization().binding_signature();
        crate::circuit::observe(b'B', &[
            &<[u8; 32]>::from(&key), &sighash, &<[u8; 64]>::from(signature)]);
        self.signatures.push(BundleSignature {
            signature: key.create_batch_item(signature.clone(), &sighash),'''
SPEND = '''        for action in bundle.actions().iter() {'''
TAP_SPEND = SPEND + '''
            crate::circuit::observe(b'S', &[&<[u8; 32]>::from(action.rk()), &sighash,
                &<[u8; 64]>::from(action.authorization())]);'''
PROOF = '''        batch.add_proof(instances, self.0.clone());'''
TAP_PROOF = '''        {
            use group::ff::PrimeField;
            let queued: &Vec<Vec<Vec<vesta::Scalar>>> = &instances;
            for columns in queued {
                assert_eq!(columns.len(), 1);
                assert_eq!(columns[0].len(), 10);
                for field in &columns[0] {
                    observe(b'F', &[&field.to_repr()]);
                }
            }
            observe(b'P', &[&self.0]);
        }
''' + PROOF
TAP = '''
pub(crate) fn observe(tag: u8, parts: &[&[u8]]) {
    use std::io::Write;
    let file = std::fs::OpenOptions::new().append(true)
        .open(std::env::var_os("ZPOON_SDK_TRACE").unwrap()).unwrap();
    let mut trace = std::io::BufWriter::new(file);
    write!(trace, "{}", char::from(tag)).unwrap();
    for part in parts {
        for byte in *part { write!(trace, "{:02x}", byte).unwrap(); }
    }
    writeln!(trace).unwrap();
    trace.flush().unwrap();
}
'''


def instrument(crate, work, evidence):
    pkgs = tomllib.loads((CRATE / 'Cargo.lock').read_text())['package']
    require([p['checksum'] for p in pkgs if f"{p['name']}-{p['version']}" == PACKAGE] == [CHECKSUM],
            'SDK not selected by production lock')
    require(identity(crate)['sha256'] == CHECKSUM, 'SDK archive identity')
    with tarfile.open(crate) as archive:
        archive.extractall(work, filter='data')
    sdk = work / PACKAGE
    diff = []
    for name, replacements in [('src/bundle/batch.rs', [(SPEND, TAP_SPEND), (BINDING, TAP_BINDING)]),
                               ('src/circuit.rs', [(PROOF, TAP_PROOF)])]:
        path = sdk / name
        before = after = path.read_text()
        for old, new in replacements:
            require(after.count(old) == 1, 'non-unique SDK tap site')
            after = after.replace(old, new)
        if name.endswith('circuit.rs'):
            after += TAP
        path.write_text(after)
        diff.extend(difflib.unified_diff(before.splitlines(True), after.splitlines(True), 'a/' + name, 'b/' + name))
    (evidence / 'instrumentation.diff').write_text(''.join(diff))
    return sdk


def build(crate, work, output):
    output.mkdir()
    work.mkdir(parents=True, exist_ok=True)
    sdk = instrument(crate, work, output)
    command = ['cargo', '+1.91.0', 'build', '--manifest-path', 'crates/offline-native/Cargo.toml', '--release',
               '--locked', '--offline', '--no-default-features', '--bin', 'historical-canopy-reference',
               '--config', f'paths=[{json.dumps(str(sdk.resolve()))}]', '--target-dir', str(work.resolve() / 'target')]
    proc = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = proc.stdout.replace(str(work.resolve()), '<work>').replace(str(ROOT), '<checkout>').replace(str(Path.home()), '<home>')
    (output / 'build.log').write_text(log)
    if proc.returncode:
        raise SystemExit(log[-2000:])
    binary = work / 'target/release/historical-canopy-reference'
    (output / 'build.json').write_bytes(wire({
        'command': [x.replace(str(work.resolve()), '<work>') for x in command],
        'sdk': PACKAGE, 'crateSha256': CHECKSUM, 'patch': identity(output / 'instrumentation.diff'),
        'lock': identity(CRATE / 'Cargo.lock'), 'binary': identity(binary),
        'format': subprocess.check_output(['file', '-b', binary], text=True).strip(),
        'compiler': subprocess.check_output(['rustc', '+1.91.0', '-vV'], text=True).splitlines(),
    }))
    print(binary)


def expected_queue(observation):
    for action in observation['actions']:
        yield 'S' + action['rk'] + observation['sighash'] + action['signature']
    yield 'B' + observation['bindingKey'] + observation['sighash'] + observation['bindingSignature']
    for action in observation['actions']:
        fields = action['instance']
        old = observation['revision'] != 'postNu63'
        require(len(fields) == (9 if old else 10), 'logical instance width')
        for field in fields:
            yield 'F' + field
        if old:
            yield 'F' + '00' * 32
    yield 'P' + observation['proof']


def selected_programs(history, selection):
    ordinary = json.loads((history / 'native-build.json').read_bytes())
    traced = json.loads((history / 'sdk/build.json').read_bytes())
    require(equal(ordinary, selection['native']), 'ordinary build selection')
    require(equal(traced, selection['tracedNative']), 'instrumented build selection')
    require(ordinary['binary']['file'] == 'historical-canopy-reference', 'ordinary executable name')
    require(ordinary['binary']['sha256'] != traced['binary']['sha256'], 'aliased native roles')
    require(traced['sdk'] == PACKAGE and traced['crateSha256'] == CHECKSUM
            and traced['patch'] == identity(history / 'sdk/instrumentation.diff'), 'SDK instrumentation selection')
    require(ordinary['lockfile'] == traced['lock'] and ordinary['rustTools'][:-1] == traced['compiler'],
            'SDK lock or compiler mismatch')
    worker = selection['runtimeWorker']
    return ('ordinary', ordinary['binary'], worker), ('instrumented', traced['binary'], worker)


def compare(history, ordinary, traced):
    evidence = history / 'sdk'
    baseline, instrumented = history / 'checked', evidence / 'checked'
    verify(history / 'inputs', baseline, selected=ordinary)
    verify(history / 'inputs', instrumented, selected=traced)
    for who in ('local', 'native'):
        for stream in ('stdin', 'stdout'):
            name = f'{who}.{stream}.raw'
            require(identity(instrumented / name) == identity(baseline / name), f'{name}: instrumented replay diverged')
    queued = (evidence / 'queue.txt').read_text().splitlines()
    items = []
    offset = 0
    for index, result in enumerate(frames(instrumented / 'native.stdout.raw')):
        for receipt in result.get('receipts', []):
            observed = receipt['actionAuthorization']
            expected = list(expected_queue(observed))
            require(queued[offset:offset + len(expected)] == expected, f'private SDK queue mismatch: response {index}')
            items.append({'responseIndex': index, 'queueStart': offset, 'queueCount': len(expected),
                          'actions': len(observed['actions']), 'accepted': receipt['ok'],
                          'proofSha256': hashlib.sha256(bytes.fromhex(observed['proof'])).hexdigest()})
            offset += len(expected)
    require(items and len(queued) == offset, 'incomplete or surplus private queue')
    return {'calls': items, 'queue': identity(evidence / 'queue.txt'), 'streamComparison': 'byte-identical'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='operation', required=True)
    producer = subs.add_parser('build')
    producer.add_argument('crate', type=Path)
    producer.add_argument('work', type=Path)
    producer.add_argument('output', type=Path)
    reader = subs.add_parser('verify')
    reader.add_argument('history', type=Path)
    source = reader.add_mutually_exclusive_group(required=True)
    source.add_argument('--selection', type=Path, help='portable selection.json')
    source.add_argument('--native', type=Path, help='ordinary executable for a fresh paired build')
    args = parser.parse_args()
    if args.operation == 'build':
        build(args.crate, args.work, args.output)
    else:
        if args.selection:
            programs = selected_programs(args.history, json.loads(args.selection.read_bytes())['main'])
        else:
            build_info = json.loads((args.history / 'sdk/build.json').read_bytes())
            worker = {**identity(Path(shutil.which('lake'))),
                      'command': ['lake', 'env', 'lean', '--run', 'HistoricalWorker.lean'],
                      'source': {'file': 'HistoricalWorker.lean', **identity(ROOT / 'pallas/HistoricalWorker.lean')}}
            ordinary = identity(args.native)
            require(ordinary['sha256'] != build_info['binary']['sha256'], 'aliased native roles')
            programs = ('ordinary', ordinary, worker), ('instrumented', build_info['binary'], worker)
        print(json.dumps(compare(args.history, *programs), sort_keys=True))


if __name__ == '__main__':
    main()
