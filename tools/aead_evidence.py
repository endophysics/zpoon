#!/usr/bin/env python3
"""Seal and reconsume the package-02 component evidence without Lean or native code."""
import argparse
import json
from pathlib import Path
import re
import shutil
import tempfile
import tomllib

import aead_qualification as q
from aead_faults import FAULTS

MANIFEST = 'manifest.json'
PIN = 'f021f6b15d5730de7215e78652f6000f2efa8d66'
ARCH = 'Mach-O 64-bit executable arm64'
MACH = {b'\xfe\xed\xfa\xcf', b'\xcf\xfa\xed\xfe', b'\xca\xfe\xba\xbe', b'\xbe\xba\xfe\xca'}
ARTIFACTS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
PRIMITIVE = 'Zcash/Primitives/ChaCha20Poly1305'
MODULES = [PRIMITIVE, PRIMITIVE + '/Proofs'] + [PRIMITIVE + '/EthLib/' + leaf
    for leaf in ('Base', 'Core', 'Model', 'FoundationProofs', 'Refinement')]
MODULES += [f'Zcash/Pools/{pool}/Recovery/{leaf}' for pool in ('Sapling', 'Orchard')
            for leaf in ('Aead', 'AeadProofs', 'Keys', 'KeysProofs')]
MODULES += ['Tests/ChaCha20Poly1305Claims', 'Tests/ChaCha20Poly1305Qualification']


def load(path):
    return json.loads(path.read_text())


def inventory(root):
    files = {}
    for path in sorted(root.rglob('*')):
        q.require(not path.is_symlink(), 'unexpected symlink')
        if not path.is_file() or path == root / MANIFEST:
            continue
        data = path.read_bytes()
        q.require(data[:4] not in MACH and not data.startswith(b'\x7fELF'), 'unexpected binary executable')
        files[path.relative_to(root).as_posix()] = q.fingerprint_bytes(data)
    return files


def seal(root):
    (root / MANIFEST).write_text(json.dumps({'schemaVersion': 1, 'files': inventory(root)}, sort_keys=True, indent=2) + '\n')


def check(root):
    manifest = load(root / MANIFEST)
    q.require(manifest == {'schemaVersion': 1, 'files': inventory(root)}, 'bundle seal mismatch')
    actor = load(root / 'lean.identity.json')
    q.require(re.fullmatch(r'[0-9a-f]{40}', actor['revision']) and actor['arch'] == 'arm64' and
              '4.37.1' in actor['compiler'] and actor['mode'] == 'lean --run', 'Lean actor identity')
    q.require(actor['stdin'] == q.fingerprint(root / 'lean.stdin.jsonl') and
              actor['stdout'] == q.fingerprint(root / 'lean.stdout.jsonl') and
              actor['stderr'] == q.fingerprint(root / 'lean.stderr'), 'Lean actor streams')
    q.require(actor['source'] == q.fingerprint(root / 'source/lean/Tests/ChaCha20Poly1305Qualification.lean'),
              'Lean actor source')
    q.require((root / 'lean.stderr').read_bytes() == b'', 'Lean actor diagnostic stream')
    for module in MODULES:
        stem = 'artifacts/lib/lean/' + module
        q.require(all(stem + suffix in manifest['files'] for suffix in ARTIFACTS), 'logical companion: ' + module)
        q.require('source/lean/' + module + '.lean' in manifest['files'], 'source companion: ' + module)
    upstream = load(root / 'upstream/ethlib-commit.json')
    q.require(upstream['sha'] == PIN and upstream['commit']['tree']['sha'], 'immutable EthLib commit')
    locks = tomllib.loads((root / 'source/crates/offline-native/Cargo.lock').read_text())
    packages = {f"{p['name']}-{p['version']}": p.get('checksum') for p in locks['package']}
    names = ('chacha20poly1305-0.11.0', 'chacha20-0.10.2', 'poly1305-0.9.1',
             'zcash_note_encryption-0.5.1', 'sapling-crypto-0.9.0', 'orchard-0.16.0')
    for name in names:
        q.require(q.fingerprint(root / f'upstream/native/crates/{name}.crate')['sha256'] == packages[name],
                  'locked native crate archive: ' + name)
    original = root / 'original/sapling'
    launch = load(original / 'native.launch.json')
    q.require(launch['host'] == ARCH and launch['exit'] == [0, 0], 'Sapling actor identity')
    for member in ('comparison.stdin.raw', 'comparison.stdout.raw', 'comparison.stderr.raw'):
        identity = q.fingerprint(original / member)
        q.require(launch['streams'][member] == {'bytes': identity['size'], 'sha256': identity['sha256']},
                  'original Sapling stream: ' + member)
    iron = root / 'original/ironwood'
    sdk_identity = (iron / 'sdk-identity.log').read_text()
    q.require(ARCH in sdk_identity and q.fingerprint(iron / 'sdk-source/Cargo.lock')['sha256'] in sdk_identity and
              q.fingerprint(iron / 'sdk-source/src/main.rs')['sha256'] in sdk_identity, 'preserved Ironwood actor')
    audit = (root / 'proofs/claims.stdout').read_text()
    deps = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", audit))
    q.require('error:' not in audit and 'sorryAx' not in audit and all(
        {v.strip() for v in group.split(',')} <= {'propext', 'Classical.choice', 'Quot.sound'} for group in deps.values()),
        'unexpected proof artifact or axiom')
    for name in ('sapling', 'ironwood', 'decryptBytes_model', 'decrypt_model', 'encrypt_model', 'decrypt_wrongTag',
                 'recoverLocal_sound', 'checkLengths_ok_iff', 'appendTag_splitAppended', 'splitAppended_appendTag',
                 'block_eq_spec', 'poly1305_eq_spec', 'macData_eq_spec'):
        q.require(any(theorem.endswith('.' + name) for theorem in deps), 'missing theorem audit: ' + name)
    fault = root / 'faults'
    results = load(fault / 'faults.json')
    q.require([r['id'] for r in results] == ['baseline', *FAULTS], 'fault suite membership')
    pristine = (root / f'source/lean/{PRIMITIVE}/EthLib/Core.lean').read_text()
    for row in results:
        name = row['id']
        directory = fault / name
        q.require(row['source'] == q.fingerprint(directory / 'Core.lean') and
                  row['runtimeBuild']['exit'] == 0, 'fault compiled source identity: ' + name)
        if name == 'baseline':
            q.require((directory / 'Core.lean').read_text() == pristine and
                      row['outcome'] == 'unchanged-positive' and row['runtime']['exit'] == row['proof']['exit'] == 0,
                      'fault baseline')
            continue
        before, after, wrong = FAULTS[name]
        q.require(pristine.count(before) == 1 and (directory / 'Core.lean').read_text() == pristine.replace(before, after),
                  'source mutation: ' + name)
        q.require(row['outcome'] == 'behavioral-kill' and row['runtime']['exit'] != 0 and
                  wrong in (directory / 'runtime.stderr').read_text(), 'behavioral kill: ' + name)
        q.require(row['proofOutcome'] == 'protected-refinement-failed' and row['proof']['exit'] != 0 and
                  'error: Zcash/Primitives/ChaCha20Poly1305/EthLib/Refinement.lean:' in
                  (directory / 'proof.stdout').read_text(), 'meaningful proof failure: ' + name)
    q.read(root)
    print(f'{len(manifest["files"])} sealed files; {len(MODULES)} logical groups; {len(FAULTS)} behavioral and theorem-level separations')


def controls(root):
    with tempfile.TemporaryDirectory(prefix='aead-detached-controls-') as tmp:
        relocated = Path(tmp) / 'relocated'
        shutil.copytree(root, relocated)
        check(relocated)
        out = relocated / 'lean.stdout.jsonl'
        baseline = q.records(out)
        for name, reseal in [('stale-digest', False), ('resealed-memo', True), ('resealed-drop-row', True)]:
            cases = q.records(root / 'lean.stdout.jsonl')
            at = next(i for i, row in enumerate(cases) if row['id'] == 'sapling-native-output-1')
            if name == 'resealed-drop-row':
                del cases[at]
            else:
                for key in ('direct', 'replay'):
                    p = cases[at]['result'][key]['plaintext']
                    cases[at]['result'][key]['plaintext'] = q.flip(bytes.fromhex(p), 563).hex()
            q.dump(out, cases)
            if reseal:
                actor = load(relocated / 'lean.identity.json')
                actor['stdout'] = q.fingerprint(out)
                (relocated / 'lean.identity.json').write_text(json.dumps(actor))
                seal(relocated)
            try:
                check(relocated)
            except ValueError as e:
                expected = 'Lean values, reached operations or statuses' if reseal else 'bundle seal mismatch'
                q.require(str(e) == expected, 'control rejected at wrong stage: ' + str(e))
                print(f'{name}: rejected at {expected}')
            else:
                raise ValueError(f'undetected control: {name}')
            q.dump(out, baseline)
            shutil.copyfile(root / 'lean.identity.json', relocated / 'lean.identity.json')
            seal(relocated)
        check(relocated)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=['seal', 'read', 'controls'])
    p.add_argument('bundle', type=Path)
    a = p.parse_args()
    {'seal': seal, 'read': check, 'controls': controls}[a.mode](a.bundle)


if __name__ == '__main__':
    main()
