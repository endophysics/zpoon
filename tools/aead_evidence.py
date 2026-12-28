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
LEAN_ACTOR = {
    'arch': 'arm64',
    'argv': ['lake', 'env', 'lean', '--run', 'Tests/ChaCha20Poly1305Qualification.lean'],
    'checkout': 'work/aei-aead',
    'compiler': ('Lean (version 4.37.1, arm64-apple-darwin24.6.0, '
                 'commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)'),
    'compilerBinary': {'size': 49968, 'sha256': 'c7da4c1b7adf0834e19aff92bf06da80172405a93f54964b4abbe820366a96de'},
    'env': {'LEAN_NUM_THREADS': '3'},
    'lake': 'Lake version 5.0.0-src+6be762c (Lean version 4.37.1)',
    'mode': 'lean --run',
    'revision': '8041131d89e30ccad5e52dd3f8587c0ea5d2836e',
}
OPENSSL_ACTOR = {
    'artifact': {'size': 7036160, 'sha256': 'f477f244377e345d788a7660e120b071e352c559580fa78a523b09f86064c90d'},
    'backend': 'OpenSSL 4.1.1 1 Dec 2026',
    'extension': '_rust.abi3t-darwin.so',
    'frontend': '51.0.1',
}
OPENSSL_OUTPUT = '2b82ff808585d8234f3073cbff047aaedf5cd21fe0334d404cb90755279cd759'
ROLES = (
    'lean.identity.json', 'lean.stdin.jsonl', 'lean.stdout.jsonl', 'lean.stderr',
    'openssl.identity.json', 'openssl.jsonl', 'proofs/claims.stdout', 'faults/faults.json',
    'original/sapling/native.launch.json', 'original/sapling/comparison.stdin.raw',
    'original/sapling/comparison.stdout.raw', 'original/sapling/comparison.stderr.raw',
    'original/ironwood/sdk.json', 'original/ironwood/sdk-identity.log',
    'original/ironwood/sdk-source/Cargo.lock', 'original/ironwood/sdk-source/src/main.rs',
    'upstream/ethlib-commit.json', 'upstream/rfc8439.txt', 'source/crates/offline-native/Cargo.lock',
)
MACH = {b'\xfe\xed\xfa\xcf', b'\xcf\xfa\xed\xfe', b'\xca\xfe\xba\xbe', b'\xbe\xba\xfe\xca'}
ARTIFACTS = ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig')
PRIMITIVE = 'Zcash/Primitives/ChaCha20Poly1305'
MODULES = [PRIMITIVE, PRIMITIVE + '/Proofs'] + [PRIMITIVE + '/EthLib/' + leaf
    for leaf in ('Base', 'Core', 'Model', 'FoundationProofs', 'Refinement')]
MODULES += [f'Zcash/Pools/{pool}/Recovery/{leaf}' for pool in ('Sapling', 'Orchard')
            for leaf in ('Aead', 'AeadProofs', 'Keys', 'KeysProofs')]
MODULES += ['Tests/ChaCha20Poly1305Claims', 'Tests/ChaCha20Poly1305Qualification']


def load(path):
    return q.decode(path.read_text())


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
    q.require(q.equal(manifest, {'schemaVersion': 1, 'files': inventory(root)}), 'bundle seal mismatch')
    files = manifest['files']
    for role in ROLES:
        q.require(role in files, 'missing required role: ' + role)
    actor = load(root / 'lean.identity.json')
    q.require(q.equal(actor.get('exit'), 0), 'Lean actor exit')
    q.require(q.equal({k: v for k, v in actor.items() if k not in {'exit', 'stdin', 'stdout', 'stderr', 'source'}},
                      LEAN_ACTOR), 'Lean actor identity')
    for role, name in (('stdin', 'lean.stdin.jsonl'), ('stdout', 'lean.stdout.jsonl'), ('stderr', 'lean.stderr')):
        q.require(q.equal(actor.get(role), files[name]), 'Lean actor streams')
    q.require(q.equal(actor.get('source'), files.get('source/lean/Tests/ChaCha20Poly1305Qualification.lean')),
              'Lean actor source')
    q.require(q.equal(load(root / 'openssl.identity.json'), OPENSSL_ACTOR), 'OpenSSL actor identity')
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
    q.require(launch['host'] == ARCH and q.equal(launch['exit'], [0, 0]) and
              launch['revision'] == 'a135aa7cb36c6426bb6128e05da24d96e20b3dae' and
              q.equal(launch['executable'], {'bytes': 78738672,
                  'sha256': 'd35697b13fe9a8830e50a0d3ce4a80868496306c25972a53c4d64da3a347b488'}),
              'Sapling actor identity')
    for member in ('comparison.stdin.raw', 'comparison.stdout.raw', 'comparison.stderr.raw'):
        identity = files['original/sapling/' + member]
        q.require(q.equal(launch['streams'][member], {'bytes': identity['size'], 'sha256': identity['sha256']}),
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
        q.require(q.equal(row['source'], q.fingerprint(directory / 'Core.lean')) and
                  q.equal(row['runtimeBuild']['exit'], 0), 'fault compiled source identity: ' + name)
        if name == 'baseline':
            q.require((directory / 'Core.lean').read_text() == pristine and
                      row['outcome'] == 'unchanged-positive' and
                      all(q.equal(row[role]['exit'], 0) for role in ('runtime', 'proof')),
                      'fault baseline')
            continue
        before, after, wrong = FAULTS[name]
        q.require(pristine.count(before) == 1 and (directory / 'Core.lean').read_text() == pristine.replace(before, after),
                  'source mutation: ' + name)
        q.require(row['outcome'] == 'behavioral-kill' and q.equal(row['runtime']['exit'], 1) and
                  wrong in (directory / 'runtime.stderr').read_text(), 'behavioral kill: ' + name)
        q.require(row['proofOutcome'] == 'protected-refinement-failed' and q.equal(row['proof']['exit'], 1) and
                  'error: Zcash/Primitives/ChaCha20Poly1305/EthLib/Refinement.lean:' in
                  (directory / 'proof.stdout').read_text(), 'meaningful proof failure: ' + name)
    # The original native producer recorded an identity and result stream, not a process exit field.
    # Require its captured stream as well as independent expected results; do not invent a status.
    q.require(files['openssl.jsonl']['sha256'] == OPENSSL_OUTPUT, 'original OpenSSL stream')
    q.read(root)
    q.require(files['original/ironwood/sdk.json']['sha256'] ==
              '7d6169264212003dc185438657a941e04fb71bfe8335bfc46325ae729411c55a', 'original Ironwood SDK stream')
    print(f'{len(manifest["files"])} sealed files; {len(MODULES)} logical groups; {len(FAULTS)} behavioral and theorem-level separations')


def change_late_case(root, actor, data, name):
    """Reseal the SDK case and both Lean streams while retaining the claimed late verdict."""
    case_id = 'late-commit' if name.startswith('late-commit-') else 'late-epk'
    case = next(row for row in data['negatives'] if row['id'] == case_id)
    action = bytes.fromhex(case['action'])
    calls = case['calls']
    stdin, stdout = (root / f'lean.{key}.jsonl' for key in ('stdin', 'stdout'))
    requests, results = q.records(stdin), q.records(stdout)
    request, result = (next(row for row in rows if row['id'] == 'ironwood-' + case_id)
                       for rows in (requests, results))
    reached = {row['role']: row for row in result['result']['reached']}
    if name.endswith('-tag'):
        note = name.endswith('-note-tag')
        i, offset = (5, 739) if note else (1, 819)
        case['action'] = request['raw'] = q.flip(action, offset).hex()
        call = calls[i]
        call['input'] = q.flip(bytes.fromhex(call['input']), len(call['input']) // 2 - 1).hex()
        reached[call['role']].update(input=call['input'], local=None)
        if not note:
            result['result']['reached'] = [reached['out']]
    elif name == 'late-commit-equal':
        donor = next(row for row in data['negatives'] if row['id'] == 'forged-cmx')
        calls[10]['output'] = donor['calls'][10]['output']
    elif name == 'late-epk-early-commit':
        calls[10]['output'] = q.flip(action[96:128], 0).hex()
    else:
        public = calls[11]['output'] = action[128:160].hex()
        reached['epk'].update(supplied=public, local=public)
    request['calls'] = calls[:len(request['calls'])]
    q.dump(stdin, requests)
    q.dump(stdout, results)
    actor.update(stdin=q.fingerprint(stdin), stdout=q.fingerprint(stdout))


def controls(root):
    with tempfile.TemporaryDirectory(prefix='aead-detached-controls-') as tmp:
        relocated = Path(tmp) / 'relocated'
        shutil.copytree(root, relocated)
        check(relocated)
        sdk = 'original/ironwood/sdk.json'
        paths = ('lean.stdin.jsonl', 'lean.stdout.jsonl', 'lean.identity.json', 'openssl.identity.json', sdk, MANIFEST)
        for name, expected in (
            ('stale-digest', 'bundle seal mismatch'),
            ('resealed-memo', 'Lean values, reached operations or statuses'),
            ('resealed-drop-row', 'Lean values, reached operations or statuses'),
            ('resealed-lean-exit-1', 'Lean actor exit'),
            ('resealed-lean-exit-false', 'Lean actor exit'),
            ('resealed-missing-openssl-identity', 'missing required role: openssl.identity.json'),
            ('resealed-substituted-openssl-identity', 'OpenSSL actor identity'),
            ('resealed-limit-1-textLength-true', 'original Lean requests'),
            ('resealed-ironwood-ordinal', 'original Ironwood occurrence'),
            ('resealed-ironwood-span', 'original Ironwood occurrence'),
            ('resealed-ironwood-omission', 'original Ironwood late failure roster'),
            ('resealed-ironwood-duplicate', 'original Ironwood late failure roster'),
            ('resealed-ironwood-late-commit-note-tag', 'owned disagreement before claimed stage: ironwood-late-commit'),
            ('resealed-ironwood-late-epk-note-tag', 'owned disagreement before claimed stage: ironwood-late-epk'),
            ('resealed-ironwood-late-epk-out-tag', 'owned disagreement before claimed stage: ironwood-late-epk'),
            ('resealed-ironwood-late-commit-equal', 'Ironwood first failed comparison'),
            ('resealed-ironwood-late-epk-early-commit', 'Ironwood first failed comparison'),
            ('resealed-ironwood-late-epk-equal', 'Ironwood first failed comparison'),
        ):
            actor_path = relocated / 'lean.identity.json'
            actor = load(actor_path)
            if name in ('stale-digest', 'resealed-memo', 'resealed-drop-row'):
                out = relocated / 'lean.stdout.jsonl'
                cases = q.records(out)
                at = next(i for i, row in enumerate(cases) if row['id'] == 'sapling-native-output-1')
                if name == 'resealed-drop-row':
                    del cases[at]
                else:
                    for key in ('direct', 'replay'):
                        p = cases[at]['result'][key]['plaintext']
                        cases[at]['result'][key]['plaintext'] = q.flip(bytes.fromhex(p), 563).hex()
                q.dump(out, cases)
                actor['stdout'] = q.fingerprint(out)
            elif name == 'resealed-limit-1-textLength-true':
                stdin = relocated / 'lean.stdin.jsonl'
                cases = q.records(stdin)
                limit = next(row for row in cases if row['id'] == 'limit-1')
                q.require(q.equal(limit['textLength'], 1), 'control requires original integer 1')
                limit['textLength'] = True
                q.dump(stdin, cases)
                actor['stdin'] = q.fingerprint(stdin)
            elif name.startswith('resealed-ironwood-'):
                data = load(relocated / sdk)
                first = data['positives'][0]
                if name.endswith('-ordinal'):
                    first['trace']['actionIndex'] = False
                elif name.endswith('-span'):
                    first['span'][0] = False
                elif name.startswith('resealed-ironwood-late-'):
                    change_late_case(relocated, actor, data, name.removeprefix('resealed-ironwood-'))
                else:
                    # Drop or replace the paired observation on both sides,
                    # including the successful actor's stream fingerprints.
                    duplicate = name.endswith('-duplicate')
                    def replace(rows, prefix):
                        donor = next(r for r in rows if r['id'] == prefix + 'late-commit')
                        at = next(i for i, r in enumerate(rows) if r['id'] == prefix + 'late-epk')
                        rows[at:at+1] = [donor] if duplicate else []
                    replace(data['negatives'], '')
                    for stream in ('stdin', 'stdout'):
                        path = relocated / f'lean.{stream}.jsonl'
                        rows = q.records(path)
                        replace(rows, 'ironwood-')
                        q.dump(path, rows)
                        actor[stream] = q.fingerprint(path)
                (relocated / sdk).write_text(json.dumps(data))
            elif name.startswith('resealed-lean-exit-'):
                actor['exit'] = 1 if name.endswith('-1') else False
            elif name == 'resealed-missing-openssl-identity':
                (relocated / 'openssl.identity.json').unlink()
            else:
                (relocated / 'openssl.identity.json').write_text(json.dumps(dict(OPENSSL_ACTOR, frontend='0.0')))
            if name != 'stale-digest':
                if name not in ('resealed-missing-openssl-identity', 'resealed-substituted-openssl-identity'):
                    actor_path.write_text(json.dumps(actor))
                seal(relocated)
            try:
                check(relocated)
            except ValueError as e:
                q.require(str(e) == expected, 'control rejected at wrong stage: ' + str(e))
                print(f'{name}: rejected at {expected}')
            else:
                raise ValueError(f'undetected control: {name}')
            for path in paths:
                shutil.copyfile(root / path, relocated / path)
        check(relocated)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=['seal', 'read', 'controls'])
    p.add_argument('bundle', type=Path)
    a = p.parse_args()
    {'seal': seal, 'read': check, 'controls': controls}[a.mode](a.bundle)


if __name__ == '__main__':
    main()
