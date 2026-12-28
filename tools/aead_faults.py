#!/usr/bin/env python3
"""Compile altered EthLib copies in a small isolated package, never the active checkout."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from aead_qualification import fingerprint, require

NS = 'Zcash.Primitives.ChaCha20Poly1305'
REL = Path('Zcash/Primitives/ChaCha20Poly1305')
CHECK = 'if poly1305 (poly1305Key key nonce) (macData aad ciphertext) = tag then'
FAULTS = {
    'tag-omission': (CHECK, 'if True then', 'bad tag did not produce authentication failure'),
    'partial-tag': (CHECK, 'if (poly1305 (poly1305Key key nonce) (macData aad ciphertext)).toList.take 15 = tag.toList.take 15 then',
                    'bad tag did not produce authentication failure'),
    'wrong-message-counter': ('let ciphertext ← crypt key 1 nonce plaintext',
                              'let ciphertext ← crypt key 0 nonce plaintext', 'RFC ciphertext or tag differs'),
    'wrong-one-time-counter': ('let bytes := block key 0 nonce', 'let bytes := block key 1 nonce',
                               'RFC ciphertext or tag differs'),
    'swapped-mac-lengths': ('(ByteOrder.toLE 8 aad.size) ++ bytesOfVector (ByteOrder.toLE 8 ciphertext.size)',
                            '(ByteOrder.toLE 8 ciphertext.size) ++ bytesOfVector (ByteOrder.toLE 8 aad.size)',
                            'RFC ciphertext or tag differs'),
    'omitted-aad-padding': ('aad ++ pad16 aad ++ ciphertext', 'aad ++ ciphertext',
                            'RFC ciphertext or tag differs'),
}

REFINEMENT = 'error: Zcash/Primitives/ChaCha20Poly1305/EthLib/Refinement.lean:'
WRONG_TAG = '54:2: Tactic `rfl` failed: The left-hand side'
AUTH_GOAL = 'Except.error ChaCha20Poly1305Error.authenticationFailed'
MAC = '535:64: unsolved goals'
AAD = 'aad.data.toList ++ Rfc8439.pad16 aad.data.toList ++ '
CIPHERTEXT = 'ciphertext.data.toList ++ Rfc8439.pad16 ciphertext.data.toList ++ '
LENGTHS = 'leBytes 8 aad.size ++ leBytes 8 ciphertext.size'
RFC_MAC = AAD + CIPHERTEXT + LENGTHS
PROOF_TARGETS = {
    # decrypt_eq_error_of_tag_ne
    'tag-omission': (WRONG_TAG, ('⊢ (do Except.ok () if True then crypt key 1 nonce ciphertext', AUTH_GOAL)),
    'partial-tag': (WRONG_TAG, ('⊢ (do Except.ok () if List.take 15', 'List.take 15 (Vector.toList tag)', AUTH_GOAL)),
    # encrypt_eq_ok_iff_spec, not the earlier counter-independent encrypt_size proof.
    'wrong-message-counter': ('568:13: Tactic `cases` failed with a nested error:', (
        'Dependent elimination failed: Failed to solve equation',
        'Except.ok (ciphertext, tag) = match crypt key 0 nonce plaintext with',
        'Except.ok (v, poly1305 (poly1305Key key nonce) (macData aad v))', 'at case `Eq.refl`')),
    # poly1305Key_eq_spec
    'wrong-one-time-counter': ('517:2: unsolved goals', ('⊢ (block key 1 nonce)[k] = (block key 0 nonce)[k]',)),
    # macData_eq_spec
    'swapped-mac-lengths': (MAC, ('⊢ ' + AAD + CIPHERTEXT + 'leBytes 8 ciphertext.size ++ leBytes 8 aad.size = ' +
                             RFC_MAC,)),
    'omitted-aad-padding': (MAC, ('⊢ aad.data.toList ++ ' + CIPHERTEXT + LENGTHS + ' = ' + RFC_MAC,)),
}
TAG_CASCADE = ('605:19: Invalid projection:', '605:4: Type mismatch')
PROOF_CASCADE = {
    'tag-omission': TAG_CASCADE,
    'partial-tag': TAG_CASCADE,
    'wrong-message-counter': ('34:14: unsolved goals', '38:12: Invalid projection:', '79:14: unsolved goals',
        '83:13: Tactic `cases` failed', '101:14: unsolved goals', '105:13: Tactic `cases` failed',
        '573:12: Insufficient number of fields'),
}


def targeted_proof_failure(directory, name, exit_code):
    if type(exit_code) is not int or exit_code != 1:
        return False
    errors = []
    for stream in ('stdout', 'stderr'):
        for block in re.split(r'(?m)^(?=(?:error|warning): )', (directory / f'proof.{stream}').read_text()):
            line = block.partition('\n')[0]
            if line.startswith('error: ') and line != 'error: build failed':
                errors.append((line, block))
    primary, goal = PROOF_TARGETS[name]
    cascade = tuple(REFINEMENT + prefix for prefix in PROOF_CASCADE.get(name, ()))
    target = None
    for line, block in errors:
        if line == REFINEMENT + primary:
            if target is not None:
                return False
            target = ' '.join(block.split())
        elif not line.startswith(cascade):
            return False
    return target is not None and all(fragment in target for fragment in goal)


def execute(root, directory, label, command):
    p = subprocess.run(command, cwd=root, env={**os.environ, 'LEAN_NUM_THREADS': '3'},
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
    (directory / f'{label}.stdout').write_bytes(p.stdout)
    (directory / f'{label}.stderr').write_bytes(p.stderr)
    return {'argv': command, 'exit': p.returncode}


def run(repo, out):
    out.mkdir()
    public = (repo / 'examples/public/ChaCha20Poly1305Client.lean').read_text()
    public = public.replace(f'import {NS}.Proofs\n', f'import {NS}\n')
    public = public[:public.index('open Zcash.Primitives.ChaCha20Poly1305.EthLib.Models')] + public[public.index('private def key'):]
    results = []
    for name in ('baseline', *FAULTS):
        destination = out / name
        destination.mkdir()
        with tempfile.TemporaryDirectory(prefix='aead-fault-') as tmp:
            root = Path(tmp)
            (root / REL).parent.mkdir(parents=True)
            shutil.copytree(repo / 'lean' / REL, root / REL)
            shutil.copyfile(repo / 'lean' / REL.with_suffix('.lean'), root / REL.with_suffix('.lean'))
            shutil.copyfile(repo / 'lean/lean-toolchain', root / 'lean-toolchain')
            (root / 'lakefile.toml').write_text('name = "zcashLean"\n[[lean_lib]]\nname = "Zcash"\n')
            core = root / REL / 'EthLib/Core.lean'
            if name in FAULTS:
                before, after, wrong = FAULTS[name]
                text = core.read_text()
                require(text.count(before) == 1, 'fault anchor: ' + name)
                core.write_text(text.replace(before, after))
            shutil.copyfile(core, destination / 'Core.lean')
            (root / 'Client.lean').write_text(public)
            shutil.copyfile(root / 'Client.lean', destination / 'Client.lean')
            build = execute(root, destination, 'runtime-build', ['lake', 'build', '+' + NS])
            runtime = execute(root, destination, 'runtime', ['lake', 'env', 'lean', '--run', 'Client.lean']) if not build['exit'] else None
            proof = execute(root, destination, 'proof', ['lake', 'build', '+' + NS + '.Proofs'])
            summary = dict(id=name, source=fingerprint(destination / 'Core.lean'), runtimeBuild=build, runtime=runtime,
                           proof=proof)
            if name == 'baseline':
                require(build['exit'] == runtime['exit'] == proof['exit'] == 0, 'unchanged baseline')
                summary['outcome'] = 'unchanged-positive'
            elif build['exit']:
                summary['outcome'] = 'invalid-runtime-build'
            elif runtime['exit'] and wrong in (destination / 'runtime.stderr').read_text():
                summary['outcome'] = 'behavioral-kill'
            else:
                summary['outcome'] = 'unclassified-runtime'
            if name in FAULTS:
                summary['proofOutcome'] = ('protected-refinement-failed'
                    if targeted_proof_failure(destination, name, proof['exit']) else 'refinement-unclassified')
            results.append(summary)
    (out / 'faults.json').write_text(json.dumps(results, indent=2) + '\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo', type=Path)
    p.add_argument('out', type=Path)
    a = p.parse_args()
    run(a.repo, a.out)


if __name__ == '__main__':
    main()
