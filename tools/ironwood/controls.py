#!/usr/bin/env python3
"""Run mapped ownership and statement controls after the clean build."""

from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

from check import BUILD, LEAN, ROOT, TOOLS, guard, lake_env, require
from lean_artifacts import selected_lake
from lean_header import read_header
from lean_owners import module_source

STATEMENT = 'Zcash.Pools.Orchard.Statement.Ironwood'
SPEC = 'Zcash.Pools.Orchard.Statement.Spec'
SPEC_SHA256 = 'e9c45a4abd804a45598bbd0a6e032c420041f15238bb1ca3d8191cfdbd9f3543'


def change(text, before, after):
    require(text.count(before) == 1, 'mutation point changed: ' + before)
    return text.replace(before, after)


def shadows(tmp):
    # Use a real built project artifact to exercise compiled-path collision,
    # not a malformed .olean whose decoder would fail for another reason.
    leaf = Path(*SPEC.split('.'))
    for key, path in (
        ('LEAN_SRC_PATH', leaf.with_suffix('.lean')),
        ('LEAN_PATH', leaf.with_suffix('.olean')),
        ('LEAN_SRC_PATH', Path('ZpoonIronwood.lean')),
        ('LEAN_PATH', Path('ZpoonPallas.olean')),
    ):
        shadow = tmp / f'{key}-{path.name}'
        conflict = shadow / path
        conflict.parent.mkdir(parents=True)
        if path.suffix == '.olean':
            os.link(LEAN / BUILD / leaf.with_suffix('.olean'), conflict)
        else:
            conflict.write_text('def shadow : Nat := 7\n', encoding='utf-8')
        result = sp.run([sys.executable, '-B', TOOLS / 'check.py'], cwd=ROOT, text=True,
                        capture_output=True, env=lake_env() | {key: str(shadow)})
        offending_root = path.parts[0]
        if len(path.parts) == 1:
            offending_root = path.stem
        require(result.returncode and
                f'Lean artifact root shadows a reserved module: {shadow / offending_root}' in result.stderr,
                f'wrong-root control did not fail before elaboration: {key}: {result.stderr}')
        print('rejected', key, path, 'at ownership')


def strengths(tmp):
    spec = module_source(LEAN, SPEC)
    require(sha256(spec.read_bytes()).hexdigest() == SPEC_SHA256, 'unreviewed independent Action relation')
    statement = module_source(LEAN, STATEMENT).read_text(encoding='utf-8')
    client = (TOOLS / 'clients/Statement.lean').read_text(encoding='utf-8')
    header = read_header(client)
    require(not header.is_module and not header.prelude and
            [edge.module for edge in header.imports] == [STATEMENT], 'statement consumer import boundary changed')
    client = client[header.end:]
    probe = tmp / 'Consumer.lean'

    def run(name, body, failure=None, at_client=False):
        probe.write_text(body + '\n' + client, encoding='utf-8')
        result = sp.run([selected_lake(), 'env', 'lean', f'--root={LEAN}', probe], cwd=LEAN,
                        env=lake_env(), text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        if not failure:
            require(result.returncode == 0, name + ' did not elaborate:\n' + result.stdout[:1400])
            print('accepted', name)
            return
        errors = list(re.finditer(r'Consumer\.lean:(\d+):\d+: error: (.*?)(?=\n[^\n]*Consumer\.lean:|\Z)',
                                  result.stdout, re.S))
        require(result.returncode and errors, 'missing Lean control rejection: ' + name)
        line, message = int(errors[0][1]), errors[0][2]
        require((line > body.count('\n') + 1) == at_client and failure in message and
                not re.search(r'timeout|unknown module|maximum recursion depth|unknown identifier|\bsorry\b',
                              message, re.I), 'failure at unrelated boundary: ' + name + '\n' + result.stdout[:1400])
        print('rejected', name, 'at', 'independent consumer' if at_client else 'Action proof', line)

    run('unaltered', statement)
    run('inverted-restriction', change(statement, 'toField (flagField (i.disableCrossAddress.get d))⟩',
        'toField (flagField (!(i.disableCrossAddress.get d)))⟩'), 'change')
    checked = change(statement, '· left; rw [show p.noteCommit a.rcmNew _ _ _ _ _ = some x from hx]',
        '· have observed : p.noteCommit (bits w.rcmNew.2) a.newBase.val a.newTransmission.val '
        'a.newValue i.nullifier a.psiNew = some x := by with_reducible exact hx\n'
        '      left; rw [show p.noteCommit a.rcmNew _ _ _ _ _ = some x from observed]')
    run('explicit-new-rho', checked)
    run('altered-new-note-randomness', change(checked, 'i.nullifier a.psiNew = some x',
        'a.rhoOld a.psiNew = some x'), 'noteCommit')
    weakened = change(statement, 'OrderedActions (ActionRelation group p .postNu63) xs ws',
                      'OrderedActions (fun _ _ => True) xs ws')
    weakened = change(weakened, '.cons ha hw', '.cons trivial hw')
    run('coupled-weak-relation', weakened, 'ActionRelation', True)
    signature = '    ∃ ws, OrderedActions (ActionRelation group p .postNu63) xs ws ∧'
    assumed = change(statement, signature,
                     '    (∃ ws, OrderedActions (ActionRelation group p .postNu63) xs ws) →\n' + signature)
    assumed = change(assumed, '  induction xs with', '  intro assumed\n  clear assumed\n  induction xs with')
    run('assumed-witness-inventory', assumed, 'ActionRelation', True)


def main():
    guard()
    with tempfile.TemporaryDirectory(dir=LEAN / '.lake', prefix='ironwood-controls-') as name:
        tmp = Path(name)
        shadows(tmp)
        strengths(tmp)


if __name__ == '__main__':
    main()
