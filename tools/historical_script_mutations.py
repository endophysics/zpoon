"""Semantic controls on the historical signing route, not text-match kills.

Each witness runs the real ScriptVM probe through Lean's interpreter. Rebuild
all dependent modules selected by the witness and, for coupled changes, the
actual message correspondence theorem. Record all five module companions.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from historical_capture import require, records
from historical_v5_bytes import _strict_equal as equal
from lean_artifacts import module_files, search_path
from observations import identity
from script_sigops_exchange import wire
from v5_wire_mutations import compilation_order, mutation_closure, seed_overlay
import historical_script_reference as ref
from historical_script_qualification import original

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
CACHE = LEAN/'.lake/build/lib/lean'
SPROUT = Path('Zcash/Transaction/SignatureDigest/Sprout')
SPEC, EXEC, PROOF = (SPROUT/(n+'.lean') for n in ('Spec','Exec','Proofs'))
HIST = Path('Zcash/Validation/Historical')
TARGET = HIST/'ScriptDigestSpec.lean'
BRIDGE = HIST/'ScriptDigestProofs.lean'
PROBE = Path('Tests/ScriptVM.lean')
# id, edited module, old, new, occurrence count, independent witness
MUTANTS = (
    ('source-word', SPEC, 'UInt32Bytes view.version.original version', 'UInt32Bytes 2 version', 1, None),
    ('version-word', EXEC, 'appendUInt32 ByteArray.empty view.version.original', 'appendUInt32 ByteArray.empty 2', 1, 'raw-alias-5-alias-word'),
    ('raw-tag', EXEC, 'appendUInt32 out ctx.rawHashType', 'appendUInt32 out (ctx.rawHashType &&& 31)', 1, 'raw-v2-wide-type'),
    ('joinsplit-key', EXEC, 'auth.publicKey.extract body.bytes', 'ByteArray.empty', 1, 'raw-v2-join-key'),
    ('joinsplit-signature', EXEC, '(List.replicate 64 (0 : UInt8)).toByteArray', '(auth.signature.extract body.bytes)', 1, 'raw-v2-join-signature'),
    ('selector', TARGET, '| .sprout _ => .sprout', '| .sprout _ => .modern', 1, 'mode-v1-33'),
    ('script-code', TARGET, '.transparent input trial.candidate.site.program coin.value⟩', '.transparent input coin.scriptPubKey coin.value⟩', 3, 'execution-v4-redeem'),
    ('amount', TARGET, 'site.program coin.value⟩', 'site.program (coin.value+1)⟩', 3, 'execution-v3-p2pkh'),
    ('branch', TARGET, '⟨UInt32.ofNat branch, UInt32.ofNat trial.tag.toNat,', '⟨0, UInt32.ofNat trial.tag.toNat,', 2, 'execution-v4-p2pkh-later-branch'),
    ('coupled-tag', TARGET, 'UInt32.ofNat trial.tag.toNat', 'UInt32.ofNat (trial.tag.toNat % 32)', 3, 'mode-v4-33'),
)


REFACTORS = (
    ('refactor-comment', TARGET, 'def target (branch input : Nat)',
     '-- The caller retains the selected trial.\ndef target (branch input : Nat)', 1, 'execution-v4-redeem'),
    ('refactor-formatting', TARGET, '.transparent input trial.candidate.site.program coin.value⟩\n\n/-- The selected tag',
     '.transparent input\n      trial.candidate.site.program coin.value⟩\n\n/-- The selected tag', 1, 'execution-v4-redeem'),
    ('refactor-local-name', TARGET,
     'def target (branch input : Nat) (trial : VM.Trial) (coin : Output) : Context :=\n  ⟨UInt32.ofNat branch, UInt32.ofNat trial.tag.toNat,\n    .transparent input trial.candidate.site.program coin.value⟩',
     'def target (branch input : Nat) (trial : VM.Trial) (resolved : Output) : Context :=\n  ⟨UInt32.ofNat branch, UInt32.ofNat trial.tag.toNat,\n    .transparent input trial.candidate.site.program resolved.value⟩', 1, 'execution-v4-redeem'),
)


def artifacts(base, rel):
    files = module_files((base/rel).with_suffix('.olean'))
    return {suffix: identity(path.resolve(strict=True)) for suffix, path in files.items()}


def witness(row):
    if row['family'] == 'raw':
        query = {k:v for k,v in row.items() if k not in ('preimage','digest','error')}
        return query, dict(id=row['id'], preimage=row['preimage'], digest=None, error=None)
    query = original(row, 0)
    entry = row['inputs'][0]
    return query, dict(id=query['id'], status=entry['status'], events=entry['events'])


def expected_mutant(name, row, expected, actual):
    if name.startswith('refactor-'):
        equal(actual, expected, name+': changed observable trace')
        return
    if row['family'] == 'raw':
        baseline = bytes.fromhex(row['preimage'])
        if name == 'version-word':
            mutant = ref.le(2)+baseline[4:]
        elif name == 'raw-tag':
            mutant = baseline[:-4]+ref.le(row['hashType'] & 31)
        elif name == 'joinsplit-key':
            mutant = baseline[:-100]+baseline[-68:]
        elif name == 'joinsplit-signature':
            signature = ref.legacy_parse(bytes.fromhex(row['raw']))[-1]
            mutant = baseline[:-68]+signature+baseline[-4:]
        equal(actual, dict(expected, preimage=mutant.hex()), name+': changed field')
    elif name == 'selector':
        equal(actual, dict(expected, status='hashType', events=expected['events'][:-1]), name+': preflight')
    else:
        event = expected['events'][-1]
        require(event['kind'] == 'verify' and event['result'] is True, 'not a signed positive')
        previous = row['previousOutputs'][0]
        code = previous['scriptPubKey'] if name == 'script-code' else event['program']
        amount = previous['value'] + int(name == 'amount')
        branch = 0 if name == 'branch' else row['branch']
        tag = event['tag'] & 31 if name == 'coupled-tag' else event['tag']
        _, digest, error = ref.raw_digest(row['format'], bytes.fromhex(row['raw']), 0,
                                          bytes.fromhex(code), amount, tag, branch)
        require(not error and digest != event['digest'], name+': witness does not separate')
        events = expected['events'][:-1]+[dict(event, digest=digest, result=False)]
        equal(actual, dict(expected, status='falseTop', events=events), name+': changed verification')
    require(actual != expected, name+': historical expectation still accepted')


def run(output, provider, experiments=MUTANTS):
    output.mkdir(parents=True, exist_ok=True)
    prefix = subprocess.check_output([os.environ.get('ZPOON_LAKE','lake'),'env','lean','--print-prefix'],
                                     cwd=LEAN, text=True).strip()
    compiler = Path(prefix)/'bin/lean'
    cases = {r['id']:r for r in ref.cases()}
    report = dict(compiler=identity(compiler), provider=identity(provider), cases=[])
    for name, path, old, new, count, key in experiments:
        case = output/name
        case.mkdir(exist_ok=True)
        commands = []
        def execute(root, lib, label, args, stdin=b'', exitcode=0):
            cmd = [str(compiler), *map(str, args)]
            selected = search_path(LEAN, lib)
            p = subprocess.run(cmd, input=stdin, env=dict(os.environ, LEAN_PATH=selected), cwd=root,
                               capture_output=True, timeout=100)
            (case/(label+'.stdout')).write_bytes(p.stdout)
            (case/(label+'.stderr')).write_bytes(p.stderr)
            commands.append(dict(command=cmd, cwd=str(root), leanPath=selected, exit=p.returncode))
            require(p.returncode == exitcode, name+': '+label+' unexpected result; see '+str(case))
            return p.stdout
        roots = {PROOF} if key is None else {PROBE}
        if name == 'coupled-tag':
            roots.add(BRIDGE)
        paths = compilation_order(LEAN, mutation_closure(LEAN, {path}, roots)-{PROBE})
        if key is not None:
            request, expected = witness(cases[key])
            (case/'request.json').write_bytes(wire(request))
            (case/'expected.json').write_bytes(wire(expected))
            cmd = ['--run', LEAN/PROBE, provider]
            baseline, = records(execute(LEAN, CACHE, 'baseline', cmd, wire(request)))
            equal(baseline, expected, name+': baseline')
        else:
            execute(LEAN, CACHE, 'baseline', [LEAN/PROOF])
        modules = []
        with tempfile.TemporaryDirectory(prefix='historical-mutant-') as tmp:
            sandbox = Path(tmp).resolve()
            overlay = sandbox/'lib'
            overlay.mkdir()
            seed_overlay(CACHE, overlay, {p.with_suffix('.olean') for p in paths+[PROBE]})
            for i, rel in enumerate(paths):
                file = sandbox/rel
                file.parent.mkdir(parents=True, exist_ok=True)
                text = (LEAN/rel).read_text()
                if path == rel:
                    require(old != new and text.count(old) == count, name+': ambiguous or unchanged mutation')
                    text = text.replace(old, new)
                    require(text != (LEAN/rel).read_text(), name+': source identity did not change')
                    (case/'mutant.lean').write_text(text)
                file.write_text(text)
                module = (overlay/rel).with_suffix('.olean')
                module.parent.mkdir(parents=True, exist_ok=True)
                require(not any(p.exists() or p.is_symlink() for p in module_files(module).values()),
                        'baseline companion leaked into overlay')
                failure = rel == PROOF and key is None
                diagnostic = execute(sandbox, overlay, f'compile-{i}',
                                     ['--root='+tmp,'-o',module,file], exitcode=int(failure))
                if failure:
                    require(b'unsolved goals' in diagnostic and b'view.version.original' in diagnostic
                            and b'appendUInt32' in diagnostic and b'unknown' not in diagnostic,
                            'expected semantic original-word goal, not unrelated elaboration failure')
                modules.append(dict(module=str(rel), source=identity(LEAN/rel), original=artifacts(CACHE,rel),
                                    rebuilt=None if failure else artifacts(overlay,rel)))
            if key is not None:
                observed, = records(execute(sandbox, overlay, 'changed', cmd, wire(request)))
                expected_mutant(name, cases[key], expected, observed)
        report['cases'].append(dict(id=name, case=key, modules=modules, commands=commands,
                                    correspondenceRebuilt=BRIDGE in paths))
        print(name, 'passed', flush=True)
    (output/'report.json').write_bytes(wire(report))


if __name__ == '__main__':
    experiments = REFACTORS if len(sys.argv) > 3 and sys.argv[3] == '--refactors' else MUTANTS
    require(len(sys.argv) == (4 if experiments is REFACTORS else 3), 'usage: output provider [--refactors]')
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(strict=True), experiments)
