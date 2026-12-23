#!/usr/bin/env python3
"""Focused source mutations of checked work and preference modules.

run(root, output) creates a portable receipt; verify(root, output) only reads it.
The output must not already exist. Scratch artifacts are private and removed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from lean_artifacts import dependency_selected, module_files
from mutation_module_closure import Closure, sysroot_digest

WORK = 'Zcash.Chain.Historical.WorkSpec'
WORK_PROOF = 'Zcash.Chain.Historical.WorkProofs'
SPEC = 'Zcash.Chain.Historical.PreferenceSpec'
EXEC = 'Zcash.Chain.Historical.PreferenceExec'
WITNESS = 'Tests.WorkMutationWitness'
STEP = 'SourceTotal ⟨state, edge :: records⟩ (total + work)'
RANK = 'rank a ≤ rank b'
BRANCH = 'if Dominates work rank x y then some x else some y'
CASES = {
    'omitted-genesis': ({WORK: [('→ SourceTotal ⟨state, []⟩ work', '→ SourceTotal ⟨state, []⟩ 0')]}, WORK_PROOF),
    'omitted-edge': ({WORK: [(STEP, 'SourceTotal ⟨state, edge :: records⟩ total')]}, WORK_PROOF),
    'double-prefix': ({WORK: [(STEP, 'SourceTotal ⟨state, edge :: records⟩ (total + total + work)')]}, WORK_PROOF),
    'modular-total': ({WORK: [(STEP, 'SourceTotal ⟨state, edge :: records⟩ ((total + work) % (2 ^ 256))')]}, WORK_PROOF),
    'cast-total': ({WORK: [(STEP, 'SourceTotal ⟨state, edge :: records⟩ ((total + work) % (2 ^ 128))')]}, WORK_PROOF),
    'newest-first': ({SPEC: [(RANK, 'rank b ≤ rank a')]}, WITNESS),
    # Both the relation and its executable consumer are changed. The untouched
    # witness specifies the earlier leaf independently of either definition.
    'coupled-newest-first': ({SPEC: [(RANK, 'rank b ≤ rank a')], EXEC: [(BRANCH,
        'if work y ≤ work x ∧ (work y = work x → rank y ≤ rank x) then some x else some y')]}, WITNESS),
}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def module_path(module: str) -> Path:
    return Path(module.replace('.', '/') + '.lean')


def transform(source: bytes, edits) -> bytes:
    text = source.decode('utf-8')
    for old, new in edits:
        if text.count(old) != 1:
            raise ValueError('mutation site missing or ambiguous: ' + old)
        text = text.replace(old, new, 1)
    return text.encode('utf-8')


def run(root: Path, output: Path) -> dict:
    root, output = Path(root).resolve(), Path(output).resolve()
    output.mkdir(parents=True, exist_ok=False)
    lean_root = root / 'lean'
    closure = Closure(root, [WORK_PROOF, WITNESS], None)
    sources = {m: closure.source_files[m].read_bytes() for m in closure.order}
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT')}
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=lean_root, env=env, text=True).strip())
    lean = prefix / 'bin/lean'
    version = subprocess.check_output([str(lean), '--version'], env=env, text=True).strip()
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    if ((lean_root / 'lean-toolchain').read_text().strip() != pin['toolchain'] or
            pin['release'].lstrip('v') not in version or pin['source_commit'] not in version):
        raise ValueError('wrong Lean toolchain')
    compiler = digest(lean.read_bytes())
    sysroot = sysroot_digest(prefix)
    artifacts = lean_root / '.lake/build/lib/lean'
    dependency_artifacts = None
    if dependency_selected(lean_root):
        from ethlib_dependency import verified_library
        dependency_artifacts = verified_library(lean_root)
    # Each invocation uses a fresh root; never search the checkout via LEAN_PATH.
    with tempfile.TemporaryDirectory(prefix='work-mutations-') as scratch:
        scratch = Path(scratch)
        base = scratch / 'base'
        base.mkdir()
        inventory = {}
        for module in closure.order:
            if module == WITNESS:
                continue
            for role, rel in module_files(module_path(module).with_suffix('.olean')).items():
                src = (dependency_artifacts if module == 'EthLib' or module.startswith('EthLib.') else artifacts) / rel
                if not src.is_file():
                    raise ValueError(f'missing companion {src}; build the scoped work and preference proof modules first')
                dst = base / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
                inventory[str(rel)] = digest(dst.read_bytes())
        selected = {m: digest(sources[m]) for m in closure.order}
        source_dir = output / 'sources'
        for m in (WORK, WORK_PROOF, SPEC, EXEC, WITNESS):
            target = source_dir / module_path(m)
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(sources[m])
        env['LEAN_PATH'] = str(base)
        rows = []

        def compile_one(directory, module, label, emit):
            path = directory / module_path(module)
            path.parent.mkdir(parents=True, exist_ok=True)
            if not path.exists():
                path.write_bytes(sources[module])
            cmd = [str(lean), '-R', str(directory)]
            if emit:
                cmd += ['-o', str(path.with_suffix('.olean'))]
            cmd += [str(path)]
            actual_env = dict(env, LEAN_PATH=str(directory))
            result = subprocess.run(cmd, cwd=lean_root, env=actual_env, capture_output=True, timeout=180)
            log = result.stdout + result.stderr
            name = label + '.log'
            (output / name).write_bytes(log)
            return {'module': module, 'exit': result.returncode, 'log': name, 'sha256': digest(log),
                    'command': ['lean', '-R', '$OVERLAY'] + (['-o', str(module_path(module).with_suffix('.olean'))] if emit else []) + [str(module_path(module))]}

        for name, changes, terminal in [('positive-work', {}, WORK_PROOF), ('positive-rank', {}, WITNESS)] + [
                (name, *case) for name, case in CASES.items()]:
            directory = scratch / name
            shutil.copytree(base, directory)
            affected = (closure.affected(changes, [terminal]) if changes else
                        ([WORK, WORK_PROOF] if terminal == WORK_PROOF else [SPEC, EXEC, WITNESS]))
            for m in affected:
                for rel in module_files(module_path(m).with_suffix('.olean')).values():
                    (directory / rel).unlink(missing_ok=True)
            for m, edits in changes.items():
                target = directory / module_path(m)
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(transform(sources[m], edits))
            stages = []
            for module in affected:
                if module == terminal:
                    continue
                result = compile_one(directory, module, name + '-' + module.split('.')[-1], True)
                stages.append(result)
                if result['exit'] != 0:
                    raise ValueError(f'{name}: mutant does not compile: {result["log"]}')
            final = compile_one(directory, terminal, name + '-check', False)
            text = (output / final['log']).read_text(errors='replace')
            positive = name.startswith('positive-')
            if positive and final['exit'] != 0:
                raise ValueError(f'{name}: positive control failed: {final["log"]}')
            if not positive and (final['exit'] == 0 or 'error:' not in text):
                raise ValueError(f'{name}: no decisive Lean diagnostic: {final["log"]}')
            if not positive and terminal == WITNESS and 'did not evaluate to `true`' not in text:
                raise ValueError(f'{name}: witness failed for a reason other than #guard: {final["log"]}')
            if not positive and terminal == WORK_PROOF and not any(
                    marker in text for marker in ('error: Type mismatch', 'error: Application type mismatch')):
                raise ValueError(f'{name}: stored-total proof did not fail as expected: {final["log"]}')
            rows.append({'id': name, 'terminal': terminal, 'changes': {m: digest(transform(sources[m], e)) for m, e in changes.items()},
                         'build': stages, 'check': final})
    report = {'format': 1, 'scope': 'Lean source relations and preference components; not accepted-chain runtime',
              'compiler': {'sha256': compiler, 'version': version, 'sysroot_sha256': sysroot},
              'environment': {'LEAN_PATH': 'isolated per-case overlay', 'LEAN_SRC_PATH': 'unset', 'LEAN_SYSROOT': 'unset'},
              'sources': selected, 'companions': inventory, 'cases': rows}
    (output / 'receipt.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    return verify(root, output)


def verify(root: Path, output: Path) -> dict:
    """Reconsume retained sources and logs only; never execute Lean or evidence."""
    del root
    output = Path(output)
    report = json.loads((output / 'receipt.json').read_text())
    if report['format'] != 1 or report['environment'] != {'LEAN_PATH': 'isolated per-case overlay', 'LEAN_SRC_PATH': 'unset', 'LEAN_SYSROOT': 'unset'}:
        raise ValueError('incorrect receipt format or isolation')
    sources = {}
    for m in (WORK, WORK_PROOF, SPEC, EXEC, WITNESS):
        sources[m] = (output / 'sources' / module_path(m)).read_bytes()
        if digest(sources[m]) != report['sources'][m]:
            raise ValueError('source digest mismatch: ' + m)
    expected = [('positive-work', {}, WORK_PROOF), ('positive-rank', {}, WITNESS)] + [(n, *v) for n, v in CASES.items()]
    if len(report['cases']) != len(expected):
        raise ValueError('incorrect case count')
    for row, (name, changes, terminal) in zip(report['cases'], expected):
        if row['id'] != name or row['terminal'] != terminal or row['changes'] != {m: digest(transform(sources[m], e)) for m, e in changes.items()}:
            raise ValueError('incorrect mutation: ' + name)
        expected_build = [WORK] if terminal == WORK_PROOF else [SPEC, EXEC]
        if [stage['module'] for stage in row['build']] != expected_build or any(
                stage['exit'] != 0 for stage in row['build']):
            raise ValueError('invalid or incomplete mutant build: ' + name)
        check = row['check']
        if check['module'] != terminal or (check['exit'] == 0) != name.startswith('positive-'):
            raise ValueError('incorrect outcome: ' + name)
        for entry in row['build'] + [check]:
            if Path(entry['log']).name != entry['log']:
                raise ValueError('invalid log path')
            log = (output / entry['log']).read_bytes()
            if digest(log) != entry['sha256']:
                raise ValueError('log digest mismatch: ' + entry['log'])
        log = (output / check['log']).read_text(errors='replace')
        if not name.startswith('positive-') and ('error:' not in log or
                (terminal == WITNESS and 'did not evaluate to `true`' not in log) or
                (terminal == WORK_PROOF and not any(marker in log for marker in
                    ('error: Type mismatch', 'error: Application type mismatch')))):
            raise ValueError('non-decisive failure: ' + name)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('run', 'verify'))
    parser.add_argument('root', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    result = globals()[args.action](args.root, args.output)
    print(json.dumps({'cases': [r['id'] for r in result['cases']], 'scope': result['scope']}, indent=2))


if __name__ == '__main__':
    main()
