#!/usr/bin/env python3
"""Isolated mixed-selection source mutations; run ROOT OUTPUT or verify ROOT OUTPUT.

These are Lean component controls, not evidence of accepted histories or runtime
execution. OUTPUT must be fresh. Verification reads receipts, sources and logs;
it does not execute Lean or establish that a log was honestly produced.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from lean_artifacts import (expected_git_packages, module_files, package_artifact_roots,
                            package_source_root, pinned_git_checkout, search_path)
from mutation_module_closure import Closure, sysroot_digest
from work_mutations import digest, module_path, transform

EXEC = 'Zcash.Experimental.NU8.Selection.Exec'
SPEC = 'Zcash.Experimental.NU8.Selection.Spec'
EXEC_WITNESS = 'Tests.NU8SelectionMutationExec'
SOURCE_WITNESS = 'Tests.NU8SelectionMutationSource'
BOUNDARY_WITNESS = 'Tests.NU8SelectionMutationBoundary'
FDLDF_WITNESS = 'Tests.NU8SelectionMutationFDLDF'
WINNER = 'def winner (s : Book) := choose score Tip.rank (eligible s)'
REVERSED = '''def winner (s : Book) :=
  (eligible s).foldl (fun best t => match best with
    | none => some t
    | some u => if score u ≤ score t ∧ (score u = score t → u.rank ≤ t.rank)
        then some t else some u) none'''
TIE = 'w = total → s.rank t ≤ s.rank u'
STEP = 'SourceTotal past (e :: xs) (total + w)'
PHASE_MATCH = 'a.image.phase.ConsensusEq b.image.phase'
IGNORE_FDLDF = '''Acceptance.RetainedCore.Phase.ConsensusEq
    (match a.image.phase, b.image.phase with
     | .modern x, .modern y => .modern {x with fdldf := y.fdldf}
     | x, _ => x) b.image.phase'''
CASES = [
    ('positive-exec', {}, EXEC_WITNESS, [EXEC], None),
    ('positive-source', {}, SOURCE_WITNESS, [SPEC], None),
    ('positive-boundary', {}, BOUNDARY_WITNESS, [EXEC], None),
    ('positive-fdldf', {}, FDLDF_WITNESS, [EXEC], None),
    ('ignore-fdldf', {EXEC: [(PHASE_MATCH, IGNORE_FDLDF)]},
     FDLDF_WITNESS, [EXEC], 'fdldf_separates'),
    # The independent witness calls the actual NU8 winner, not a stand-in fold.
    ('coupled-latest-tie', {EXEC: [(WINNER, REVERSED)],
                            SPEC: [(TIE, 'w = total → s.rank u ≤ s.rank t')]},
     EXEC_WITNESS, [EXEC, SPEC], 'earlier_equal_work'),
    ('omitted-contender', {EXEC: [(WINNER,
        'def winner (s : Book) := choose score Tip.rank ((eligible s).drop 1)')]},
     EXEC_WITNESS, [EXEC], 'heavier_not_omitted'),
    ('source-double-prefix', {SPEC: [(STEP,
        'SourceTotal past (e :: xs) (total + total + w)')]},
     SOURCE_WITNESS, [SPEC], 'source_add_once'),
    ('source-modular-total', {SPEC: [(STEP,
        'SourceTotal past (e :: xs) ((total + w) % (2 ^ 256))')]},
     SOURCE_WITNESS, [SPEC], 'source_add_once'),
]
ROOTS = [EXEC_WITNESS, SOURCE_WITNESS, BOUNDARY_WITNESS, FDLDF_WITNESS]
ENVIRONMENT = {'LEAN_PATH': 'isolated per-case project overlay plus locked Lake dependencies',
               'LEAN_SRC_PATH': 'unset', 'LEAN_SYSROOT': 'unset'}


def _check_result(output, entry, terminal, expected_failure, witness_line):
    if entry['module'] != terminal or (entry['exit'] == 0) != (expected_failure is None):
        raise ValueError('incorrect check outcome: ' + terminal)
    path = Path(entry['log'])
    if path.name != str(path):
        raise ValueError('invalid log path')
    data = (output / path).read_bytes()
    if digest(data) != entry['sha256']:
        raise ValueError('log digest mismatch: ' + str(path))
    text = data.decode('utf-8', errors='replace')
    if expected_failure is None:
        if 'error:' in text:
            raise ValueError('positive emitted an error')
    else:
        # Exactly one failure at the intended proof, not an earlier rejection,
        # missing import, parse error or failed mutant build.
        marker = f'{module_path(terminal)}:{witness_line}:'
        if text.count('error:') != 1 or marker not in text:
            raise ValueError('unexpected witness diagnostic: ' + str(path))
        if terminal in (EXEC_WITNESS, FDLDF_WITNESS):
            if 'unsolved goals' not in text:
                raise ValueError('selection witness did not expose a false goal')
        elif not any(x in text for x in ('Type mismatch', 'Application type mismatch')):
            raise ValueError('arithmetic witness did not expose a type mismatch')


def _witness_line(source, name):
    lines = source.decode().splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith('theorem ' + name + ' '))
    if name == 'source_add_once':
        return next(i + 1 for i in range(start, len(lines)) if lines[i].startswith('  exact '))
    # Unsolved goals are reported at the enclosing `by`.
    return next(i + 1 for i in range(start, len(lines)) if lines[i].rstrip().endswith(':= by'))


def run(root: Path, output: Path) -> dict:
    root, output = Path(root).resolve(), Path(output).resolve()
    output.mkdir(parents=True, exist_ok=False)
    lean_root = root / 'lean'
    closure = Closure(root, ROOTS, None, package_audit=True)
    sources = {m: closure.source_files[m].read_bytes() for m in (EXEC, SPEC, *ROOTS)}
    for name, pin in expected_git_packages().items():
        pinned_git_checkout(package_source_root(lean_root, name), pin['rev'], untracked=True)
    packages = package_artifact_roots(lean_root)
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT')}
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=lean_root, env=env, text=True).strip())
    lean = prefix / 'bin/lean'
    version = subprocess.check_output([str(lean), '--version'], env=env, text=True).strip()
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    if ((lean_root / 'lean-toolchain').read_text().strip() != pin['toolchain'] or
            pin['release'].lstrip('v') not in version or pin['source_commit'] not in version):
        raise ValueError('wrong Lean toolchain')
    compiler = {'version': version, 'sha256': digest(lean.read_bytes()), 'sysroot_sha256': sysroot_digest(prefix)}
    artifacts = lean_root / '.lake/build/lib/lean'
    with tempfile.TemporaryDirectory(prefix='nu8-selection-mutations-') as tmp:
        scratch = Path(tmp).resolve()
        base = scratch / 'base'
        base.mkdir()
        inventory = {}
        for module in closure.order:
            if module in ROOTS:
                continue
            for rel in module_files(module_path(module).with_suffix('.olean')).values():
                src = artifacts / rel
                if not src.is_file():
                    raise ValueError(f'missing companion {src}; build the scoped selection modules first')
                dst = base / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dst)
                inventory[str(rel)] = digest(dst.read_bytes())
        for module in (EXEC, SPEC, *ROOTS):
            dst = output / 'sources' / module_path(module)
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(sources[module])

        def compile_one(directory, module, label, emit):
            path = directory / module_path(module)
            path.parent.mkdir(parents=True, exist_ok=True)
            if not path.exists():
                path.write_bytes(sources[module])
            command = [str(lean), '-R', str(directory)]
            if emit:
                command += ['-o', str(path.with_suffix('.olean'))]
            command += [str(path)]
            search = os.pathsep.join([search_path(lean_root, directory), *map(str, packages)])
            result = subprocess.run(command, cwd=lean_root, env=dict(env, LEAN_PATH=search),
                                    capture_output=True, timeout=180)
            # Relativize only the private overlay prefix in diagnostic locations.
            log = (result.stdout + result.stderr).replace((str(directory) + '/').encode(), b'')
            name = label + '.log'
            (output / name).write_bytes(log)
            return {'module': module, 'exit': result.returncode, 'log': name, 'sha256': digest(log),
                    'command': ['lean', '-R', '$OVERLAY'] + (['-o', str(module_path(module).with_suffix('.olean'))] if emit else []) + [str(module_path(module))]}

        rows = []
        for name, changes, terminal, build, failure in CASES:
            directory = scratch / name
            shutil.copytree(base, directory)
            for module in build:
                for rel in module_files(module_path(module).with_suffix('.olean')).values():
                    (directory / rel).unlink(missing_ok=True)
            for module, edits in changes.items():
                dst = directory / module_path(module)
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(transform(sources[module], edits))
            stages = []
            for module in build:
                entry = compile_one(directory, module, name + '-' + module.split('.')[-1], True)
                stages.append(entry)
                if entry['exit'] != 0:
                    raise ValueError(f'{name}: changed module did not compile: {entry["log"]}')
            check = compile_one(directory, terminal, name + '-check', False)
            line = _witness_line(sources[terminal], failure) if failure else None
            _check_result(output, check, terminal, failure, line)
            rows.append({'id': name, 'terminal': terminal, 'witness': failure,
                         'changes': {m: digest(transform(sources[m], e)) for m, e in changes.items()},
                         'build': stages, 'check': check})
    report = {'format': 1, 'scope': 'mixed NU8 selection Lean component controls; not accepted-chain or runtime evidence',
              'compiler': compiler, 'environment': ENVIRONMENT, 'sources': closure.sources,
              'companions': inventory, 'cases': rows}
    (output / 'receipt.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    return verify(root, output)


def verify(root: Path, output: Path) -> dict:
    root, output = Path(root).resolve(), Path(output).resolve()
    report = json.loads((output / 'receipt.json').read_text())
    if report['format'] != 1 or report['environment'] != ENVIRONMENT:
        raise ValueError('incorrect receipt format or isolation')
    closure = Closure(root, ROOTS, None, package_audit=True)
    if report['sources'] != closure.sources:
        raise ValueError('source closure differs from receipt')
    sources = {}
    for module in (EXEC, SPEC, *ROOTS):
        sources[module] = (output / 'sources' / module_path(module)).read_bytes()
        if digest(sources[module]) != closure.sources[module]:
            raise ValueError('retained source mismatch: ' + module)
    if len(report['cases']) != len(CASES):
        raise ValueError('incorrect case count')
    for row, (name, changes, terminal, build, failure) in zip(report['cases'], CASES):
        if (row['id'], row['terminal'], row['witness']) != (name, terminal, failure) or row['changes'] != {
                m: digest(transform(sources[m], edits)) for m, edits in changes.items()}:
            raise ValueError('incorrect mutation: ' + name)
        if [entry['module'] for entry in row['build']] != build:
            raise ValueError('incomplete mutant build: ' + name)
        for entry in row['build']:
            module = entry['module']
            expected_command = ['lean', '-R', '$OVERLAY', '-o',
                                str(module_path(module).with_suffix('.olean')), str(module_path(module))]
            if entry['log'] != name + '-' + module.split('.')[-1] + '.log' or entry['command'] != expected_command:
                raise ValueError('incorrect build invocation: ' + name)
            _check_result(output, entry, module, None, None)
        if (row['check']['log'] != name + '-check.log' or
                row['check']['command'] != ['lean', '-R', '$OVERLAY', str(module_path(terminal))]):
            raise ValueError('incorrect witness invocation: ' + name)
        line = _witness_line(sources[terminal], failure) if failure else None
        _check_result(output, row['check'], terminal, failure, line)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=('run', 'verify'))
    parser.add_argument('root', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    result = globals()[args.action](args.root, args.output)
    print(json.dumps({'scope': result['scope'], 'cases': [row['id'] for row in result['cases']]}, indent=2))


if __name__ == '__main__':
    main()
