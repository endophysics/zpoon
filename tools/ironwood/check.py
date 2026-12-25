#!/usr/bin/env python3
"""Guard the unified Lake environment before elaboration or replay."""

import argparse
import json
import os
from pathlib import Path
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
TOOLS = LEAN.parent / 'tools' / 'ironwood'
BUILD = Path('.lake/build/lib/lean')
sys.path.insert(0, str(ROOT / 'tools'))
from lean_artifacts import (CORE_MODULES, PACKAGE_MODULES, PROJECT_MODULES, RETIRED_MODULES,
                            checked_lean_toolchain, expected_git_packages, guard_project_roots,
                            module_files, package_source_root, pinned_git_checkout, require_package, selected_lake)

SEARCH = ('LEAN_PATH', 'LEAN_SRC_PATH')


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def lake_env():
    return {key: value for key, value in os.environ.items() if key not in SEARCH}


def _roots(paths, binary, prefix):
    project = {name: LEAN / (BUILD if binary else folder) for name, folder in PROJECT_MODULES.items()}
    packages = {name: package_source_root(LEAN, pkg) / (BUILD if binary else '')
                for name, pkg in PACKAGE_MODULES.items()}
    core = dict.fromkeys(CORE_MODULES, prefix / ('lib/lean' if binary else 'src/lean'))
    if not binary:
        core['Lake'] = prefix / 'src/lean/lake'
    owners = project | packages | core | dict.fromkeys(RETIRED_MODULES)
    suffixes = ('.lean', *module_files(Path('Module.olean')))
    checked = set()
    for path in paths:
        path = Path(path or LEAN).absolute()
        require(path == path.resolve(), f'indirect Lean search root: {path}')
        if path in checked:
            continue
        checked.add(path)
        for name, expected in owners.items():
            base = path / name
            for candidate in (base, *(base.with_suffix(ext) for ext in suffixes)):
                if not (candidate.exists() or candidate.is_symlink()):
                    continue
                if name in RETIRED_MODULES:
                    require(False, f'stale split-package module root: {name} at {path}')
                allowed = candidate == base or (candidate.suffix != '.lean' if binary else
                                                candidate.suffix == '.lean')
                require(path == expected and allowed, f'wrong or shadowed {name} module root: {path}')
                require(not candidate.is_symlink(), f'indirect {name} module root: {candidate}')
    return checked


def guard():
    # Reject known collisions even if Lake would happen to select the right
    # owner first. Invoke Lake without any caller-provided search fallbacks.
    guard_project_roots(LEAN)
    env = lake_env()
    sp.run([sys.executable, '-B', TOOLS / 'prepare.py', '--check'], cwd=LEAN, env=env, check=True)
    require_package(LEAN)
    require((LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.1',
            'unreviewed Lean toolchain selection')
    for pkg, lock in expected_git_packages().items():
        pinned_git_checkout(package_source_root(LEAN, pkg), lock['rev'], untracked=True)
    lake = selected_lake()
    version, prefix, paths, sources = json.loads(sp.check_output([lake, 'env', sys.executable, '-c',
        'import json, os, subprocess as sp; print(json.dumps(['
        'sp.check_output(["lean", "--version"], text=True).strip(), '
        'sp.check_output(["lean", "--print-prefix"], text=True).strip(), '
        'os.environ["LEAN_PATH"], os.environ["LEAN_SRC_PATH"]]))'], cwd=LEAN, env=env, text=True))
    checked_lean_toolchain(ROOT, version)
    prefix = Path(prefix).resolve()
    built = _roots(paths.split(os.pathsep), True, prefix)
    _roots(sources.split(os.pathsep), False, prefix)
    require(LEAN / BUILD in built, 'missing unified compiled root')
    allowed = {LEAN / BUILD, prefix / 'lib/lean'} | {
        package_source_root(LEAN, pkg) / BUILD for pkg in expected_git_packages()}
    require(built <= allowed, 'unexpected compiled search path: ' + ', '.join(map(str, sorted(built - allowed))))
    return prefix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('args', nargs=argparse.REMAINDER, help='optional Lake command, e.g. build ironwood_compare')
    args = parser.parse_args()
    guard()
    if args.args:
        os.chdir(LEAN)
        lake = selected_lake()
        os.execvpe(lake, [lake, *args.args], lake_env())


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, sp.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
