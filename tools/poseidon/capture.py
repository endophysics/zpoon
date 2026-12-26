#!/usr/bin/env python3
"""Capture only the six Poseidon SDK and Lean probe invocations used by the port."""

import argparse
import json
from pathlib import Path
import subprocess as sp

from lean_artifacts import PROJECT_MODULES, checked_lean_toolchain, selected_lake
from lean_header import read_header
from lean_owners import module_source
from review_transport import digest, load, require

ROOT = Path(__file__).resolve().parents[2]
PROBE = 'lean/Tests/PoseidonProbe.lean'
MUTATION = 'tools/poseidon/MutationValues.lean'
INPUT = 'input.json'
LANES = {
    'native': ('native', ['arithmetic'], INPUT),
    'native-parameters': ('native', ['parameters'], None),
    'lean-compiled': ('probe', ['$INPUT'], None),
    'lean-rounds-compiled': ('probe', ['--rounds'], None),
    'lean-interpreted': ('lean', ['--run', PROBE, '$INPUT'], None),
    'lean-rounds': ('lean', ['--run', PROBE, '--rounds'], None),
}


def info(path):
    return {'sha256': digest(path), 'bytes': path.stat().st_size}


def producer_sources(root):
    """Record both executable and mutant sources and their owned import closure."""
    paths = {PROBE, MUTATION}
    pending = list(paths)
    while pending:
        source = pending.pop()
        for edge in read_header((root/source).read_text(encoding='utf-8')).imports:
            if edge.module.partition('.')[0] not in PROJECT_MODULES:
                continue
            dependency = module_source(root/'lean', edge.module).relative_to(root).as_posix()
            if dependency not in paths:
                paths.add(dependency)
                pending.append(dependency)
    return {path: info(root/path) for path in sorted(paths)}


def actor(path):
    return {'identity': info(path), 'architecture': sp.check_output(['file', '-b', path], text=True).strip()}


def capture(original, sdk, out):
    lean = ROOT/'lean'
    lake = selected_lake()
    prefix = Path(sp.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=lean, text=True).strip())
    programs = {'native': sdk, 'probe': lean/'.lake/build/bin/poseidon_probe', 'lean': prefix/'bin/lean'}
    actors = {name: actor(path) for name, path in programs.items()}
    require(actors['native']['identity'] == load(original/'manifest.json')['executablesExcluded']['sdkObserver'],
            'retained SDK actor does not match the original P executable')
    compiler = sp.check_output([programs['lean'], '--version'], text=True).strip()
    checked_lean_toolchain(ROOT, compiler)
    sources = producer_sources(ROOT)
    out.mkdir()
    inputs = (original/'arithmetic-input.json').read_bytes()
    (out/INPUT).write_bytes(inputs)
    observations = {}
    for name, (program, args, stdin) in LANES.items():
        argv = [str(ROOT/PROBE) if arg == PROBE else str(out/INPUT) if arg == '$INPUT' else arg for arg in args]
        runner = [lake, 'env', programs[program]] if program == 'lean' else [programs[program]]
        completed = sp.run([*runner, *argv], cwd=lean, input=inputs if stdin else None,
                           stdin=None if stdin else sp.DEVNULL, capture_output=True, timeout=120)
        stdout, stderr = out/(name+'.json'), out/(name+'.stderr')
        stdout.write_bytes(completed.stdout)
        stderr.write_bytes(completed.stderr)
        require(completed.returncode == 0 and not completed.stderr, f'{name}: failed scoped actor invocation')
        require(actor(programs[program]) == actors[program], 'actor changed during execution: ' + program)
        observations[name] = {'actor': program, 'argv': args, 'viaLakeEnv': program == 'lean',
                              'stdin': info(out/stdin) if stdin else None,
                              'argumentInput': info(out/INPUT) if '$INPUT' in args else None,
                              'exit': completed.returncode, 'stdout': info(stdout), 'stderr': info(stderr)}
    require(sources == producer_sources(ROOT), 'producer sources changed during capture')
    (out/'launches.json').write_text(json.dumps({'schema': 'zpoon.poseidon.launches.v1', 'actors': actors,
        'compiler': compiler, 'sources': sources, 'captureSource': info(Path(__file__)), 'runs': observations},
        indent=2, sort_keys=True)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('original', 'sdk', 'out'):
        parser.add_argument(name, type=Path)
    opts = parser.parse_args()
    capture(opts.original.resolve(strict=True), opts.sdk.resolve(strict=True), opts.out.resolve())
