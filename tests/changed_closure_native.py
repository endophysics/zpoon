"""Exercise native reuse refusals on a disposable copy of the real small fixture.

Run: python3 -I -S -B tests/changed_closure_native.py ACTUAL_FIXTURE_DIRECTORY FRESH_RESULT_JSON
"""
import argparse
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import changed_closure_fixture as fixture
from changed_closure_fixture import closure, manifest, transport, require

FINAL = 'added-removed-and-dedup'
PROBES = ['locate-toolchain', 'compiler']
C_SOURCE = 'workspace/lean/.lake/build/ir/Zcash/Native.c'
MODULE_TRACE = 'lean/.lake/build/lib/lean/Zcash/Native.trace'
HEADER = 'optional.h'
LOOKUP = '''#if __has_include("optional.h")
#include "optional.h"
#define FIXTURE_VALUE 11
#else
#define FIXTURE_VALUE 7
#endif
unsigned int fixture_provider(void *unused) { (void)unused; return FIXTURE_VALUE; }
'''


def preprocess(clang, provider, depfile, value, inputs):
    argv = [str(clang), '--no-default-config', '-O2', '-nostdinc', '-MD', '-MF', str(depfile),
            '-E', '-P', str(provider)]
    result = subprocess.run(argv, cwd=provider.parent, env={'LANG': 'C', 'LC_ALL': 'C'},
                            capture_output=True, text=True, timeout=10)
    raw_deps = depfile.read_text() if depfile.is_file() else ''
    _, colon, dependencies = raw_deps.replace('\\\n', '').partition(':')
    require(result.returncode == 0 and not result.stderr and f'return {value};' in result.stdout and
            colon == ':' and shlex.split(dependencies) == list(map(str, inputs)),
            f'raw preprocessor did not reach return {value} with the expected dependencies: {result}')
    return {'argv': argv, 'exit': result.returncode, 'stdout': result.stdout, 'stderr': result.stderr,
            'depfile': raw_deps}


def control(directory, scratch):
    base_seal = transport.load(directory / 'cases.json')[FINAL]['compact']
    base = (directory / FINAL / 'compact' / manifest.MANIFEST, base_seal)
    record = manifest.read_manifest(*base)
    root = scratch / 'package'
    shutil.copytree(directory / 'fixture', root, symlinks=True)
    require(fixture.source(root) == record['source'], 'copied package is not the selected fixture state')
    selected = record['selection']

    def update(name):
        return closure.update(root, closure.Request(scratch / name, fixture.source(root), base=base,
                                                    logs=scratch / (name + '-logs')),
                              selected['library'], selected['applications'], targets=tuple(selected['targets']),
                              providers=fixture.PROVIDERS, isolated_fixture=True)

    warm = update('warm')
    warm_launches = warm.record['metrics']['launches']
    require(warm.record['effective'] == record['effective'] and warm.record['build'] == record['build'] and
            all(row['status'] == 'unchanged-reused' for space in warm.record['metrics']['selection'].values()
                for row in space.values()) and [row['kind'] for row in warm_launches] == PROBES,
            'the normal producer did not hit the real compact fixture without builds, exports or dependency probes')
    prefix = Path((scratch / 'warm-logs' / warm_launches[0]['stdout']['name']).read_text().strip())
    clang = (prefix / 'bin/clang').resolve(strict=True)
    compiler = record['context']['build']['tools']['toolchain/' + clang.relative_to(prefix).as_posix()]
    require(transport.digest(clang) == compiler['sha256'] and clang.stat().st_size == compiler['bytes'],
            'raw preprocessing did not use the authenticated fixture compiler')
    native = record['build']['native']
    products = [root / name.removeprefix('workspace/') for name in (
        'workspace/lean/.lake/build/bin/native', 'workspace/' + fixture.PROVIDERS['native'].output)]
    before = [transport.digest(path) for path in products]

    def rejects(name, boundary, launches):
        try:
            update(name)
        except ValueError as exc:
            diagnostic = str(exc)
            require(boundary in diagnostic, f'{name} failed for the wrong reason: {diagnostic}')
        else:
            raise AssertionError(name + ' was accepted by the normal producer')
        observed = [path.name.split('.')[1] for path in sorted((scratch / (name + '-logs')).glob('*.stdout.log'))]
        require(observed == launches, f'{name} reached an unexpected process: {observed}')
        require(not (scratch / name / manifest.MANIFEST).exists() and
                [transport.digest(path) for path in products] == before,
                f'{name} wrote a checked manifest or touched the provider object/worker despite rejection')
        return {'diagnostic': diagnostic, 'launches': observed, 'source': fixture.source(root)}

    provider = root / next(iter(native['inputs'])).removeprefix('workspace/')
    original_provider = provider.read_text()
    provider.write_text(LOOKUP)
    header = provider.with_name(HEADER)
    require(not header.exists(), 'negative lookup header unexpectedly exists in the fixture copy')
    depfile = scratch / 'raw.d'
    lookup_boundary = 'native provider requires preprocessor-free standalone C'
    absent = {'raw': preprocess(clang, provider, depfile, 7, [provider]),
              'producer': rejects('negative-lookup-absent', lookup_boundary, PROBES)}
    header.write_text('/* present */\n')
    present = {'raw': preprocess(clang, provider, depfile, 11, [provider, header]),
               'producer': rejects('negative-lookup-present', lookup_boundary, PROBES)}
    header.unlink()
    require(absent['producer']['source'] != present['producer']['source'], 'new header did not alter source selection')

    provider.write_text(original_provider.replace('return 11;', 'return 13;'))
    require(transport.digest(provider) != next(iter(native['inputs'].values()))['sha256'],
            'dirty relink control did not change the provider input')
    generated = root / C_SOURCE.removeprefix('workspace/')
    original_c = generated.read_bytes()
    prototype = b'uint32_t fixture_provider(lean_object*);\n'
    require(original_c.count(prototype) == 1, 'fixture generated C lacks the selected provider declaration')
    generated.write_bytes(original_c.replace(prototype, prototype + b'#define fixture_provider(arg) 23u\n'))
    substitution = rejects('generated-c-and-provider', 'unchanged Lean module has wrong generated C', PROBES)
    generated.write_bytes(original_c)

    module_trace = root / MODULE_TRACE
    trace = transport.load(module_trace)
    old_hash = trace['outputs']['c']
    trace['outputs']['c'] = ('1' if old_hash[0] == '0' else '0') + old_hash[1:]
    module_trace.unlink()
    fixture.write(module_trace, trace)
    trace_substitution = rejects('wrong-lean-generated-c-trace', 'generated C differs from its Lean module trace',
                                 [*PROBES, 'verify-generated-c'])
    return {'base': base_seal, 'compiler': compiler, 'warm': PROBES, 'lookup_source': LOOKUP,
            'negative_lookup': {'absent': absent, 'present': present},
            'generated_c_and_provider': substitution, 'wrong_lean_generated_c_trace': trace_substitution}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixture', type=Path)
    parser.add_argument('result', type=Path)
    args = parser.parse_args()
    if args.result.exists() or args.result.is_symlink():
        parser.error('result must be a fresh path')
    with tempfile.TemporaryDirectory(prefix='changed-closure-native-') as name:
        report = control(args.fixture.resolve(strict=True), Path(name).resolve())
    fixture.write(args.result, report)
