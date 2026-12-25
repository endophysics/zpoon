"""One clean-room Lake build for both concrete-BLAKE lanes and their audits.

The build and export records are engineering attestations by the selected
builder, not a proof of either compiler correctness or process execution.
Detached consumption never runs the retained programs or imports their code.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tomllib

import integrity
from lean_artifacts import expected_git_packages, module_files, package_source_root, provision_dependencies
from lean_owners import VENDOR_LOCK, OWNED_PREFIXES, declaration_exclusions, locked_vendor_files, permitted_legacy_modules
from historical_mutation import lean_inventory
from historical_v5_bytes import _strict_equal as equal
from observations import canonical_hash, identity, sha256
from qualification import require, run_process
from review_transport import load

ACTORS = {'mixed_probe': 'mixed_block_commitments_probe', 'nu8_probe': 'historical_nu8_raw_probe'}
MAIN = 'Zcash.Runtime.Historical.MixedBlockMain'
PROOFS = 'Zcash.Validation.Historical.ConcreteBlakeProofs'
TESTS = ('Tests.ConcreteBlakeDependencies', 'Tests.ConcreteBlakeRuntime', 'Tests.HistoricalNu8RawProbe',
         'Tests.HistoricalSourceDomain', 'Tests.NU8Source', 'Tests.PrivateHistory', 'Zcash.Meta.CompilerLowering')
TARGETS = (*ACTORS.values(), '+Tests.ConcreteBlakeDependencies', '+Tests.ConcreteBlakeRuntime')
# The full NU8 library includes FeesProfile, which embeds this literal at elaboration.
EXTRA_INPUTS = ('examples/downstream/Blake2b256.lean', 'examples/downstream/SaplingProvenance.lean',
                'lean/vendor/NOTICE', 'lean/vendor/LICENSE-APACHE',
                'profiles/configured-regtest-nu7.json', 'fixtures/nu8-economics/configured-regtest-nu8-funded.json')
RECORDS = ('build.json', 'fresh-integrity.json')
TOOLS = ('lean', 'lake', 'leanc', 'clang')
LIB = Path('lean/.lake/build/lib/lean')
BIN = Path('lean/.lake/build/bin')


def _save(path, value):
    with path.open('x') as out:
        json.dump(value, out, sort_keys=True, separators=(',', ':'))
        out.write('\n')


def inputs(root):
    vendor = locked_vendor_files(root)
    return ({'lean/' + name: digest for name, digest in lean_inventory(root / 'lean').items()}
            | {name: sha256(root / name) for name in EXTRA_INPUTS}
            | ({VENDOR_LOCK.as_posix(): sha256(root / VENDOR_LOCK)} if vendor else {})
            | {'lean/vendor/' + name: value for name, value in vendor.items()})


def _sources(record, selected, staged):
    equal(record['inputs'], selected, 'stale build source')
    equal(staged, selected, 'different isolated build inputs')


def _modules(root):
    # Lean generates shared equation/congruence lemmas in the first module
    # needing them. Preserve the contract's library import order, then add
    # only our executable root (other roots each define a different `main`).
    from zpoon import selected_modules
    names = {'lean/' + name for name in lean_inventory(root / 'lean')}
    library, applications = selected_modules(root, source_names=names)
    require(MAIN in applications and PROOFS in library, 'missing concrete consumer module')
    return [*library, MAIN]


def _import_set(work):
    libraries = (work / LIB,)
    expected = {work / LIB / (module.replace('.', '/') + '.olean') for module in (*_modules(work), *TESTS)}
    actual = {p for lib in libraries for p in lib.rglob('*.olean')}
    require(actual == expected, 'fresh import module set differs: ' + str(sorted(actual ^ expected)))
    # Lake's split-module trace records whether Lean produced a split module.  Require
    # the complete group even when a particular consumer would not open every
    # part: an import-all audit and --run can consume private bodies and IR.
    files = {role: {} for role in ('compilation', 'audit', 'interpreted', 'editor', 'linked')}
    allowed = set()
    hashes = {}
    def add(role, path):
        require(path.is_file() and not path.is_symlink(), 'missing or unsafe artifact: ' + str(path))
        if path not in hashes:
            hashes[path] = sha256(path)
        files[role][path.relative_to(work).as_posix()] = hashes[path]

    legacy = permitted_legacy_modules(work / 'lean', locked_vendor_files(work))
    for module in sorted(expected):
        require(module.resolve() == work.resolve() / module.relative_to(work), 'indirect package artifact')
        name = '.'.join(module.relative_to(work / LIB).with_suffix('').parts)
        trace = module.with_suffix('.trace')
        require(trace.is_file() and not trace.is_symlink(), 'missing or unsafe artifact: ' + str(trace))
        metadata = json.loads(trace.read_text())
        mode = metadata['outputs']['m']
        require(metadata['synthetic'] is False and
                (mode is True or (mode is False and name in legacy)), 'not a fresh module build: ' + str(trace))
        group = module_files(module).values() if mode else (module,)
        for path in group:
            allowed.add(path)
            # Both ordinary compilation and --run can request import-all;
            # conservatively bind the whole group to each import role.
            for role in ('compilation', 'audit', 'interpreted'):
                add(role, path)
        for role in ('compilation', 'audit', 'interpreted'):
            add(role, trace)
        add('editor', module.with_suffix('.ilean'))
    actual_group = {p for lib in libraries for p in lib.rglob('*') if p.is_file() and
                    (p.name.endswith(('.olean', '.olean.server', '.olean.private', '.ir', '.ir.sig')))}
    require(actual_group == allowed, 'foreign or missing module artifact: ' + str(sorted(map(str, actual_group ^ allowed))))
    for name in ACTORS.values():
        for suffix in ('', '.trace', '.rsp'):
            add('linked', work / BIN / (name + suffix))
    return files


def _dependency_roots(work):
    return {name: package_source_root(work / 'lean', name) / '.lake/build/lib/lean'
            for name in expected_git_packages()}


def environment(programs, original, *, imports, dependency_roots=()):
    # No inherited LEAN_PATH, Lake overrides, or outer workspace build directories.
    env = {'PATH': str(Path(programs['lean']['path']).parent) + ':/usr/bin:/bin'}
    if imports:
        env['LEAN_PATH'] = os.pathsep.join(map(str, (original / 'build' / LIB, *dependency_roots)))
    return env


def _steps(tools, work):
    lean = tools['lean']['path']
    modules = _modules(work)
    return (
        ('compiler', [lean, '--version'], 30),
        ('lake', [tools['lake']['path'], '--version'], 30),
        ('build', [tools['lake']['path'], '--no-cache', '--rehash', '--fail-fast', '--no-ansi',
                   'build', *TARGETS, *('+' + m for m in modules)], 1800),
        ('export', [lean, '--run', 'Zcash/Meta/IntegrityExport.lean', '--', '--check-closure',
                    *(word for name in modules for word in ('--module', name)),
                    *(word for prefix in OWNED_PREFIXES for word in ('--owned-prefix', prefix)),
                    *(word for name in declaration_exclusions(locked_vendor_files(work))
                      for word in ('--dependency-module', name))], 900),
    )


def _execute(output, tools, step):
    label, command, timeout = step
    cwd = output / 'build/lean'
    env = environment(tools, output, imports=label == 'export',
                      dependency_roots=_dependency_roots(output / 'build').values())
    rows = []
    run_process(cwd, output, label, command, rows, timeout=timeout, env=env, read_transcript=False)
    return dict(rows[0], cwd=str(cwd), env=env)


def _launches(output, original, record, export):
    tools = record['tools']
    for step, row in zip(_steps(tools, output / 'build'), [*record['commands'], export['command']], strict=True):
        label, command, timeout = step
        expected = dict(label=label, command=command, timeoutSeconds=timeout, exitCode=0, timedOut=False,
                        cwd=str(original / 'build/lean'),
                        env=environment(tools, original, imports=label == 'export',
                                        dependency_roots=_dependency_roots(original / 'build').values()))
        for stream in ('stdout', 'stderr'):
            name = f'{label}.{stream}.log'
            expected[stream] = identity(output / name) | {'path': str(original / name)}
        equal(row, expected, 'fresh ' + label + ' launch')


def _semantic(path, contract, original, compiler, *, fresh):
    """Recompute the complete selected graph and owned kernel projection."""
    observed = load(path)
    work = path.parent / 'build'
    requested = _modules(work)
    equal(observed['requested_modules'], requested, 'integrity roots')
    equal(observed['owned_prefixes'], list(OWNED_PREFIXES), 'integrity ownership')
    equal(observed.get('dependency_modules', []), declaration_exclusions(locked_vendor_files(work)),
          'integrity dependency modules')
    equal(observed['toolchain'], contract['toolchain'], 'integrity toolchain')
    library = Path(compiler['path']).parents[1] / 'lib/lean'
    equal(observed['toolchain_lib'], str(library), 'resolved compiler library')
    external, builtin = integrity._resolved_module_owners(
        original / 'build/lean', observed, OWNED_PREFIXES, _dependency_roots(original / 'build'),
        recorded_toolchain_lib=None if fresh else library)
    integrity._check_source_headers(work / 'lean', observed, external=external, builtin=builtin)
    modules = {r['module']: r for r in contract['import_graph']}
    selected_modules = sorted(set(requested) | external)
    equal([r for r in observed['modules'] if r['module'] not in builtin],
          [modules[name] for name in selected_modules], 'fresh module import graph')
    # Use the same key as zpoon.current_model: stand-alone Lake roots each own `main`.
    for row in observed['declarations']:
        if row['home_module'] == MAIN and row['name_text'] == 'main':
            row['name_text'] = MAIN + '#main'
    declarations = integrity._export_declarations(observed)
    partial = [name for name in contract['runtime_partial_loops'] if name in declarations]
    violations, _ = integrity._export_integrity_violations(observed, declarations, {'runtime_partial_loops': partial})
    require(not violations, 'fresh compiler integrity: ' + '; '.join(violations))
    selected_modules = set(requested)
    selected = {r['name_text']: r for r in contract['declarations'] if r['home_module'] in selected_modules}
    require(selected.keys() == declarations.keys(), 'fresh declaration inventory differs')
    for name, row in declarations.items():
        actual = {key: row[key] for key in ('name_text', 'home_module', 'kind', 'visibility', 'compiler', 'axioms')}
        actual.update({key: row[key] for key in ('exported', 'exposed_body', 'meta') if key in row})
        actual['type_digest'] = integrity.digest(row['type'])
        equal(actual, selected[name], 'fresh type, compiler and axioms: ' + name)
    definitions = integrity._semantic_definition_rows(declarations)
    expected = [r for r in contract['definitions'] if r['name'] in selected]
    equal(definitions, expected, 'fresh semantic definition closure')
    return dict(modules=len(selected_modules), externalModules=len(external),
                declarations=len(selected), definitions=len(definitions),
                declarationSha256=canonical_hash(selected), definitionSha256=canonical_hash(definitions),
                publicTheorems=[r for r in selected.values() if r['home_module'] == PROOFS and
                                r['kind'] == 'thm' and r['visibility'] == 'public'])


def _programs(work, original, record, programs):
    for key, name in ACTORS.items():
        path = BIN / name
        built = identity(work / path) | {'path': str(original / 'build' / path)}
        equal(built, record['executables'][key], 'substituted build output: ' + key)
        equal(programs[key], built, 'unbound executable: ' + key)
    equal(programs['lean'], record['tools']['lean'], 'foreign audit compiler')


def _prerequisite(record, export, deps, contract):
    require(record and record.get('schema') == 'zpoon.concrete-blake.build.v2', 'missing or foreign build receipt')
    require(export and export.get('schema') == 'zpoon.concrete-blake.integrity.v1', 'missing or foreign integrity receipt')
    require(record['sourceSha256'] == deps['sourceSha256'], 'stale build source closure')
    require(record['contractDigest'] == deps['contractDigest'] == contract['digest'], 'wrong selected build contract')
    equal(record['toolchains'], deps['toolchains'], 'different build toolchain')
    require(export['buildSha256'] == canonical_hash(record), 'integrity export from another build')
    require(export['importsSha256'] == canonical_hash(record['artifacts']), 'foreign audit imports')


def _tools(root, output, record, locate):
    tools = record['tools']
    require(set(tools) == set(TOOLS), 'incomplete build tools')
    for key, item in tools.items():
        require(Path(item['path']) == Path(tools['lean']['path']).with_name(key), 'different build tool prefix')
        locate(item)
    version = (output / 'compiler.stdout.log').read_text().strip()
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    require(version == record['toolchains']['lean'] and pin['release'].removeprefix('v') in version and
            pin['source_commit'] in version and (output / 'lake.stdout.log').read_text().strip(),
            'unselected Lean build toolchain')


def verify(root, output, deps, contract, locate, *, fresh):
    """No path from a receipt is executed or used as a detached filesystem root."""
    original = Path(deps['output'])
    work = output / 'build'
    for name in RECORDS:
        require((output / name).is_file(), 'missing build prerequisite: ' + name)
    record, export = (load(output / name) for name in RECORDS)
    _prerequisite(record, export, deps, contract)
    _sources(record, inputs(root), inputs(work))
    _programs(work, original, record, deps['programs'])
    _tools(root, output, record, locate)
    equal(_import_set(work), record['artifacts'], 'substituted audit artifact')
    _launches(output, original, record, export)
    expected = [identity(output / name) | {'path': str(original / name)} for name in RECORDS]
    equal(deps['prerequisites'], expected, 'substituted qualification prerequisite')
    if not fresh:
        equal(_semantic(output / 'export.stdout.log', contract, original, record['tools']['lean'], fresh=False),
              export['observed'], 'different fresh integrity export')
    return record, export


def issue(root, output, deps, contract):
    work = output / 'build'
    work.mkdir()
    selected = inputs(root)
    for name in selected:
        dest = work / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / name, dest)
    equal(inputs(work), selected, 'fresh build source copy')
    lean = work / 'lean'
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=lean, text=True).strip()).resolve(strict=True)
    tools = {name: identity(prefix / 'bin' / name, executable=True) for name in TOOLS}
    require(not (lean / '.lake').exists(), 'isolated build contains previous artifacts')
    provision_dependencies(root / 'lean', lean)
    *steps, export_step = _steps(tools, work)
    commands = [_execute(output, tools, step) for step in steps]
    equal(inputs(work), selected, 'source changed during build')
    # Retain imports, interpreter artifacts, editor metadata and Lake traces.
    # Intermediate C and object files are not used by the selected consumers.
    shutil.rmtree(lean / '.lake/build/ir')
    programs = {key: identity(work / BIN / name, executable=True) for key, name in ACTORS.items()}
    deps['programs'].update(programs, lean=tools['lean'])
    record = dict(schema='zpoon.concrete-blake.build.v2', sourceSha256=deps['sourceSha256'],
                  contractDigest=contract['digest'], inputs=selected, tools=tools, toolchains=deps['toolchains'],
                  commands=commands, artifacts=_import_set(work), executables=programs)
    _save(output / RECORDS[0], record)
    command = _execute(output, tools, export_step)
    observed = _semantic(output / 'export.stdout.log', contract, output, tools['lean'], fresh=True)
    export = dict(schema='zpoon.concrete-blake.integrity.v1', buildSha256=canonical_hash(record),
                  importsSha256=canonical_hash(record['artifacts']), command=command, observed=observed)
    _save(output / RECORDS[1], export)
    deps['prerequisites'] = [identity(output / name) for name in RECORDS]
