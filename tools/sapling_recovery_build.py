"""Receipt-bearing Sapling baseline, shared by standalone and suite capture.

Lake rehashes the import DAG. The two private audits and public consumer are
also elaborated directly; no downstream cache is on the search path. Cold
review checks builder observations, not the compiler or execution itself.
"""
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import tempfile
import tomllib

import branch_sessions as branch
from concrete_blake_build import BIN, ETHLIB, LIB, TOOLS, environment
from historical_mutation import lean_inventory
from historical_v5_bytes import _strict_equal as equal
import integrity
from lean_artifacts import module_files
from lean_header import private_imports
import module_audits
from observations import canonical_hash, identity, source_closure
from qualification import run_process
from review_transport import archive_files, digest, load, require, unique
import sapling_recovery_native as native

ACTORS = (branch.TARGET, 'mixed_block_commitments_probe', 'historical_worker')
BACKENDS = ('sha256-batch', 'blake2b256-batch')
AUDITS = ('Tests.SaplingRecovery', 'Tests.ConcreteBlakeRuntime')
CONSUMER = 'SaplingRecoveryExample.firstPayment'
# IntegrityExport's canonical kernel expression for the reviewed public statement.
CONSUMER_TYPE = '1e55167b5a1ea1517686e2059505573be161e605429fe331b431095fe57dc015'
PURE = 'Zcash.Pools.Sapling.Recovery.'
HIST = 'Zcash.Validation.Historical.SaplingRecovery.'
BRANCH = 'Zcash.Chain.Historical.Branch.'
THEOREMS = (CONSUMER, *(PURE + n for n in ('run_sound', 'related_complete', 'run_iff_related',
            'related_deterministic', 'related_encoding')), *(HIST + n for n in ('accepted', 'AcceptedBundle.outputAt',
            'AcceptedBundle.fundingAt', 'Installed.nativeAt', 'refusal_retains', 'absent', 'legacy')),
            *(BRANCH + n for n in ('BranchHistory.saplingRecovery', 'switch_saplingRecovery', 'retry_saplingRecovery')))
PREMISES = (*(PURE + n for n in ('Related', 'Primitives', 'Truthful', 'Meaning')),
            *(HIST + n for n in ('Truthful', 'Entry', 'AcceptedBundle', 'Installed', 'Remaining')),
            'Zcash.Validation.Historical.UtxoProvenance.MixedStepObservation',
            'Zcash.Validation.Historical.UtxoProvenance.MixedExecutionHistory',
            *(BRANCH + n for n in ('Observed', 'BranchHistory', 'Certified', 'Refines')))
STATEMENTS = ('module\nimport SaplingRecovery\nset_option pp.fullNames true\n' +
              ''.join(f'#check @{n}\n#print axioms {n}\n' for n in THEOREMS) +
              ''.join(f'#print {n}\n' for n in PREMISES))


def programs(root):
    return (*branch.executables(root), *(root / BIN / name for name in ACTORS[1:]))


def _inputs(root):
    # The enclosing source_closure also covers Rust, scripts and actual Zebra bytes.
    return {'lean/' + name: value for name, value in lean_inventory(root / 'lean').items()} | {
        name: digest(root / name) for name in ('examples/downstream/SaplingRecovery.lean', 'Cargo.toml',
        'Cargo.lock', 'crates/zebra-oracle/Cargo.toml', native.MANIFEST, 'crates/offline-native/Cargo.lock',
        'rust-toolchain.toml', '.cargo/config.toml', 'toolchains.lock.toml', 'requirements/ethlib-pin.json',
        'requirements/current-contract.json')}


def _modules(root):
    config = tomllib.loads((root / 'lean/lakefile.toml').read_text())
    roots = {item['name']: item['root'] for item in config['lean_exe']}
    imports = private_imports(root / 'lean', [*AUDITS, 'Zcash.Meta.CompilerLowering', *(roots[k] for k in ACTORS)])
    return [line.removeprefix('import all ') for line in imports]


def _artifacts(root, work, origin, *, issue=False):
    """Derive membership from trusted imports, not a producer-supplied list."""
    files = {}
    def bind(path):
        dest = work / 'artifacts' / path
        if issue:
            require(not (root / path).is_symlink(), 'indirect Lake artifact')
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / path, dest)
        files[path.as_posix()] = digest(dest)
        return dest

    for module in _modules(root):
        leaf = module.startswith('EthLib.')
        obj = (ETHLIB if leaf else LIB) / (module.replace('.', '/') + '.olean')
        package = origin / ('lean/ethlib' if leaf else 'lean')
        meta = load(bind(obj.with_suffix('.trace')))
        inputs = dict(meta['inputs'])
        require(meta['synthetic'] is False and meta['outputs']['m'] is True and meta['depHash'] and
                'Module.name: ' + module in inputs and
                str(package / (module.replace('.', '/') + '.lean')) in inputs,
                'unbound Lake module: ' + module)
        for path in module_files(obj).values():
            bind(path)
    for actor in ACTORS:
        trace = load(bind(BIN / (actor + '.trace')))
        require(trace['synthetic'] is False and trace['depHash'] and trace['inputs'] and trace['outputs'] and
                any(' -o ' + str(origin / BIN / actor) + ' @' in msg['message'] for msg in trace['log']),
                'missing Lake link trace: ' + actor)
        bind(BIN / (actor + '.rsp'))
    require(archive_files(work / 'artifacts') == set(files), 'foreign baseline import')
    return files


def _steps(root, work, tools, cargo):
    lean = tools['lean']['path']
    lake = tools['lake']['path']
    env = environment(tools, root, imports=False)
    imports = env | {'LEAN_PATH': os.pathsep.join(map(str, (root / LIB, root / ETHLIB)))}
    public = env | {'LEAN_PATH': os.pathsep.join((str(work / 'public'), imports['LEAN_PATH']))}
    yield 'compiler', root / 'lean', [lean, '--version'], env, 30
    yield 'lake', root / 'lean', [lake, '--version'], env, 30
    yield 'baseline', root / 'lean', [lake, '--no-cache', '--rehash', '--fail-fast', '--no-ansi',
                                      'build', *ACTORS, *('+' + m for m in AUDITS)], env, 1800
    for audit in AUDITS:
        yield audit, root / 'lean', [lean, '--root=.', audit.replace('.', '/') + '.lean'], imports, 300
    yield 'downstream', root / 'examples/downstream', [lean, '--root=.', '-o',
        str(work / 'public/SaplingRecovery.olean'), 'SaplingRecovery.lean'], imports, 300
    yield 'public', work, [lean, '--root=.', 'Statements.lean'], public, 300
    yield 'export', root / 'lean', [lean, '--run', 'Zcash/Meta/IntegrityExport.lean', '--',
        '--module', 'SaplingRecovery', '--owned-prefix', 'SaplingRecovery'], public, 300
    build = [cargo, 'build', '--offline', '--locked', '--release', '--message-format=json']
    yield 'backends', root, [*build, '-p', 'zebra-oracle', '--bin', BACKENDS[0], '--bin', BACKENDS[1]], None, 1800
    yield 'native', root, [*build, '--manifest-path', str(root / native.MANIFEST), '--bin', native.TARGET], None, 1800


def _launches(work, deps, record):
    root, original = Path(deps['root']), Path(deps['output']) / 'baseline'
    expected = []
    for label, cwd, command, env, timeout in _steps(root, original, record['tools'], record['cargo']):
        row = dict(label=label, command=command, cwd=str(cwd), env=env, exitCode=0, timedOut=False, timeoutSeconds=timeout)
        for stream in ('stdout', 'stderr'):
            name = f'{label}.{stream}.log'
            row[stream] = identity(work / name) | {'path': str(original / name)}
        expected.append(row)
    require(any(row['label'] == 'downstream' for row in record['commands']), 'missing downstream elaboration')
    equal(record['commands'], expected, 'baseline build launches')


def _consumer(work):
    require((work / 'Statements.lean').read_text() == STATEMENTS, 'wrong theorem request')
    statements = (work / 'public.stdout.log').read_text()
    require(all(n in statements for n in (*THEOREMS, *PREMISES)), 'missing principal statement or history premise')
    exported = load(work / 'export.stdout.log')
    row = integrity._export_declarations(exported)[CONSUMER]
    require(exported['requested_modules'] == ['SaplingRecovery'] and not exported['integrity_violations'] and
            row['kind'] == 'thm' and row['exported'] and row['home_module'] == 'SaplingRecovery' and
            set(row['axioms']) <= {'Classical.choice', 'propext', 'Quot.sound'} and
            {HIST + 'accepted', HIST + 'AcceptedBundle.fundingAt'} <= set(row['proof_dependencies']) and
            integrity.digest(row['type']) == CONSUMER_TYPE, 'different public funding theorem')
    group = module_files(work / 'public/SaplingRecovery.olean')
    require(archive_files(work / 'public') == {p.name for p in group.values()}, 'wrong downstream group')
    return dict(name=CONSUMER, typeSha256=CONSUMER_TYPE, artifacts={p.name: digest(p) for p in group.values()})


def _cargo(work, deps, cargo):
    root = Path(deps['root'])
    selected = {Path(p['path']).name: p['path'] for p in deps['programs']}
    for label, targets, manifest in [('backends', BACKENDS, 'crates/zebra-oracle/Cargo.toml'),
                                     ('native', (native.TARGET,), native.MANIFEST)]:
        found, finished = [], []
        with (work / (label + '.stdout.log')).open() as stream:
            for line in stream:
                msg = json.loads(line, object_pairs_hook=unique)
                if msg['reason'] == 'build-finished':
                    finished.append(msg['success'])
                if msg['reason'] != 'compiler-artifact' or not msg.get('executable'):
                    continue
                target = msg['target']['name']
                require(target in targets and msg['target']['kind'] == ['bin'] and
                        msg['manifest_path'] == str(root / manifest) and msg['profile']['test'] is False and
                        msg['profile']['opt_level'] == '3' and msg['executable'] == selected[target],
                        'incorrect cargo build target: ' + target)
                found.append(target)
        require(sorted(found) == sorted(targets) and finished == [True], 'missing successful cargo build: ' + label)
    test = load(work.parent / 'native-test' / (native.TARGET + '.tested.json'))
    require(test['buildCommand'][0] == cargo, 'different native test toolchain')


def _bind(record, deps, inputs):
    require(record and record.get('schema') == 1, 'missing baseline build')
    equal(record['inputs'], inputs, 'stale build source')
    for key in ('sourceSha256', 'contractDigest', 'checkout', 'toolchains'):
        equal(record[key], deps[key], 'different baseline ' + key)
    require(record['tools']['lean'] == deps['lean'] and set(record['tools']) == set(TOOLS), 'different compiler')
    require(deps.get('nativeTest') and record['nativeTest'] == deps['nativeTest'], 'missing or foreign native test')
    equal(record['programs'], deps['programs'], 'unbound executable')
    require(canonical_hash(record) == deps['buildSha256'], 'different baseline build receipt')


def _challenges(root, work, deps, record, inputs):
    """Run identical data-only refusals on capture and cold review."""
    refused = {}
    def reject(name, reason, action):
        try:
            action()
        except ValueError as exc:
            require(reason in str(exc), f'{name}: unexpected failure: {exc}')
            refused[name] = {'reason': str(exc)}
        else:
            raise ValueError('accepted invalid baseline: ' + name)

    with tempfile.TemporaryDirectory() as temp:
        for label, name in [('stale-audit', 'lean/Tests/SaplingRecovery.lean'),
                            ('stale-import', 'lean/Zcash/Pools/Sapling/Recovery/Exec.lean')]:
            # Inert edits isolate freshness from ordinary actor behavior.
            changed = Path(temp) / Path(name).name
            changed.write_bytes((root / name).read_bytes() + b'\n-- provenance control\n')
            candidate = inputs | {name: digest(changed)}
            reject(label, 'stale build source.' + name, lambda: _bind(record, deps, candidate))
            refused[label].update(source=name, before=inputs[name], after=candidate[name])
    for label, i, donor in [('foreign-probe', 4, 0), ('foreign-native', 3, 2)]:
        foreign = deps['programs'].copy()
        foreign[i] = foreign[donor] | {'path': foreign[i]['path']}
        reject(label, f'unbound executable[{i}]', lambda: _bind(record, deps | {'programs': foreign}, inputs))
    reject('omit-build', 'missing baseline build', lambda: _bind(None, deps, inputs))
    reject('wrong-contract', 'different baseline contractDigest',
           lambda: _bind(record, deps | {'contractDigest': '0' * 64}, inputs))
    reject('stale-build', 'different baseline build receipt',
           lambda: _bind(record, deps | {'buildSha256': '0' * 64}, inputs))
    reject('omit-native-test', 'missing or foreign native test', lambda: _bind(record, deps | {'nativeTest': None}, inputs))
    incomplete = [r for r in record['commands'] if r['label'] != 'downstream']
    reject('omit-downstream', 'missing downstream elaboration', lambda: _launches(work, deps, record | {'commands': incomplete}))
    return refused


def _check_tools(root, deps, work, record):
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())
    versions = deps['toolchains']
    require(versions['pin']['sha256'] == digest(root / 'toolchains.lock.toml') and
            pin['project']['rust_commit'] in versions['rustc'] and
            versions['cargo'].startswith('cargo ' + pin['project']['rust'] + ' ') and
            pin['lean']['source_commit'] in versions['lean'] and
            (work / 'compiler.stdout.log').read_text().strip() == versions['lean'] and
            pin['lean']['release'][1:] in (work / 'lake.stdout.log').read_text(), 'different build toolchain')
    target = record['target']
    require(target['host'] and target['machine'] and 'host: ' + target['rust'] in versions['rustc'].splitlines()
            and target['lean'] in versions['lean'], 'missing baseline target')
    require('CONCRETE_BLAKE_RUNTIME checked Zcash bodies: no unreviewed runtime substitution or sorry'
            in (work / 'Tests.ConcreteBlakeRuntime.stdout.log').read_text(), 'missing runtime audit')


def issue(root, output, deps, lake):
    work = output / 'baseline'
    (work / 'public').mkdir(parents=True)
    (work / 'Statements.lean').write_text(STATEMENTS)
    module_audits.check(root)
    prefix = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'], cwd=root / 'lean', text=True).strip()
    tools = {name: identity(Path(prefix) / 'bin' / name, executable=True) for name in TOOLS}
    cargo = os.environ.get('ZPOON_CARGO', 'cargo')
    versions = deps['toolchains']
    target = dict(host=platform.system(), machine=platform.machine(),
                  rust=re.search(r'^host: (.+)$', versions['rustc'], re.M)[1], lean=versions['lean'].split(', ')[1])
    inputs = _inputs(root)
    rows = []
    for label, cwd, command, env, timeout in _steps(root, work, tools, cargo):
        run_process(cwd, work, label, command, rows, timeout=timeout, env=env, read_transcript=False)
        rows[-1].update(cwd=str(cwd), env=env)
    deps.update(lean=tools['lean'], programs=[identity(p, executable=True) for p in programs(root)],
                nativeTest=native.issue(root, output))
    record = {k: deps[k] for k in ('checkout', 'sourceSha256', 'contractDigest', 'toolchains', 'programs', 'nativeTest')}
    record.update(schema=1, inputs=inputs, commands=rows, tools=tools, cargo=cargo, target=target,
                  artifacts=_artifacts(root, work, root, issue=True), consumer=_consumer(work))
    require(source_closure(root) == deps['sourceSha256'], 'sources changed during recovery build')
    deps['buildSha256'] = canonical_hash(record)
    (work / 'build.json').write_bytes(branch.encode(record))
    (work / 'challenges.json').write_bytes(branch.encode(_challenges(root, work, deps, record, inputs)))


def check(root, output, deps):
    work = output / 'baseline'
    module_audits.check(root)
    record = load(work / 'build.json') if (work / 'build.json').is_file() else None
    inputs = _inputs(root)
    _bind(record, deps, inputs)
    _launches(work, deps, record)
    _check_tools(root, deps, work, record)
    _cargo(work, deps, record['cargo'])
    equal(record['consumer'], _consumer(work), 'unbound downstream interface')
    equal(record['artifacts'], _artifacts(root, work, Path(deps['root'])), 'unbound private imports')
    refused = _challenges(root, work, deps, record, inputs)
    equal(load(work / 'challenges.json'), refused, 'wrong baseline challenges')
    return list(refused)
