"""Fresh, isolated proof closure and detached verification for V7 legacy."""
from pathlib import Path
import json
import shutil
import subprocess
import tempfile

import integrity
from lean_artifacts import module_files
from mutation_module_closure import Closure
from observations import canonical_hash, sha256
from v7_digest_json import encoded, equal, load
from v7_module_units import add_import
from zpoon import selected_modules

AUDIT = 'Tests.V7LegacyDependencies'
EXPORTER = 'Zcash.Meta.IntegrityExport'
OWNER = 'Zcash.Experimental.NU8.Authorization.LegacyProofs'
EXAMPLE = 'examples/downstream/V7Legacy.lean'
SENTINEL = 'v7LegacyFreshnessSentinelMissing'


def _registered_proof_roots(root, audit, *probes):
    # Preserve the library's order within the audit's actual import cone.
    # This source-built receipt does not provision unrelated package targets.
    library, _ = selected_modules(root)
    cone = Closure(root, [*probes, audit], None)
    owned = [module for module in library if module in cone.graph]
    return [*owned, *(module for module in probes if module not in owned), audit]


def _modules(root):
    return _registered_proof_roots(root, AUDIT)


def _export_args(root):
    return ['--', *(arg for module in _modules(root) for arg in ('--module', module)),
            '--owned-prefix', 'Zcash']


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _selection(root, digest):
    contract = integrity.read_contract(root / 'requirements/current-contract.json')
    _require(contract['digest'] == digest, 'wrong external semantic contract')
    return contract


def _validate_export(root, contract, export, modules=None,
                     rule='rule:transaction:experimental-v7-legacy'):
    integrity._check_source_headers(root / 'lean', export)
    declarations = integrity._export_declarations(export)
    modules = _modules(root) if modules is None else modules
    _require(export['requested_modules'] == modules and export['owned_prefixes'] == ['Zcash'],
             'wrong exported environment selection')
    _require(export['toolchain'] == contract['toolchain'], 'export toolchain mismatch')
    expected_declarations = {row['name_text']: row for row in contract['declarations']}
    actual = {}
    for name, row in declarations.items():
        key = row['home_module'] + '#main' if name == 'main' else name
        actual[key] = {'name_text': key, 'home_module': row['home_module'], 'kind': row['kind'],
                       'visibility': row['visibility'], 'type_digest': integrity.digest(row['type']),
                       'axioms': row['axioms'], 'compiler': row['compiler'],
                       **{k: row[k] for k in ('exported', 'exposed_body', 'meta') if k in row}}
    exported_modules = {row['module'] for row in export['modules']}
    audited = Closure(root, modules, None)
    _require(exported_modules == {name for name in audited.order if name == 'Zcash' or name.startswith('Zcash.')},
             'incomplete exported proof environment')
    expected_in_modules = {k: v for k, v in expected_declarations.items()
                           if v['home_module'] in exported_modules}
    differing = sorted(name for name in actual.keys() | expected_in_modules.keys()
                       if actual.get(name) != expected_in_modules.get(name))
    _require(actual and not differing, 'exported declaration differs from contract: ' + str(differing[:5]))
    expected_definitions = {row['name']: row for row in contract['definitions']}
    normalized = {}
    for name, row in declarations.items():
        key = row['home_module'] + '#main' if name == 'main' else name
        normalized[key] = {**row, 'name_text': key}
    definitions = integrity._semantic_definition_rows(normalized)
    actual_definitions = {row['name']: row for row in definitions}
    differing = sorted(name for name in actual if actual_definitions.get(name) != expected_definitions.get(name))
    _require(not differing, 'exported transitive definition differs from contract: ' + str(differing[:5]))
    claims = [row for row in contract['claims'] if row['rule'] == rule]
    _require(claims, 'missing principal claims')
    for claim in claims:
        row = declarations.get(claim['declaration'])
        _require(row is not None and row['kind'] == 'thm' and row.get('exported') is True
                 and row.get('meta') is False and row['type'] == claim['statement']
                 and row['premises'] == claim['premises']
                 and row['dependencies']['type'] == claim['statement_dependencies']
                 and sorted(row['axioms']) == claim['axioms'], 'principal claim differs from contract')
    permitted = [name for name in contract['runtime_partial_loops'] if name in declarations]
    violations, _ = integrity._export_integrity_violations(export, declarations, {'runtime_partial_loops': permitted})
    _require(not violations, 'unapproved compiler or integrity violation: ' + str(violations[:3]))
    _require(not integrity.primitive_boundary_violations(export, declarations), 'primitive boundary violation')
    expected_modules = {row['module']: row for row in contract['import_graph']}
    _require(all(expected_modules.get(row['module']) == row for row in export['modules']),
             'elaborated import graph differs from contract')
    return {row['declaration']: canonical_hash(row) for row in claims}


def _audit_expected(root):
    controls = load(root / 'fixtures/v7-legacy/controls.json')
    lines = [*('v7-legacy: audited ' + name for name in controls['audited']),
             *(f'v7-legacy: {name} -> {dep}' for name, deps in controls['dependencies'].items() for dep in deps),
             *('v7-legacy: independent ' + name for name in controls['specifications'])]
    return ''.join(line + '\n' for line in lines)


def _command(closure, directory, source, *args):
    return [str(closure.lean), '-R', str(directory), *args, str(source)]


def _sentinel_diagnostic(root, diagnostics, owner=OWNER, sentinel=SENTINEL):
    line = (root / 'lean' / Closure.relative(owner)).read_text().count('\n') + 2
    errors = [d for d in diagnostics if d['severity'] == 'error']
    return (len(errors) == 1 and errors[0]['data'] == 'Unknown identifier `' + sentinel + '`'
            and errors[0]['pos'] == {'column': 7, 'line': line}
            and errors[0]['endPos'] == {'column': 7 + len(sentinel), 'line': line}
            and errors[0]['fileName'] == '<artifact-root>/' + Closure.relative(owner))


def _execute(closure, directory, expected, command, changes=None):
    closure.check(directory, expected, changes)
    proc = subprocess.run(command, cwd=closure.root, env={**closure.env, 'LEAN_PATH': str(directory)},
                          capture_output=True, timeout=300)
    closure.check(directory, expected, changes)
    return proc


def _public_consumer(root):
    # Check every registered theorem through the public façade alone. The
    # dependency audit intentionally imports private bodies, this unit must not.
    controls = load(root / 'fixtures/v7-legacy/controls.json')
    names = [name for name in controls['audited'] if name.startswith('Zcash.Experimental.NU8.Authorization.')]
    return add_import('module\n\n' + ''.join(f'example := @{name}\n' for name in names),
                      'Zcash.Experimental.NU8')


def _positive(closure, directory, expected, root, output):
    audit = _execute(closure, directory, expected,
                     _command(closure, directory, directory / Closure.relative(AUDIT)))
    example_dir = directory.parent / 'consumer'
    if example_dir.exists():
        shutil.rmtree(example_dir)
    example_dir.mkdir()
    example = example_dir / 'V7Legacy.lean'
    shutil.copyfile(root / EXAMPLE, example)
    consumer = _execute(closure, directory, expected,
                        _command(closure, example_dir, example, '-o', str(example.with_suffix('.olean'))))
    public = example_dir / 'Public.lean'
    public.write_text(_public_consumer(root))
    result = _execute(closure, directory, expected, _command(closure, example_dir, public))
    _require(result.returncode == 0 and not result.stdout and not result.stderr,
             'public authorization consumer failed: ' + (result.stderr + result.stdout).decode())
    _require(audit.returncode == consumer.returncode == 0 and not audit.stderr and not consumer.stderr
             and audit.stdout.decode() == _audit_expected(root) and not consumer.stdout,
             'proof audit or downstream consumer failed: ' +
             (audit.stderr + consumer.stderr + consumer.stdout + audit.stdout[-640:]).decode())
    if output is not None:
        for name, data in (('audit.stdout', audit.stdout), ('audit.stderr', audit.stderr),
                           ('example.stdout', consumer.stdout), ('example.stderr', consumer.stderr)):
            (output / name).write_bytes(data)


def _control_record(closure, root, temp):
    directory = closure.directory
    owner = directory / Closure.relative(OWNER)
    original = owner.read_text()
    modified = original + '\n#check ' + SENTINEL + '\n'
    changes = {OWNER: modified}
    affected = closure.affected(changes, closure.order)
    owner.write_text(modified)
    try:
        try:
            closure.check(directory, closure.inventory)
        except ValueError as error:
            _require(str(error) == 'module source substitution: ' + OWNER, 'wrong stale cache failure')
        else:
            raise ValueError('stale proof cache accepted')
    finally:
        owner.write_text(original)
    overlay = temp / 'edited'
    env, expected = closure.overlay(overlay, affected)
    edited = overlay / Closure.relative(OWNER)
    edited.write_text(modified)
    closure.check(overlay, expected, changes)
    command = [str(closure.lean), '-R', str(overlay), '--json', '-o',
               str(edited.with_suffix('.olean')), str(edited)]
    proc = subprocess.run(command, cwd=closure.root, env=env, capture_output=True, timeout=300)
    diagnostics = [json.loads(line.replace(str(overlay), '<artifact-root>'))
                   for line in proc.stdout.decode().splitlines()]
    _require(proc.returncode == 1 and not proc.stderr and _sentinel_diagnostic(root, diagnostics),
             'freshness sentinel failed at an unrelated stage: ' + str(diagnostics[-2:]))
    closure.check(overlay, expected, changes)
    target = directory / module_files(Path(OWNER.replace('.', '/') + '.olean'))['.olean.server']
    before = target.read_bytes()
    failures = []
    for label in ('missing', 'substituted', 'extra'):
        extra = directory / 'Foreign.olean'
        try:
            if label == 'missing':
                target.unlink()
                wanted = 'missing module inventory member: ' + str(target.relative_to(directory))
            elif label == 'substituted':
                target.write_bytes(before + b'\0')
                wanted = 'module artifact substitution'
            else:
                shutil.copyfile(owner.with_suffix('.olean'), extra)
                wanted = 'unexpected module inventory member: Foreign.olean'
            try:
                closure.check(directory, closure.inventory)
            except ValueError as error:
                _require(str(error) == wanted, 'wrong live artifact failure')
                failures.append({'control': label, 'stage': 'live-inventory', 'diagnostic': wanted})
            else:
                raise ValueError('accepted live artifact ' + label)
        finally:
            if label == 'extra':
                extra.unlink()
            else:
                target.write_bytes(before)
        closure.check(directory, closure.inventory)
    _positive(closure, directory, closure.inventory, root, None)
    return {'owner': OWNER, 'edit': '\n#check ' + SENTINEL + '\n',
            'stale': {'stage': 'source-inventory', 'diagnostic': 'module source substitution: ' + OWNER},
            'rebuild': {'modules': affected, 'compiled': [OWNER],
                        'argv': ['<selected-lean>', '-R', '<artifact-root>', '--json', '-o',
                                 '<artifact-root>/<owner>.olean', '<artifact-root>/<owner>.lean'],
                        'exit': proc.returncode, 'diagnostics': diagnostics},
            'artifacts': failures, 'restored': 'audit-and-downstream-passed'}


def _receipt(root, output, tools, contract_digest):
    return {'tools': tools, 'contractDigest': contract_digest,
            'exampleSourceSha256': sha256(root / EXAMPLE),
            'publicConsumer': {'source': _public_consumer(root),
                               'argv': ['<selected-lean>', '-R', '<consumer-root>', '<consumer-root>/Public.lean'],
                               'exit': 0, 'stdout': '', 'stderr': ''},
            'auditSourceSha256': sha256(root / 'lean' / Closure.relative(AUDIT)),
            'controlsSourceSha256': sha256(root / 'fixtures/v7-legacy/controls.json'),
            'exporterSourceSha256': sha256(root / 'lean' / Closure.relative(EXPORTER)),
            'consumerArtifacts': {role: sha256(output / 'consumer' / path)
                                  for role, path in module_files(Path('V7Legacy.olean')).items()},
            'consumerBuild': ['<selected-lean>', '-R', '<consumer-root>', '-o',
                              '<consumer-root>/V7Legacy.olean', '<consumer-root>/V7Legacy.lean'],
            'audit': ['<selected-lean>', '-R', '<artifact-root>', '<artifact-root>/' + Closure.relative(AUDIT)],
            'export': ['<selected-lean>', '-R', '<artifact-root>', '--run',
                       '<artifact-root>/' + Closure.relative(EXPORTER), *_export_args(root)],
            'modulesSha256': sha256(output / 'modules/inventory.json'),
            'environmentSha256': sha256(output / 'environment.json'),
            'controlsSha256': sha256(output / 'controls.json')}


def run(root, output, tools, contract_digest):
    root, output = Path(root).resolve(), Path(output).absolute()
    _selection(root, contract_digest)
    output.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='v7-legacy-proofs-') as tmp:
        temp = Path(tmp).resolve()
        closure = Closure(root, [*_modules(root), EXPORTER], temp / 'closure')
        _require(closure.compiler == tools['lean'] and closure.sysroot == tools['sysroot'], 'selected compiler mismatch')
        _require(OWNER in closure.sources, 'missing principal proof owner')
        _positive(closure, closure.directory, closure.inventory, root, output)
        command = [str(closure.lean), '-R', str(closure.directory), '--run',
                   str(closure.directory / Closure.relative(EXPORTER)), *_export_args(root)]
        # Keep the actual export for the mandatory comparison in verify(),
        # both before the gate issues its receipt and for detached readers.
        closure.check(closure.directory, closure.inventory)
        with (output / 'environment.json').open('xb') as stream:
            proc = subprocess.run(command, cwd=closure.root, env=closure.env, stdout=stream,
                                  stderr=subprocess.PIPE, timeout=600)
        _require(proc.returncode == 0 and not proc.stderr, 'fresh integrity export failed: ' + proc.stderr.decode())
        closure.check(closure.directory, closure.inventory)
        controls = _control_record(closure, root, temp)
        (output / 'controls.json').write_bytes(encoded(controls))
        closure.retain(closure.directory, output / 'modules', closure.order, closure.inventory)
        consumer = output / 'consumer'
        consumer.mkdir()
        for path in module_files(Path('V7Legacy.olean')).values():
            shutil.copyfile(temp / 'consumer' / path, consumer / path)
    receipt = _receipt(root, output, tools, contract_digest)
    (output / 'receipt.json').write_bytes(encoded(receipt))


def verify(root, output, tools, contract_digest):
    root, output = Path(root).resolve(), Path(output).absolute()
    contract = _selection(root, contract_digest)
    _require(output.is_dir() and not output.is_symlink() and {p.name for p in output.iterdir()} ==
             {'audit.stdout', 'audit.stderr', 'example.stdout', 'example.stderr',
              'environment.json', 'controls.json', 'modules', 'consumer', 'receipt.json'}, 'wrong proof evidence inventory')
    consumer = output / 'consumer'
    _require(consumer.is_dir() and not consumer.is_symlink() and
             {p.name for p in consumer.iterdir()} ==
             {p.name for p in module_files(Path('V7Legacy.olean')).values()},
             'wrong downstream artifact inventory')
    for path in consumer.iterdir():
        _require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
                 'indirect downstream artifact')
    for name in ('audit.stdout', 'audit.stderr', 'example.stdout', 'example.stderr',
                 'environment.json', 'controls.json', 'receipt.json'):
        path = output / name
        _require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
                 'indirect proof evidence file: ' + name)
    receipt = _receipt(root, output, tools, contract_digest)
    _require(equal(load(output / 'receipt.json'), receipt), 'wrong proof receipt identity')
    roots = [*_modules(root), EXPORTER]
    closure = Closure(root, roots, None)
    _require(OWNER in closure.sources, 'missing principal proof owner')
    closure.verify_retained(output / 'modules', closure.order, compiler=tools['lean'], sysroot=tools['sysroot'])
    _require((output / 'audit.stdout').read_text() == _audit_expected(root) and
             all(not (output / name).read_bytes() for name in ('audit.stderr', 'example.stdout', 'example.stderr')),
             'wrong audit or downstream observation')
    claims = _validate_export(root, contract, load(output / 'environment.json'))
    controls = load(output / 'controls.json')
    affected = closure.affected({OWNER}, closure.order)
    rebuild = controls.get('rebuild', {})
    diagnostics = rebuild.get('diagnostics', [])
    _require(set(controls) == {'owner', 'edit', 'stale', 'rebuild', 'artifacts', 'restored'}
             and set(rebuild) == {'modules', 'compiled', 'argv', 'exit', 'diagnostics'}
             and controls.get('owner') == OWNER and controls.get('edit') == '\n#check ' + SENTINEL + '\n'
             and controls.get('stale') == {'stage': 'source-inventory', 'diagnostic': 'module source substitution: ' + OWNER}
             and rebuild.get('modules') == affected and rebuild.get('compiled') == [OWNER]
             and rebuild.get('argv') == ['<selected-lean>', '-R', '<artifact-root>', '--json', '-o',
                                         '<artifact-root>/<owner>.olean', '<artifact-root>/<owner>.lean']
             and rebuild.get('exit') == 1 and _sentinel_diagnostic(root, diagnostics)
             and controls.get('artifacts') == [
                 {'control': 'missing', 'stage': 'live-inventory', 'diagnostic':
                  'missing module inventory member: ' + str(module_files(Path(OWNER.replace('.', '/') + '.olean'))['.olean.server'])},
                 {'control': 'substituted', 'stage': 'live-inventory', 'diagnostic': 'module artifact substitution'},
                 {'control': 'extra', 'stage': 'live-inventory', 'diagnostic': 'unexpected module inventory member: Foreign.olean'}]
             and controls.get('restored') == 'audit-and-downstream-passed', 'wrong freshness control evidence')
    return {'contractDigest': contract_digest, 'compiler': tools['lean'], 'sysroot': tools['sysroot'],
            'modulesSha256': receipt['modulesSha256'], 'environmentSha256': receipt['environmentSha256'],
            'controlsSha256': receipt['controlsSha256'], 'receiptSha256': sha256(output / 'receipt.json'),
            'claims': claims, 'exampleSourceSha256': receipt['exampleSourceSha256'], 'roots': roots}
