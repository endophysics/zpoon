"""Fresh, isolated proof closure and detached verification for V7 shielded state."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import tempfile

import integrity
from lean_artifacts import module_files
from mutation_module_closure import Closure
from observations import sha256
from v7_digest_json import encoded, equal, load
from v7_module_units import add_import
from zpoon import selected_modules
from v7_legacy_proofs import _require, _selection, _command, _execute
from v7_legacy_proofs import _validate_export as _validate_selected_export
from v7_legacy_proofs import _sentinel_diagnostic as _check_sentinel_diagnostic

AUDIT = 'Tests.V7StateDependencies'
PROBE = 'Zcash.Runtime.WireV7.StateProbe'
EXPORTER = 'Zcash.Meta.IntegrityExport'
OWNER = 'Zcash.Experimental.NU8.ShieldedState.Proofs'
EXAMPLE = 'examples/downstream/V7State.lean'
SENTINEL = 'v7StateFreshnessSentinelMissing'


def _modules(root):
    # Lean can emit the same equation theorem in several modules. Its owner
    # and body exposure depend on import order. Use the contract's library
    # order, then load the state probe and its dependency audit.
    library, _ = selected_modules(root)
    return [*library, *([] if PROBE in library else [PROBE]), AUDIT]


def _export_args(root):
    return ['--', *(arg for module in _modules(root) for arg in ('--module', module)),
            '--owned-prefix', 'Zcash']


def _validate_export(root, contract, export):
    claims = _validate_selected_export(root, contract, export, _modules(root),
                                       'rule:transaction:experimental-v7-shielded-state')
    audited = load(root / 'fixtures/v7-shielded-state/audit.json')['audited']
    state_claims = [name for name in audited
                    if name.startswith('Zcash.Experimental.NU8.ShieldedState.')]
    _require(len(state_claims) == len(set(state_claims)) and set(state_claims) == set(claims),
             'registered state claims do not match audited claims')
    entry = integrity._export_declarations(export).get('main')
    _require(entry is not None and entry['home_module'] == PROBE and
             PROBE + '.run' in entry['dependencies']['body'],
             'state executable main does not call the audited probe')
    return claims


def _audit_expected(root):
    controls = load(root / 'fixtures/v7-shielded-state/audit.json')
    lines = [*('v7-shielded-state: audited ' + name for name in controls['audited']),
             *(f'v7-shielded-state: {name} -> {dep}' for name, deps in controls['dependencies'].items() for dep in deps),
             *('v7-shielded-state: independent ' + name for name in controls['specifications'])]
    return ''.join(line + '\n' for line in lines)


def _sentinel_diagnostic(root, diagnostics):
    return _check_sentinel_diagnostic(root, diagnostics, OWNER, SENTINEL)


def _public_consumer(root):
    # Check every registered theorem through the public façade alone. The
    # dependency audit intentionally imports private bodies, this unit must not.
    controls = load(root / 'fixtures/v7-shielded-state/audit.json')
    names = [name for name in controls['audited'] if name.startswith('Zcash.Experimental.NU8.ShieldedState.')]
    return add_import('module\n\n' + ''.join(f'example := @{name}\n' for name in names),
                      'Zcash.Experimental.NU8')


def _consumer_audit(root):
    # Load private bodies only *after* the unmodified public example has
    # compiled. Reuse the same closure walk and axiom allowlist as the gate.
    helpers, marker, _ = (root / 'lean' / Closure.relative(AUDIT)).read_text().partition('\nrun_cmd do\n')
    _require(marker and '\nimport Lean\n' in helpers, 'missing state audit helpers')
    helpers = helpers.replace('\nimport Lean\n', '\nimport Lean\nimport all V7State\n', 1)
    commands, lines = [], []
    for name, deps in load(root / 'fixtures/v7-shielded-state/audit.json')['consumers'].items():
        target = 'Downstream.V7State.' + name
        requires = [d if d.startswith('Downstream.') else 'Zcash.Experimental.NU8.' + d for d in deps]
        names = ', '.join('`' + d for d in requires)
        line = target + ' -> ' + ', '.join(requires)
        commands.extend([f'  requireClosure env `{target} [{names}]', f'  auditAxioms `{target}',
                         f'  IO.println "{line}"'])
        lines.append(line)
    _require(lines, 'missing downstream state consumers')
    return (helpers + marker + '  let env ← getEnv\n' + '\n'.join(commands) +
            '\n\nend Tests.V7StateDependencies\n', '\n'.join(lines) + '\n')


def _positive(closure, directory, expected, root, output):
    audit = _execute(closure, directory, expected,
                     _command(closure, directory, directory / Closure.relative(AUDIT)))
    example_dir = directory.parent / 'consumer'
    if example_dir.exists():
        shutil.rmtree(example_dir)
    example_dir.mkdir()
    example = example_dir / 'V7State.lean'
    shutil.copyfile(root / EXAMPLE, example)
    consumer = _execute(closure, directory, expected,
                        _command(closure, example_dir, example, '-o', str(example.with_suffix('.olean'))))
    public = example_dir / 'Public.lean'
    public.write_text(_public_consumer(root))
    result = _execute(closure, directory, expected, _command(closure, example_dir, public))
    _require(result.returncode == 0 and not result.stdout and not result.stderr,
             'public state consumer failed: ' + (result.stderr + result.stdout).decode())
    _require(audit.returncode == consumer.returncode == 0 and not audit.stderr and not consumer.stderr
             and audit.stdout.decode() == _audit_expected(root) and not consumer.stdout,
             'proof audit or downstream consumer failed: ' +
             (audit.stderr + consumer.stderr + consumer.stdout + audit.stdout[-640:]).decode())
    if output is not None:
        source, wanted = _consumer_audit(root)
        path = example_dir / 'ConsumerAudit.lean'
        path.write_text(source)
        closure.check(directory, expected)
        checked = subprocess.run(_command(closure, example_dir, path), cwd=closure.root,
                                 env={**closure.env, 'LEAN_PATH': os.pathsep.join(map(str, (example_dir, directory)))},
                                 capture_output=True, timeout=300)
        closure.check(directory, expected)
        _require(checked.returncode == 0 and not checked.stderr and checked.stdout.decode() == wanted,
                 'downstream dependency audit failed: ' + (checked.stderr + checked.stdout).decode()[-1800:])
        (output / 'consumer-audit.stdout').write_bytes(checked.stdout)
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
            'consumerAudit': {'source': _consumer_audit(root)[0],
                              'argv': ['<selected-lean>', '-R', '<consumer-root>', '<consumer-root>/ConsumerAudit.lean'],
                              'stdoutSha256': sha256(output / 'consumer-audit.stdout'), 'exit': 0, 'stderr': ''},
            'publicConsumer': {'source': _public_consumer(root),
                               'argv': ['<selected-lean>', '-R', '<consumer-root>', '<consumer-root>/Public.lean'],
                               'exit': 0, 'stdout': '', 'stderr': ''},
            'auditSourceSha256': sha256(root / 'lean' / Closure.relative(AUDIT)),
            'controlsSourceSha256': sha256(root / 'fixtures/v7-shielded-state/audit.json'),
            'exporterSourceSha256': sha256(root / 'lean' / Closure.relative(EXPORTER)),
            'consumerArtifacts': {role: sha256(output / 'consumer' / path)
                                  for role, path in module_files(Path('V7State.olean')).items()},
            'consumerBuild': ['<selected-lean>', '-R', '<consumer-root>', '-o',
                              '<consumer-root>/V7State.olean', '<consumer-root>/V7State.lean'],
            'audit': ['<selected-lean>', '-R', '<artifact-root>', '<artifact-root>/' + Closure.relative(AUDIT)],
            'export': ['<selected-lean>', '-R', '<artifact-root>', '--run',
                       '<artifact-root>/' + Closure.relative(EXPORTER), *_export_args(root)],
            'modulesSha256': sha256(output / 'modules/inventory.json'),
            'environmentSha256': sha256(output / 'environment.json'),
            'controlsSha256': sha256(output / 'controls.json')}


def run(root, output, tools, contract_digest):
    root, output = Path(root).resolve(), Path(output).absolute()
    _selection(root, contract_digest)
    output.mkdir(mode=0o700, parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='v7-state-proofs-') as tmp:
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
        for path in module_files(Path('V7State.olean')).values():
            shutil.copyfile(temp / 'consumer' / path, consumer / path)
    receipt = _receipt(root, output, tools, contract_digest)
    (output / 'receipt.json').write_bytes(encoded(receipt))
    return verify(root, output, tools, contract_digest)


def verify(root, output, tools, contract_digest):
    root, output = Path(root).resolve(), Path(output).absolute()
    contract = _selection(root, contract_digest)
    _require(output.is_dir() and not output.is_symlink() and {p.name for p in output.iterdir()} ==
             {'audit.stdout', 'audit.stderr', 'example.stdout', 'example.stderr',
              'consumer-audit.stdout', 'environment.json', 'controls.json', 'modules', 'consumer', 'receipt.json'}, 'wrong proof evidence inventory')
    consumer = output / 'consumer'
    _require(consumer.is_dir() and not consumer.is_symlink() and
             {p.name for p in consumer.iterdir()} ==
             {p.name for p in module_files(Path('V7State.olean')).values()},
             'wrong downstream artifact inventory')
    for path in consumer.iterdir():
        _require(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
                 'indirect downstream artifact')
    for name in ('audit.stdout', 'audit.stderr', 'example.stdout', 'example.stderr',
                 'consumer-audit.stdout', 'environment.json', 'controls.json', 'receipt.json'):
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
             (output / 'consumer-audit.stdout').read_text() == _consumer_audit(root)[1] and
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
