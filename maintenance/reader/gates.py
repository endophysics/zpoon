"""Finite maintenance gates shared by retained readback and report comparison."""
from pathlib import Path
import re

from controls import INFRASTRUCTURE_TARGETS
from measure import obs, q
import receipts
from review_transport import load, require

# report.py checks both catalogs from one trusted NU8 checkout. Pin each
# checkout's gate_assessment('catalog-integrity')['registeredSources'] and
# sorted fully qualified test IDs, not the candidate's count or local HEAD.
CATALOG = {
    'main': ('fb99f34557cc75fbeb3839ebac52a51233c7f821767d2ae262bb1603b1683e6d',
             '63f547fbebd2e15d84e20482613e43b41b48f235a8b1e6f1002e6b8aeeb3b623'),
    'nu8': ('64441d8618b6a86983cc270b3f22556ef9e4067110866b321ec7a798fb284318',
            '456523fd26693e8f8a3799ef74b3bd93002e758b14f2a782669bac7b08895798'),
}


def _linux_sources(src, execution, registered):
    require(execution.get('stage') == 'Linux whole job supervision'
            and re.match(r'^Linux-.*-x86_64-', execution.get('system', '')), 'linux-supervisor: wrong platform or stage')
    inputs = execution.get('inputs')
    paths = {name: src / name for name in (*registered, 'tools/qualification.py',
                                          'tools/observations.py', 'tools/source_identity.py')}
    paths['supervision.py'] = Path(__file__).with_name('supervision.py')
    require(isinstance(inputs, dict) and inputs.keys() == paths.keys(),
            f'linux-supervisor: expected complete source inputs {sorted(paths)}')
    for key, path in paths.items():
        require(path.is_file() and not path.is_symlink() and obs.sha256(path) == inputs[key],
                f'linux-supervisor: source identity mismatch: {key}')


def _mutations(folder, row, selected):
    label = selected.stem
    require(row.get('domain') == 'registered elaborated mutation controls' and row.get('role') == 'formal contract/integrity',
            f'{label}: wrong mutation role')
    if label == 'upgrade_identity_lean_controls':
        receipts.unittest_row(folder, row, selected, 'lean-integrity')
    else:
        require('discovery' not in row and 'testsRun' not in row, f'{label}: not a unittest suite')
        receipts.launch(folder, row, label, [receipts.interpreter(row, label), '-B', str(selected)])
    text = receipts.transcript(folder, label)
    outcomes = re.findall(r'^rejected: (.+?) \(', text, re.M)
    if label == 'upgrade_identity_lean_controls':
        # The missing-projection outcome is witnessed by the mandatory unittest,
        # not a second 'rejected:' line. Five unittests earn two mutation credits.
        outcomes.append('modeled upgrade missing from projection')
    if label == 'lean_integrity_mutations':
        require('passed: alternate private proof (unchanged logical contract)' in text.splitlines(),
                f'{label}: unchanged proof control missing')
    require(outcomes and sorted(outcomes) == row.get('mutations') and len(outcomes) == row['executions'],
            f'{label}: named mutation accounting differs')
    return outcomes


def gate(track, src, folder, workspace):
    name = 'linux-supervisor' if folder.name == 'linux' else folder.name
    receipt = load(folder / 'receipt.json')
    require(receipt.get('gate') == name and receipt.get('status') == 'passed' and receipt.get('failure') is None,
            f'{name}: wrong gate or unsuccessful outcome')
    execution = receipt.get('execution')
    require(isinstance(execution, dict), f'{name}: missing execution metadata')
    assessment = q.gate_assessment(name)
    family, = assessment['registeredFamilies']
    registered = assessment['registeredSources']
    if name == 'linux-supervisor':
        _linux_sources(src, execution, registered)
    else:
        if name == 'catalog-integrity':
            registered = execution.get('registeredSources')
            require(obs.canonical_hash(registered) == CATALOG[track][0], f'{name}: wrong registered source selection')
            assessment['registeredSources'] = registered
        require(all(execution.get(k) == v for k, v in assessment.items())
                and execution.get('observedFamilies') == [family], f'{name}: gate or family association differs')
        argv = receipts.command(execution, name)
        require(len(argv) == 6 and argv == ['tools/qualification.py', '--root', str(workspace), '--output', argv[4], name]
                and Path(argv[4]).parts[-2:] == (track, name), f'{name}: wrong gate command')
        output = Path(argv[4])

    suites = [Path(p) for p in registered if p.startswith('tests/')]
    rows = receipt.get('cases')
    require(isinstance(rows, list) and [r.get('label') for r in rows] == [p.stem for p in suites],
            f'{name}: expected suite schedule {[p.name for p in suites]}')
    identities, artifacts = [], []
    for suite, row in zip(suites, rows, strict=True):
        label = suite.stem
        script = row.get('script')
        receipts.same(src / suite, script, f'{label} script')
        selected = Path(script.get('path', ''))
        if name == 'linux-supervisor':
            # Linux used a separate temporary checkout. Its path is a label only.
            require(selected.is_absolute(), f'{label}: missing Linux source path')
            workspace = selected.parent.parent
            output = workspace / 'result'
        require(selected == workspace / suite and row.get('target') == str(selected), f'{label}: wrong script or target')
        require(type(row.get('executions')) is int and row['executions'] > 0, f'{label}: no executed work')
        if name == 'lean-integrity':
            identities.extend(_mutations(folder, row, selected))
        else:
            require('mutations' not in row and all(row.get(k) == v for k, v in q.unittest_assessment(selected, family).items()),
                    f'{label}: wrong unittest family or role')
            identities.extend(receipts.unittest_row(folder, row, selected, name))
        for call in (row, row.get('discovery')):
            if call is None:
                continue
            for key in ('stdout', 'stderr'):
                stream = call[key]
                require(stream['path'] == str(output / f"{call['label']}.{key}.log"), f'{label}: wrong {key} association')
                artifacts.append(stream)
    if name == 'catalog-integrity':
        require(obs.canonical_hash(sorted(identities)) == CATALOG[track][1], f'{name}: required execution identities differ')
    if name == 'lean-integrity':
        require(sorted(identities) == sorted(q.MUTATION_CONTROLS), f'{name}: missing, duplicate or foreign mutation')
    # The standalone Linux producer records streams on cases only.
    expected = [] if name == 'linux-supervisor' else artifacts
    listed = receipt.get('artifacts')
    require(isinstance(listed, list) and len(listed) == len(expected)
            and {r['path']: r for r in listed} == {r['path']: r for r in expected},
            f'{name}: wrong artifact inventory')
    total = len(identities)
    require(type(receipt.get('executions')) is int and receipt['executions'] == total
            and receipt.get('families') == {family: total}, f'{name}: validated execution or family total differs')
    return total


def infrastructure(track, folder, workspace):
    outcomes = load(folder / 'outcomes.json')
    require(outcomes.keys() == INFRASTRUCTURE_TARGETS.keys(), 'infrastructure: wrong control schedule')
    missing = outcomes['missing-tool']
    lake = missing.get('lake')
    require(missing.get('target') == INFRASTRUCTURE_TARGETS['missing-tool']
            and missing.get('launches') == [] and isinstance(lake, str) and Path(lake).is_absolute()
            and Path(lake).parts[-5:] == (track, 'extra', 'infrastructure', 'missing-tool', 'missing-lake')
            and missing.get('classification') == 'infrastructure-failure-or-timeout'
            and missing.get('detail') == f"[Errno 2] No such file or directory: '{lake}'",
            'missing-tool: expected pre-spawn missing-lake failure')
    origin = Path(lake).parent.parent
    for key in ('pristine', 'unrelated-build'):
        target = INFRASTRUCTURE_TARGETS[key]
        outcome = outcomes[key]
        require(outcome.get('target') == target, f'{key}: wrong control target')
        launches = outcome.get('launches')
        require(isinstance(launches, list) and len(launches) == 1, f'{key}: expected one build launch')
        launch = launches[0]
        label = 'build-' + target
        require(outcome.get('lake') == 'lake' and launch.get('label') == label and launch.get('stdin') is None
                and receipts.command(launch, key) == ['lake', '--no-cache', '--fail-fast', '--no-ansi', 'build', target],
                f'{key}: wrong build command or target')
        if key == 'pristine':
            receipts.success(launch, key)
        else:
            require(type(launch.get('exitCode')) is int and launch['exitCode'] == 1 and launch.get('timedOut') is False
                    and launch.get('resourceExceeded') is None and launch.get('failure') is None,
                    f'{key}: expected non-timeout build failure (exit 1)')
        for channel in ('stdout', 'stderr'):
            path = folder / key / f'{label}.{channel}.log'
            receipts.stream(path, launch.get(channel), f'{key} {channel}')
            require(launch[channel]['path'] == str(origin / key / path.name), f'{key}: wrong {channel} association')
        stdout = (folder / key / f'{label}.stdout.log').read_text()
        stderr = (folder / key / f'{label}.stderr.log').read_text()
        if key == 'pristine':
            require(outcome.get('classification') == 'pristine success' and outcome.get('detail') is None
                    and re.fullmatch(r'Build completed successfully \([1-9]\d* jobs?\)\.\n?', stdout) and not stderr,
                    'pristine: missing useful build success')
        else:
            module = target.removeprefix('+')
            absent = workspace / 'lean' / Path(*module.split('.')).with_suffix('.lean')
            running, _, diagnostic = stdout.partition('\n')
            require(outcome.get('classification') == 'unreached-target'
                    and outcome.get('detail') == f"{label}: process exited 1; see {launch['stderr']['path']}"
                    and stderr.strip() == 'error: build failed'
                    and running.endswith('Running ' + module)
                    and diagnostic.splitlines() == ['error: no such file or directory (error code: 2)',
                        f'  file: {absent}', 'Some required targets logged failures:', f'- {module}'],
                    'unrelated-build: missing absent-target diagnostic')


def common(track, src, checks, workspace):
    totals = {name: gate(track, src, checks / name, workspace)
              for name in ('catalog-integrity', 'lean-integrity', 'linux')}
    totals['extra'] = receipts.extra(track, src, checks / 'extra')
    infrastructure(track, checks / 'extra/infrastructure', workspace)
    return totals
