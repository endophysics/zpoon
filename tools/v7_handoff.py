"""Build and validate the opt-in V7 stages in the ordinary qualification receipt."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

from observations import identity, source_closure

PROBE = Path('lean/.lake/build/bin/v7_envelope_probe')
SHIELDED = Path('lean/.lake/build/bin/v7_shielded_probe')
SHIELDED_EXAMPLE = Path('examples/downstream/.lake/build/lib/lean/V7Shielded.olean')
TRANSPARENT = Path('lean/.lake/build/bin/v7_transparent_probe')
TRANSPARENT_EXAMPLE = Path('examples/downstream/.lake/build/lib/lean/V7Transparent.olean')
ZIP273 = 'ed110d49d8d5f9a2a58610331d770c3a435a9ca077e7c3c090aa6731d1367582'
PROOF = Path('lean/.lake/build/lib/lean/Zcash/Experimental/NU8.olean')
DOWNSTREAM = Path('examples/downstream/.lake/build/lib/lean/V7Envelope.olean')
AUDIT = 'v7-integrity.json'


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def lake_command():
    # Keep the launcher's basename: elan dispatches via argv[0].
    selected = os.environ.get('ZPOON_LAKE', 'lake')
    launcher = shutil.which(selected)
    if not launcher:
        raise ValueError(f'Lake not found: {selected}')
    return os.path.abspath(launcher)


def tool_selection(package, lake, pin):
    def query(*args):
        proc = subprocess.run([lake, *args], cwd=package, capture_output=True, text=True)
        require(proc.returncode == 0, f'cannot identify toolchain in {package}: {proc.stderr}')
        return proc.stdout.strip()

    require((package / 'lean-toolchain').read_text().strip() == pin['toolchain'],
            f'toolchain pin mismatch in {package}')
    # Resolve the installed executables inside Lake, not just the host shim.
    paths = json.loads(query('env', sys.executable, '-B', '-c',
                             'import json,shutil; print(json.dumps([shutil.which("lean"),shutil.which("lake")]))'))
    compiler, driver = (identity(Path(path), executable=True) for path in paths)
    lean_version = query('env', 'lean', '--version')
    lake_version = query('--version')
    release = pin['release'].removeprefix('v')
    require(lean_version.startswith(f'Lean (version {release},') and pin['source_commit'] in lean_version
            and f'Lean version {release})' in lake_version and lake_version == query('env', 'lake', '--version'),
            f'actual compiler or Lake disagrees with toolchain pin in {package}')
    return {'lean': compiler, 'lake': driver, 'leanVersion': lean_version, 'lakeVersion': lake_version}


def context(root):
    lake = lake_command()
    pin = tomllib.loads((root / 'toolchains.lock.toml').read_text())['lean']
    tools = tool_selection(root / 'lean', lake, pin)
    require(tool_selection(root / 'examples/downstream', lake, pin) == tools,
            'downstream toolchain differs from proof toolchain')
    atlas = root / 'atlas/source'
    pq = identity(atlas / 'zcash-zips-source/zips/zip-0273.md')
    manifest = json.loads((atlas / 'source-manifest.json').read_bytes())
    require(pq['sha256'] == ZIP273 and [row['sha256'] for row in manifest['files']
            if row['path'] == 'zips/zip-0273.md'] == [ZIP273], 'wrong ZIP 273 revision')
    # Lake env resolves the local downstream manifest before sealing a fresh tree.
    return {'sourceSha256': source_closure(root), 'toolchain': {
                **tools, 'command': lake, 'launcher': identity(Path(lake), executable=True),
                'selection': pin['toolchain'], 'pin': identity(root / 'toolchains.lock.toml')},
            'contract': identity(root / 'requirements/current-contract.json'),
            'auditTool': identity(root / 'tools/v7_integrity.py'),
            'auditRoot': identity(root / 'lean/Zcash/Meta/V7IntegrityAudit.lean'),
            'normative': [identity(root / 'atlas/source' / path) for path in (
                'source.lock.json', 'source-manifest.json', 'zcash-zips-source/zips/zip-0248.rst',
                'zcash-zips-source/protocol/protocol.tex')] + [pq]}


def commands(root, output, lake, digest):
    return {
        'v7-build': (root / 'lean', [lake, 'build', 'Zcash.Experimental.NU8', 'v7_envelope_probe',
                                    'v7_shielded_probe', 'v7_transparent_probe', 'Tests.HistoricalSourceDomain',
                                    'Zcash.Validation.Historical.MixedBlockProjectionExec']),
        'v7-downstream': (root / 'examples/downstream', [lake, 'build', 'V7Envelope', 'V7Shielded', 'V7Transparent']),
        'v7-audit': (root, [sys.executable, '-B', 'tools/v7_integrity.py', '--output', str(output / AUDIT)]),
        'v7-contract': (root, [sys.executable, '-B', 'tools/zpoon.py', '--expected-contract-digest', digest, 'check']),
    }


def build(root, output, cases, artifacts, sealed, digest, probe):
    from qualification import run_process
    lake = sealed['toolchain']['command']
    require(probe.absolute() == root / PROBE and not probe.is_symlink(), 'expected the Lake V7 probe target')
    stages = []
    for label, (cwd, argv) in commands(root, output, lake, digest).items():
        run_process(cwd, output, label, argv, cases, env={**os.environ, 'ZPOON_LAKE': lake})
        stage = cases[-1]
        stage['cwd'] = str(cwd)
        if label == 'v7-build':
            stage['probe'] = identity(probe, executable=True)
            stage['proof'] = identity(root / PROOF)
            stage['shieldedProbe'] = identity(root / SHIELDED, executable=True)
            stage['transparentProbe'] = identity(root / TRANSPARENT, executable=True)
            artifacts.extend([stage['probe'], stage['proof'], stage['shieldedProbe'], stage['transparentProbe']])
        elif label == 'v7-downstream':
            stage['example'] = identity(root / DOWNSTREAM)
            stage['shieldedExample'] = identity(root / SHIELDED_EXAMPLE)
            stage['transparentExample'] = identity(root / TRANSPARENT_EXAMPLE)
            artifacts.extend([stage['example'], stage['shieldedExample'], stage['transparentExample']])
        elif label == 'v7-audit':
            stage['audit'] = identity(output / AUDIT)
            artifacts.append(stage['audit'])
        stages.append(stage)
    return {'context': sealed, 'contractDigest': digest, 'stages': stages}


def verify(root, output, handoff, current, audit, probe):
    """Consume actual stage records and artifacts, not just an audit success flag."""
    import v7_integrity
    sealed = handoff['context']
    require(current['toolchain'] == sealed['toolchain'], 'actual toolchain changed')
    require(current == sealed, 'source closure or contract changed')
    lake = sealed['toolchain']['command']
    digest = handoff['contractDigest']
    expected = commands(root, output, lake, digest)
    records = handoff['stages']
    require([s['label'] for s in records] == list(expected), 'missing or unexpected qualification stage')
    for row in records:
        label = row['label']
        cwd, argv = expected[label]
        require(row['cwd'] == str(cwd) and row['command'] == argv and row['exitCode'] == 0
                and not row.get('timedOut'), f'{label}: wrong or failed invocation')
        for stream in ('stdout', 'stderr'):
            require(row[stream] == identity(output / f'{label}.{stream}.log'), f'{label}: changed {stream}')
    built, downstream, audited, contract = records
    require(built.get('probe') == probe == identity(root / PROBE, executable=True),
            'probe does not match build record')
    require(built.get('proof') == identity(root / PROOF), 'experimental proof output changed')
    require(downstream.get('example') == identity(root / DOWNSTREAM), 'downstream output changed')
    require(built.get('shieldedProbe') == identity(root / SHIELDED, executable=True), 'shielded probe changed')
    require(downstream.get('shieldedExample') == identity(root / SHIELDED_EXAMPLE), 'shielded example changed')
    require(built.get('transparentProbe') == identity(root / TRANSPARENT, executable=True), 'transparent probe changed')
    require(downstream.get('transparentExample') == identity(root / TRANSPARENT_EXAMPLE), 'transparent example changed')
    require(audited.get('audit') == identity(output / AUDIT), 'audit artifact changed')
    require(audit.get('binding') == sealed, 'audit belongs to another source or toolchain')
    v7_integrity.validate_report(audit, root)
    with Path(contract['stdout']['path']).open(encoding='utf-8') as stream:
        require(any(line.strip() == f'integrity contract {digest} (external expectation checked)' for line in stream),
                'missing checked contract result')
