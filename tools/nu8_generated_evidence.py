"""Identity and retained-only transport for the generated campaign."""
from pathlib import Path
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import tomllib

import modern_build
from nu8_acceptance_exact import exact
import nu8_acceptance_audit as acceptance_audit
import nu8_acceptance_identity as identity
import nu8_generated_blocks as blocks
import nu8_generated_curated as curated
import nu8_generated_matrix as matrix
import nu8_selection_audit as audit
from nu8_selection_capsule import LIMIT, encoded
import nu8_transition as t
from observations import canonical_hash
import review_transport as transport
from review_transport import archive_files, digest, load, require

BASE = 'da3077aa47ad174d29dc2389a5e2de7a7b8f46f4'
ROLES = {**identity.PROGRAMS, 'selection': 'lean/.lake/build/bin/nu8_selection',
         'shielded': 'target-4/release/shielded-native'}
# Keep the normal provider deadlines and features. Build the verifier with
# optimizations rather than extending a deadline under shared load.
PROVIDERS = [*identity.COMMANDS[1:4], identity.CARGO + ['--release', '--manifest-path',
             'crates/shielded-native/Cargo.toml', '--no-default-features']]
LEAN = ('worker', 'controls', 'selection')
REFERENCE = ('metadata.json', 'build.jsonl', 'build.log', 'closure.json')
BUILD = ['lake', 'build', *[Path(ROLES[k]).name for k in LEAN]]
MANIFEST = 'manifest.json'
# Only exact reviewed receipts admit a producer different from the reader.
REVIEWED = {'cc6c587c3a4f17fbd8c98908fda6737201faa12fbbea450e07182bdaf3ebdd19': 'run',
            '66801533f81d24bd0c64e2faaffb997d2fca492354aa33020054c09ab73dd9fb': 'reduce'}
REVIEWED_V2 = {
    '023250e7f3c14dcdb433c0f6717cb61a907f72288e963016ddcc72be53442190': 'run',
    '3ab838db304378ee227db3533659bfbced00b5950e7d790e54fcc6e7a22f569c': 'reduce',
    'fc4b91f71c3f6a2c7c726944750cb69f07549cd3b401d0dfa145f0866b7dcdfb': 'run',
    'cfab0fde506965123600ae56464d84a4d9ac32d73d7a764714c8a43f98a4c67c': 'reduce',
    '4743fd24630884342ebbb156efc985057ead0c8127095fbbed4cb925e9cba783': 'run',
    '8bda10fd24e143823bdfb5d23b93daff41285d13d8802f33e54253b9bda04346': 'reduce',
}
REVIEWED_V2_SOURCE = 'aa36607144df06069bb3ad31eb0dd61a6c30c028fdf347e4619413b4e3139118'
REVIEWED_ORDINARY = {
    '41b703f2cfe7d7814cc28b27ad65f91d356d03694e487358901a9a0595aa198d': 'run',
    'd1c951f5ffa67990a0459ce31789c20de9c85530b75c28ecb57068d037427d86': 'reduce',
    '1718db8671cc2cf6f94ad62e8b99cec3af5f8763d49b8d02822c12cb988cdd99': 'run',
    '906da8fd46b0570830b8cd400ce0550697d7d983a11cc695b706f82d7830606c': 'reduce',
    'f5f6abbd73cf5edfd9fbe5b5f1a3c19380ccaf431843ad03a1581e2fe5eeb9fb': 'run',
    '9466e5e9ce7de8ad19338d7eba4fc18f9dba6f69297283b3e54fb53ad23068ba': 'reduce',
}
ORDINARY_READER = '160e69d31d4af5bbf3e53ae11edacc8c9a94a6e361630d78710faf6516460981'
BRANCH_SOURCE = '4656e7ec965d3193ba9855de1bf19341a55517ecbe20a60617aa915fbcab7a12'
REVIEWED_BRANCHES = {
    'c204ba3311e1b49c5951923102daa7814e1316798b97ede24a626a51e1c2fc6c': ('run', None),
    '17774cb08fcd6360a7a70a91ca85a2b882c6d37254ef35b6e4603c6708a48fdc': ('run', 'shielded'),
    'b3303929d8b5407ac1b80c989c25aab4dba7e9414571385dd92a4c890bb2739d': ('run', 'publication'),
    '93dbdc0518ac09258a686d00e684a6dfb0af58f3df295b5d5e0d0c957e9a0a2d': ('reduce', 'shielded'),
    '9f85f2c31198fcf5f64c3d20e050ee5dc053c471ad90dd15b5d89b51c65d0093': ('reduce', 'publication'),
}
BRANCH_DRIVERS = {'tools/nu8_generated_' + name + '.py' for name in (
    'acceptance', 'reference', 'forks', 'execution', 'campaign', 'challenges', 'reduction', 'evidence')}
PINNED = {**dict.fromkeys(REVIEWED, 'reviewed'), **dict.fromkeys(REVIEWED_V2, 'reviewed-v2'),
          **dict.fromkeys(REVIEWED_ORDINARY, 'reviewed-ordinary'), **dict.fromkeys(REVIEWED_BRANCHES, 'reviewed-branches')}
V2_CHANGES = {'tools/nu8_' + name + '.py' for name in (
    'generated_acceptance', 'generated_reference', 'generated_reduction', 'generated_campaign',
    'generated_evidence', 'conformance', 'acceptance_projection', 'transition_compare',
    'transition_operations', 'transition_reader')}
REVIEWED_SOURCE = '14a39514e8c9d012659c2f506f8464c0aafdb5627168e5a53242e13bd07bcbe7'
READER_CHANGES = {'tools/nu8_' + name + '.py' for name in (
    'acceptance_projection', 'acceptance_reader_controls', 'acceptance_stages', 'conformance', 'generated_acceptance',
    'generated_campaign', 'generated_evidence', 'generated_reduction', 'generated_reference',
    'selection_observations', 'transition_compare', 'transition_deployments', 'transition_operations', 'transition_reader')}


def inventory(folder, *, omit=()):
    return {name: identity.info(folder / name) for name in sorted(archive_files(folder) - set(omit))}


def source():
    sources = identity.source_inventory(t.ROOT)
    for name in (*blocks.ISSUER, 'tests/historical_script_candidates.json', 'requirements/current-contract.json'):
        sources[name] = identity.info(t.ROOT / name)
    for p in (t.ROOT / 'tools').glob('*.json'):
        sources[p.relative_to(t.ROOT).as_posix()] = identity.info(p)
    return sources


def external(inputs):
    # The full signed-off predecessor is deliberately external, never silently
    # substituted by a supplied H599 snapshot or an issuer-selected file list.
    curated._groups(inputs)
    return {'worker': inventory(inputs), 'maintained': identity.source_inventory(inputs.parent / 'maintained', t.BASE)}


class ProducerChanged(RuntimeError):
    """An executable changed mid-capture. Never admit this as an observation."""


def unchanged(actual, expected, label):
    try:
        exact(actual, expected, label)
    except ValueError as error:
        raise ProducerChanged(label) from error


def programs(paths):
    return {name: dict(path=str(path), **identity.info(path)) for name, path in paths.items()}


def build(args, inputs, out):
    modern = args.reference.resolve(strict=True)
    folder = out / 'reference-build'
    folder.mkdir()
    for name in REFERENCE:
        shutil.copyfile(modern / name, folder / name)
    shutil.copytree(args.audits.resolve(strict=True), out / 'audits')
    before = source()
    env = {k: v for k, v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_', 'CARGO_PROFILE_', 'CARGO_TARGET_'))
           and k not in ('CARGO_ENCODED_RUSTFLAGS', 'RUSTFLAGS', 'RUSTC', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER')}
    env['LEAN_NUM_THREADS'] = '3'
    with (out / 'lake.log').open('xb') as log:
        subprocess.run(BUILD, stdout=log, stderr=subprocess.STDOUT, cwd=t.ROOT / 'lean', env=env, check=True)
    exact(acceptance_audit.inventory(acceptance_audit.FULL_MODULES),
          load(out / 'audits/Audits/Full/inventory.json'), 'acceptance private artifact group')
    exact(audit.inventory(t.ROOT), load(out / 'audits/Selection/inventory.json'), 'selector private artifact group')
    vendor = identity.vendor(t.ROOT)
    rust = {k: subprocess.check_output([k, '--version'], cwd=t.ROOT, env=env, text=True).strip()
            for k in ('cargo', 'rustc')}
    logs = []
    for n, command in enumerate(PROVIDERS, 1):
        target = args.providers.resolve() / f'target-{n}'
        path = out / f'provider-{n}.log'
        with path.open('xb') as log:
            subprocess.run(command, cwd=t.ROOT, env=dict(env, CARGO_TARGET_DIR=str(target)), check=True,
                           stdout=log, stderr=subprocess.STDOUT)
        logs.append(identity.info(path))
    paths = {k: ((t.ROOT if k in LEAN else args.providers) / name).resolve(strict=True) for k, name in ROLES.items()}
    paths['zebra'] = modern / 'modern-transition'
    base = matrix.BASE if load(out / 'plan.json')['grammar'] == matrix.REVISION else BASE
    record = {'base': base, 'source': before, 'external': external(inputs), 'programs': programs(paths),
              'architecture': {k: subprocess.check_output(['file', '-b', path], text=True).strip() for k, path in paths.items()},
              'host': platform.platform(), 'python': sys.version, 'argv': sys.argv, 'build': BUILD,
              'lean': subprocess.check_output(['lean', '--version'], cwd=t.ROOT / 'lean', text=True).strip(),
              'lake': identity.info(out / 'lake.log'), 'contract': digest(t.ROOT / 'requirements/current-contract.json'),
              'authority': modern_build.selection(t.ROOT), 'decision': modern_build.DECISION,
              'reference': identity.info(folder / 'closure.json'), 'providers': curated.PINS['Proofs/Build.json'],
              'rust': rust, 'providerCommands': PROVIDERS, 'providerLogs': logs, 'vendor': vendor,
              'jobs': getattr(args, 'jobs', 1)}
    if args.operation == 'reduce':
        record['inputManifest'] = args.digest
    validate(inputs, out, record)
    identity.dump(out / 'producer.json', record)
    return paths, record


def validate(inputs, out, record, *, reviewed=False):
    folder = out / 'reference-build'
    closure = load(folder / 'closure.json')
    modern_build.validate(t.ROOT, folder, closure)
    current = source()
    if reviewed in REVIEWED_BRANCHES:
        # Only the five byte-identical prior capsules can take this path.
        # Current issuances (including failed ones) still require exact source.
        exact(canonical_hash(record['source']), BRANCH_SOURCE, 'reviewed branch producer')
        exact(set(record['source']), set(current), 'reviewed branch source inventory')
        require(all(current[k] == info for k, info in record['source'].items() if k not in BRANCH_DRIVERS),
                'changed non-driver branch source')
    elif reviewed:
        producer = canonical_hash(record['source'])
        require(producer in (REVIEWED_SOURCE, REVIEWED_V2_SOURCE), 'reviewed producer identity')
        # The exact historical manifest and source digest above authenticate
        # the old producer. New reader modules and the test-only factory route
        # are not retroactively part of its build.
        changes = (READER_CHANGES if producer == REVIEWED_SOURCE else V2_CHANGES) | {
            'tools/nu8_generated_recipe.py', 'tools/nu8_generated_controls.py',
            'tools/nu8_acceptance_scripts.py', 'tools/nu8_acceptance_stages.py',
            'crates/shielded-native/src/main.rs', 'crates/shielded-native/src/protocol_fixture.rs'}
        require(all(current.get(k) == info for k, info in record['source'].items() if k not in changes),
                'changed native, contract, profile or fixture sources')
        # grammar.consume also checks every generation source against the original receipt.
    else:
        exact(record['source'], current, 'issuer source')
    base = matrix.BASE if load(out / 'plan.json')['grammar'] == matrix.REVISION else BASE
    exact([record['base'], record['build'], record['authority'], record['decision'],
           record['lake'], record['reference'], record['contract'], record['providers']],
          [base, BUILD, modern_build.selection(t.ROOT), modern_build.DECISION,
           identity.info(out / 'lake.log'), identity.info(folder / 'closure.json'),
           digest(t.ROOT / 'requirements/current-contract.json'), curated.PINS['Proofs/Build.json']], 'issuer source or build')
    require(record['lean'].startswith('Lean (version 4.37.1,') and 'Build completed successfully' in (out / 'lake.log').read_text(),
            'unselected Lean build')
    identity.audit(t.ROOT, out / 'audits', BASE)
    audit.verify(t.ROOT, out / 'audits/Selection')
    ids = record['programs']
    exact(set(ids), set(ROLES) | {'zebra'}, 'program roster')
    exact(ids['zebra']['sha256'], closure['binary'], 'production executable')
    exact(record['vendor'], load(t.ROOT / 'requirements/vendor-zebra.json'), 'historical source identity')
    exact(record['providerCommands'], PROVIDERS, 'current native provider flags')
    exact(record['providerLogs'], [identity.info(out / f'provider-{n}.log') for n in range(1, len(PROVIDERS)+1)],
          'provider build logs')
    locks = tomllib.loads((t.ROOT / 'toolchains.lock.toml').read_text())
    require(locks['lean']['source_commit'] in record['lean'] and
            all(record['rust'][k].startswith(k + ' ' + locks['project']['rust'] + ' ') for k in ('cargo', 'rustc')),
            'current toolchain identity')
    for k, path in ROLES.items():
        require(Path(ids[k]['path']).name == Path(path).name, 'producer role ' + k)
    exact(record['external'], external(inputs), 'external transition inputs')


def seal(out, operation, budget, *, challenge=None, reviewed=None):
    manifest = {'format': 'nu8-generated-v2', 'operation': operation, 'budget': budget,
                'reader': canonical_hash(source()), 'reviewed': reviewed, 'challenge': challenge,
                'files': inventory(out), 'external': canonical_hash(load(out / 'producer.json')['external']),
                'scope': 'retained observations; excludes executables, upstream builds and prior worker/maintained trees'}
    identity.dump(out / MANIFEST, manifest)
    return digest(out / MANIFEST)


def _scope(manifest, pin):
    if pin in REVIEWED:
        exact([manifest['format'], manifest['operation']], ['nu8-generated-v1', REVIEWED[pin]], 'reviewed scope')
        return
    exact(manifest['format'], 'nu8-generated-v2', 'retained format')
    if pin in REVIEWED_V2:
        exact([manifest['operation'], manifest['reader']], [REVIEWED_V2[pin], REVIEWED_V2_SOURCE], 'reviewed v2 scope')
    elif pin in REVIEWED_ORDINARY:
        exact([manifest['operation'], manifest['reader']], [REVIEWED_ORDINARY[pin], ORDINARY_READER], 'ordinary scope')
    elif pin in REVIEWED_BRANCHES:
        operation, challenge = REVIEWED_BRANCHES[pin]
        exact([manifest['operation'], manifest['challenge'], manifest['reader'], manifest['reviewed']],
              [operation, challenge, BRANCH_SOURCE, None], 'reviewed branch scope')
    else:
        exact(manifest['reader'], canonical_hash(source()), 'reader identity')
    require(manifest['challenge'] in (None, 'continuation', 'authorization', *matrix.TARGETS), 'unknown challenge')


def verify(out, expected):
    exact(digest(out / MANIFEST), expected, 'manifest identity')
    manifest = load(out / MANIFEST)
    _scope(manifest, expected)
    current = manifest
    while current['format'] == 'nu8-generated-v2' and current['reviewed'] is not None:
        pin = current['reviewed']
        require(pin in PINNED, 'unknown reviewed evidence')
        directory = PINNED[pin]
        prior = out / directory / MANIFEST
        exact(digest(prior), pin, 'reviewed manifest identity')
        original = load(prior)
        _scope(original, pin)
        exact([current['operation'], current['budget'], current['external'], current['challenge']],
              [original['operation'], original['budget'], original['external'], original.get('challenge')],
              'reviewed scope changed')
        files = dict(current['files'])
        del files['report.json'], files[directory + '/manifest.json']
        files['report.json'] = files.pop(directory + '/report.json')
        exact(files, original['files'], 'reviewed observations changed')
        if pin not in REVIEWED:
            require(current['files']['report.json'] != original['files']['report.json'],
                    'reissued report identity unchanged')
        current = original
    exact(inventory(out, omit=(MANIFEST,)), manifest['files'], 'missing, extra or changed observation')
    exact(canonical_hash(load(out / 'producer.json')['external']), manifest['external'], 'dependency inventory')
    require(manifest['operation'] in ('run', 'reduce') and type(manifest['budget']) is int and
            manifest['budget'] in range(3), 'retained scope')
    return manifest


def pack(out, archive, expected):
    """Only UTF-8 data, no native artifacts even under a misleading extension."""
    require(archive.name.endswith('.tar.xz'), 'review archive must be .tar.xz')
    manifest = verify(out, expected)
    files = {name: out / name for name in manifest['files']}
    for path in files.values():
        with path.open('r', encoding='utf-8') as stream:
            for line in stream:
                require('\0' not in line and 'PRIVATE KEY-----' not in line, 'non-review content: ' + path.name)
    transport.pack(archive, files, MANIFEST, (out / MANIFEST).read_bytes())
    require(archive.stat().st_size <= LIMIT, 'oversize capsule; do not distribute')
    with tempfile.TemporaryDirectory() as temp:
        moved = Path(temp) / 'relocated'
        transport.unpack(archive, moved, MANIFEST, expected)
        verify(moved, expected)
    descriptor = {'archive': identity.info(archive), 'manifest': expected, 'scope': manifest['scope'],
                  'external': manifest['external'], 'operation': manifest['operation']}
    with archive.with_suffix('').with_suffix('.json').open('xb') as stream:
        stream.write(encoded(descriptor))
    return descriptor
