#!/usr/bin/env python3
"""Read the selected two-host external client reports without opening their build trees."""

import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import tomllib
from urllib.parse import unquote, urlsplit


SCHEMA = 'zpoon.public-consumer.closure.v3'
TOOLCHAIN = 'leanprover/lean4:v4.37.1'
LEAN_COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'
HOSTS = {
    'darwin-arm64': ('Darwin', 'arm64', 'sandbox-exec', r'(?:arm64|aarch64)-apple-darwin[\d.]*'),
    'linux-x86_64': ('Linux', 'x86_64', 'bwrap', r'x86_64-(?:unknown|pc)-linux-gnu'),
}
CERT_REVISIONS = {
    'darwin-arm64': '288cc9a2a94dc588cd4b7a43b92f476edb91cefa',
    'linux-x86_64': '8937872e2bab49f98318529cab4bc80fb946a5b7',
}
MODULES = {
    'focused_client': 'FocusedClient',
    'public_client': 'PublicClient',
    'ironwood_client': 'IronwoodClient',
    'sapling_proof_client': 'SaplingProofClient',
    'nu8_local_sapling_client': 'NU8LocalSaplingClient',
    'sapling_setup_certificate_accelerated': 'SaplingSetupCertificateAccelerated',
}
CERTIFICATE = 'sapling_setup_certificate_accelerated'
LEGACY_PROOF = 'IronwoodLocalAcceptanceClient'
JOINT = 'IronwoodLocalPublication'
LIFECYCLE = ('NU8SaplingInputs', 'NU8SaplingLifecycle')
LOCAL_PUBLICATION = 'NU8LocalPublication'
REFINED = ('nu8_local_sapling_client', LOCAL_PUBLICATION, 'NU8SaplingLifecycle')
ACTOR_INPUTS = {
    'lean/Zcash/Runtime/Historical/MixedBlockProbe.lean':
        '28c9a81af1a59fb1e72132a75ad983a8e67616b1ff877885f55475b3d2137f0b',
    'lean/Zcash/Runtime/Historical/RedJubjub/Gate.lean':
        '0409647df94be9139407cfe22b44eb8898721844dd0e1096cda8f0c04875cf0c',
}
SITE_INPUTS = {
    'lean/Zcash/Chain/Historical/SaplingLocalOccurrence.lean':
        'f16f4f625d7623e20c443d26a81c48ce6d6ba19f64cbd7a60634488e94716ace',
    'lean/Zcash/Chain/Historical/SaplingLocalLifecycle.lean':
        '5fad4d3eabdf376170ae647d62958de5a81851143900534e883dea16526ff63a',
}
NU8_REFRESH = ('ironwood_client', 'nu8_local_sapling_client', LOCAL_PUBLICATION, 'NU8BatchPublication')
NU8_REVISION = 'b839bc2207c93c1d279a4358a30b1b5fb838e2f1'
PREDECESSOR = {
    'lean/Zcash/Experimental/NU8/Acceptance/Source.lean':
        '627d4c3cb2a81213785cc89ec4cd1ae97c2ea69585f0f64abdc16412f5fc4b97',
    'lean/Zcash/Experimental/NU8/Acceptance/Proofs.lean':
        'a81c71468c3ad572a7d76ec62d9ff34b56be072287108991a0df58a29e9423dd',
    'lean/Zcash/Experimental/NU8/Acceptance/SaplingLifecycle/LocalInventory.lean':
        '876b0ec2757dec8595ec3865b1e104b5379b68733ba94c51e50300c7d071641b',
    'examples/downstream/NU8LocalPublication.lean':
        '86acb62a30e6ec5b9acd0c015548e42256fff94d6fbde829be88312921ebf73e',
    'lean/Zcash/Runtime/NU8LocalSaplingSelected.lean':
        '690699491d4aae7c85d3fb6710b8538c7af36d9c3071430b7c004ebd4c05ec58',
    'lean/Zcash/Runtime/NU8PedersenHistorical.lean':
        '5f9b89f9cf8a085e019593ec717216c4a7d8fb2020e584a9415139947853be0d',
}
SELECTED_BRIDGES = ('Zcash.Runtime.NU8LocalSaplingSelected', 'Zcash.Runtime.NU8LocalActionSelected')
CIRCUIT_CLIENTS = ('SaplingCircuit', 'SaplingConstruction')
TARGETS = ('focused_client', 'public_client', 'ironwood_client', 'sapling_proof_client')
PROOF_IMPORTS = {
    LEGACY_PROOF: 'Zcash.Chain.Historical.Ironwood.LocalAcceptance',
    JOINT: 'Zcash.Runtime.Historical.LocalPublication',
    'NU8SaplingInputs': 'Zcash.Experimental.NU8.Acceptance.SaplingInputsOpening',
    'NU8SaplingLifecycle': 'Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local',
    'SaplingCircuit': 'Zcash.Chain.Historical.SaplingSelectedCircuit',
    'SaplingConstruction': 'Zcash.Pools.Sapling.Circuit.WitnessConstruction',
    'NU8BatchPublication': 'Zcash.Experimental.NU8.Selection.BatchPublication',
}
WORKER = 'NU8WorkerPublication'
RUNTIME_EXECUTABLE = 'NU8RedJubjubRuntime'
RUNTIME_CLIENTS = {
    RUNTIME_EXECUTABLE: (
        ('Zcash.Experimental.NU8.Acceptance.RedJubjub', 'ordinary'),
        ('Zcash.Experimental.NU8.Acceptance.RedJubjub', 'meta'),
        ('Zcash.Runtime.NU8RedJubjubPublication', 'ordinary'),
        ('Zcash.Runtime.NU8RedJubjubPublication', 'meta'),
    ),
    'NU8EquihashRuntime': (('Zcash.Runtime.NU8EquihashPublication', 'ordinary'),),
    'NU8PedersenRuntime': (
        ('Zcash.Runtime.NU8PedersenPublication', 'ordinary'),
        ('Zcash.Runtime.NU8LocalSaplingPublication', 'ordinary'),
        ('Zcash.Runtime.NU8PedersenPublication', 'meta'),
    ),
}
RUNTIME_IMPORTS = {
    **RUNTIME_CLIENTS,
    WORKER: (('Zcash.Runtime.NU8LocalActionExperiment', 'ordinary'),),
}
EXECUTABLES = MODULES.keys() | {RUNTIME_EXECUTABLE}
RUNTIME_BRIDGES = {
    LOCAL_PUBLICATION: set(SELECTED_BRIDGES),
    JOINT: {PROOF_IMPORTS[JOINT]},
    **{target: {name for name, _ in imports if name.startswith('Zcash.Runtime.')}
       for target, imports in RUNTIME_IMPORTS.items()},
}
ORDINARY_IMPORTS = {
    'sapling_proof_client': ('Zcash.Block.Supported.Exec', 'Zcash.Primitives.Groth16.Verifier',
                             'Zcash.Validation.Historical.RedJubjub.Route'),
    'nu8_local_sapling_client': ('Zcash.Experimental.NU8.Acceptance.SaplingLocal',
                                'Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local'),
    CERTIFICATE: ('Zcash.Pools.Sapling.Circuit.HistoricalSetupCertificate',),
    'ironwood_client': ('Lean.Data.Json', 'Zcash.Primitives.Pallas', 'Zcash.Primitives.Ironwood',
                        'Zcash.Validation.Historical.Ironwood', 'Zcash.Validation.Historical.Ironwood.Local',
                        'Zcash.Validation.Historical.Ironwood.Replay', 'Zcash.Chain.Historical.Ironwood'),
}
NU8_IRONWOOD = 'Zcash.Experimental.NU8.Acceptance.Ironwood'
FOCUSED = ('Zcash.Primitives.', 'Zcash.Accounting.', 'Zcash.Encoding.', 'Zcash.Pools.',
           'Zcash.Transaction.', 'Zcash.Types')
FOCUSED_EXCLUSIONS = ('Zcash.Primitives.Pallas', 'Zcash.Primitives.Ironwood',
                      'Zcash.Pools.Orchard.Statement.Ironwood')
SETUP_EXCLUSIONS = ('Zcash.Pools.Sapling.Circuit.HistoricalSetup', 'Zcash.Pools.Sapling.Circuit.BellmanSetup')
UMBRELLA_EXCLUSIONS = ('Zcash.Primitives.Ironwood', 'Zcash.Validation.Historical.Ironwood',
                       'Zcash.Chain.Historical.Ironwood', 'Zcash.Experimental', 'Ironwood', 'Clean')
UMBRELLA_INPUTS = {'Zcash.Primitives.Ironwood.Input', 'Zcash.Validation.Historical.Ironwood.Input',
                   'Zcash.Validation.Historical.Ironwood.LocalAuthorization',
                   'Zcash.Validation.Historical.Ironwood.LocalFinish'}
INPUTS = ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json')
MANIFEST = {'version': '1.3.0', 'packagesDir': '.lake/packages', 'lakeDir': '.lake', 'fixedToolchain': False}
BUILD = '.lake/build/lib/lean'
VENDOR = {'CompElliptic', 'CompPoly', 'Clean', 'Ironwood'}
CORE = {'Init', 'Lean', 'Std', 'Lake'}
UPSTREAM = {
    'Mathlib': 'mathlib', 'Cache': 'mathlib', 'Plausible': 'plausible', 'LeanSearchClient': 'LeanSearchClient',
    'ImportGraph': 'importGraph', 'ImportGraphLake': 'importGraph', 'ProofWidgets': 'proofwidgets',
    'Aesop': 'aesop', 'Qq': 'Qq', 'Batteries': 'batteries', 'Cli': 'Cli',
}
MATHLIB = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
FIXTURES = {
    'h429.raw': (4004, '1630bc2ade481891e8044bf38704d25dc9641853c10de395a131425bccc6fe12'),
    'h424-ironwood.json': (10532, '3b449e866104b7968fe128da0e089bb6a4d83aee0ee5ec9d52ea07af61967a89'),
}
# The raw inputs are shared with the public admission and historical ceremony lanes.
SETUP_PINS = {
    'spend.r1cs': (24295049, '40df6ee9d33970dd05acdeb817715e910c806c751a4110dbad45f26c33938c6b'),
    'sapling-spend.params': (47958396, '8e48ffd23abb3a5fd9c5589204f32d9c31285a04b78096ba40a79b75677efc13'),
    'output.r1cs': (1480629, '007721a9218fbe9fc4108a9bcc1838cdeab1fbd75e03168fd1d54c1523f267a4'),
    'sapling-output.params': (3592860, '2f0ebbcbb9bb0bcffe95a397e7eba89c29eb4dde6191c339db88570e3f3fb0e4'),
}
BASIS_PINS = {
    'phase1radix2m17': (75497760, '1bb2de121836af52ab572d16a4310f2d6ef7bf1015398266786dd123ef1ca1e2'),
    'phase1radix2m13': (4718880, 'a20e6c6a9934dc43f7d77121ee6214c7ee564789d1b9736174d881091da11387'),
    'phase1radix2m1': (1440, '0cd121e4f5656b3ba00a1f6d997a4f8b0ebb4876d5671c4db77d37cba7afb2e0'),
}
NATIVE_SOURCE = {
    'Cargo.lock': 'ae83045d20e74b23de9cc32836917dea002c0259a71403d2412a6ec2531fabbf',
    'Cargo.toml': '753633a50b54f89a98b736c3b2983d6bb58bc82426964b2759faea969f691778',
    'lean_pairing.c': 'e71fc2f13c52808a2ca30526eb6ca498e346b4e7a0ccc5a70ca41eaccb957ffb',
    'src/lib.rs': 'b3b9262911c9a281f887ef9eb320192b7c0eb7f9e168eb9ef4794838061d1006',
}
LINK_FILES = ('setup_pairing.o', 'libsapling_setup.a')


def require(ok, label):
    if not ok:
        raise ValueError(f'external client readback: {label}')


def unique(items):
    obj = dict(items)
    require(len(obj) == len(items), 'duplicate JSON key')
    return obj


def invalid_number(value):
    raise ValueError(f'external client readback: invalid JSON number {value}')


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid_number)


def member(base, name, *, directory=False):
    require(type(name) is str and name.isascii() and all(
        part not in ('', '.', '..', '__pycache__') for part in name.split('/')) and
        not any(c in name for c in '\\:\x00\r\n'), 'unsafe bundle path')
    path = base
    for part in name.split('/'):
        path = path / part
        require(not path.is_symlink(), f'indirect bundle input {name}')
    require(path.is_dir() if directory else path.is_file(), f'missing bundle input {name}')
    return path


def observed_path(value):
    # Producer locations are opaque on this host. Never resolve or open them.
    require(type(value) is str and not any(c in value for c in '\\\x00\r\n'), 'invalid observed path')
    path = PurePosixPath(value)
    require(path.anchor == '/' and '..' not in path.parts and str(path) == value, 'noncanonical observed path')
    return path


def valid_hash(value, width=64):
    return type(value) is str and re.fullmatch(rf'[0-9a-f]{{{width}}}', value) is not None


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def identity(path):
    with path.open('rb') as stream:
        return {'bytes': path.stat().st_size, 'sha256': hashlib.file_digest(stream, 'sha256').hexdigest()}


def pinned_files(directory, pins):
    identities = {}
    for name, (size, digest) in pins.items():
        selected = identity(member(directory, name))
        require(selected == {'bytes': size, 'sha256': digest}, f'unexpected selected {name}')
        identities[name] = selected
    return identities


WORD = re.compile(r"[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*")


def header(raw):
    """Independent source-only scan of the same Lean header subset as the producer."""
    text, pos = raw.decode('utf-8'), 0

    def space(start):
        while start < len(text):
            if text[start] in ' \t\r\n':
                start += 1
            elif text.startswith('--', start):
                end = text.find('\n', start)
                start = len(text) if end < 0 else end + 1
            elif text.startswith('/-', start) and not text.startswith(('/--', '/-!'), start):
                start += 2
                depth = 1
                while depth:
                    require(start < len(text), 'unterminated Lean header comment')
                    if text.startswith('/-', start):
                        start += 2
                        depth += 1
                    elif text.startswith('-/', start):
                        start += 2
                        depth -= 1
                    else:
                        start += 1
            else:
                break
        return start

    def take(keyword):
        nonlocal pos
        token = WORD.match(text, space(pos))
        if token and token[0] == keyword:
            pos = token.end()
            return True
        return False

    module, prelude = take('module'), take('prelude')
    edges = [] if prelude else [dict(module='Init', phase=phase, exported=True, import_all=False, implicit=True)
                                for phase in ('ordinary', 'meta')]
    while True:
        public, meta = take('public'), take('meta')
        if not take('import'):
            probe = space(pos)
            while (token := WORD.match(text, probe)) and token[0] in ('public', 'meta'):
                probe = space(token.end())
            require(not (public or meta) or not token or token[0] != 'import', 'unsupported Lean import modifiers')
            return {'module_header': module, 'prelude': prelude, 'imports': edges}
        all_ = take('all')
        require((module or not (public or meta or all_)) and not (all_ and public), 'invalid Lean import modifiers')
        token = WORD.match(text, space(pos))
        require(token and (token.end() == len(text) or text[token.end()] in ' \t\r\n' or
                           text.startswith(('--', '/-'), token.end())), 'unsupported Lean import name')
        pos = token.end()
        after = space(pos)
        extra = WORD.match(text, after)
        require(not extra or '.' not in extra[0] or '\n' in text[pos:after], 'unsupported trailing Lean import name')
        edges.append(dict(module=token[0], phase='meta' if meta else 'ordinary', exported=public or not module,
                          import_all=all_, implicit=False))


def scan(source, module, start, cache):
    public_entries = RUNTIME_BRIDGES.get(module)
    pending, nodes = [(module, start)], {}
    while pending:
        name, relative = pending.pop()
        if name in nodes:
            continue
        if relative not in cache:
            raw = member(source, relative).read_bytes()
            cache[relative] = {'source_sha256': sha(raw), **header(raw)}
        node = cache[relative]
        nodes[name] = {'source': relative, **node}
        for edge in node['imports']:
            dependency = edge['module']
            namespace = dependency.partition('.')[0]
            bridge = public_entries is not None and (name.startswith('Zcash.Runtime.') or
                                                     name == module and dependency in public_entries)
            forbidden = ('Zcash.Meta',) if bridge else ('Zcash.Runtime', 'Zcash.Meta')
            require(not any(dependency == p or dependency.startswith(p + '.')
                            for p in forbidden), f'non-public import {dependency}')
            owner = 'package' if namespace == 'Zcash' or namespace in VENDOR else UPSTREAM.get(namespace)
            if owner == 'package':
                prefix = 'lean/vendor/' if namespace in VENDOR else 'lean/'
                pending.append((dependency, prefix + dependency.replace('.', '/') + '.lean'))
            else:
                require(owner or namespace in CORE, f'unapproved import {dependency}')
    require(len(nodes) > 1, f'empty project import closure for {module}')
    return nodes


def target_closure(source, track, target, cache):
    module = MODULES.get(target, target)
    folder = 'public' if target in MODULES or target in (LEGACY_PROOF, JOINT) else 'downstream'
    nodes = scan(source, module, f'examples/{folder}/{module}.lean', cache)
    client = nodes[module]
    legacy = target in ('ironwood_client', LEGACY_PROOF, JOINT)
    require(client['module_header'] is not legacy and not client['prelude'], f'{target}: wrong client header')
    imports = [edge for edge in client['imports'] if not edge['implicit']]
    if target == LOCAL_PUBLICATION:
        ordinary = SELECTED_BRIDGES
    elif target in PROOF_IMPORTS:
        ordinary = (PROOF_IMPORTS[target],)
    else:
        ordinary = ORDINARY_IMPORTS.get(target)
        if target == 'ironwood_client' and track == 'nu8':
            ordinary += (NU8_IRONWOOD,)
    expected = RUNTIME_IMPORTS.get(target)
    if expected is None and ordinary is not None:
        expected = tuple((name, 'ordinary') for name in ordinary)
    if expected is not None:
        require(imports == [dict(module=name, phase=phase, import_all=False, implicit=False,
                                 exported=target in PROOF_IMPORTS or legacy) for name, phase in expected],
                f'{target}: wrong advertised API imports')
    experimental = 'Zcash.Experimental.'
    experimental_entries = {name for name, _ in expected or () if name.startswith(experimental)}
    runtime = target == LOCAL_PUBLICATION or target in RUNTIME_IMPORTS
    for parent, node in nodes.items():
        for edge in node['imports']:
            name = edge['module']
            namespace = name.partition('.')[0]
            if name.startswith(experimental) and not parent.startswith(experimental):
                entered = runtime and parent.startswith('Zcash.Runtime.')
                require(track == 'nu8' and (entered or parent == module and name in experimental_entries),
                        f'{target}: stable dependency enters the experimental graph at {name}')
            if target == 'focused_client':
                require(namespace not in VENDOR and namespace not in UPSTREAM and (namespace != 'Zcash' or
                        name.startswith(FOCUSED) and not name.startswith(FOCUSED_EXCLUSIONS)),
                        f'focused build crosses its leaf import boundary at {name}')
    return nodes


def input_selection(source):
    files = {name: member(source, f'lean/{name}').read_bytes() for name in INPUTS}
    config = tomllib.loads(files['lakefile.toml'].decode())
    direct = {'name': 'mathlib', 'git': 'https://github.com/leanprover-community/mathlib4.git', 'rev': MATHLIB}
    require(config.get('name') == 'zcashLean' and config.get('require') == [direct] and
            config.get('lakeDir', '.lake') == '.lake' and config.get('packagesDir', '.lake/packages') == '.lake/packages',
            'different source Lake package')
    packages = manifest_packages(decode(files['lake-manifest.json']), 'zcashLean')
    require(packages.keys() == set(UPSTREAM.values()), 'different selected dependency roster')
    for name, entry in packages.items():
        require(entry['type'] == 'git' and entry['subDir'] is None and valid_hash(entry['rev'], 40) and
                entry['inherited'] is (name != 'mathlib'), f'invalid selected Git dependency {name}')
    require(packages['mathlib']['rev'] == packages['mathlib']['inputRev'] == MATHLIB and
            packages['mathlib']['url'] == direct['git'], 'different selected Mathlib revision')
    toolchain = member(source, 'examples/public/lean-toolchain').read_bytes()
    lean = tomllib.loads(member(source, 'toolchains.lock.toml').read_text(encoding='utf-8'))['lean']
    require(toolchain == files['lean-toolchain'] == (TOOLCHAIN + '\n').encode() and
            (lean['toolchain'], lean['release'], lean['source_commit'], lean['mathlib_revision']) ==
            (TOOLCHAIN, 'v4.37.1', LEAN_COMMIT, MATHLIB), 'different selected Lean toolchain')
    return ({name: sha(raw) for name, raw in files.items()}, sha(toolchain),
            {name: entry | {'inherited': True} for name, entry in packages.items()})


def manifest_packages(manifest, name):
    require(type(manifest) is dict and manifest.keys() == MANIFEST.keys() | {'name', 'packages'} and
            manifest['name'] == name and manifest['fixedToolchain'] is False and
            all(manifest[key] == value for key, value in MANIFEST.items()) and type(manifest['packages']) is list,
            f'invalid {name} manifest')
    packages = {}
    for entry in manifest['packages']:
        require(type(entry) is dict and type(entry['name']) is str and entry['name'] not in packages and
                type(entry['inherited']) is bool, f'duplicate or invalid {name} manifest entry')
        packages[entry['name']] = entry
    return packages


def client_config(targets, url, revision, link):
    lines = ['name = "zpoonPublicClient"', '[[require]]\nname = "zcashLean"\n'
             f'git = {json.dumps(url)}\nrev = {json.dumps(revision)}\nsubDir = "lean"']
    for target in targets:
        if target in EXECUTABLES:
            entry = f'[[lean_exe]]\nname = "{target}"\nroot = "{MODULES.get(target, target)}"'
            if target == CERTIFICATE:
                entry += f'\nmoreLinkArgs = {json.dumps(link)}'
        else:
            entry = f'[[lean_lib]]\nname = "{target}"'
            if target in (LEGACY_PROOF, JOINT):
                entry += '\nallowNonModules = true'
        lines.append(entry)
    return sha(('\n\n'.join(lines) + '\n').encode())


def artifact_bindings(actual, nodes, client, package, groups, toolchain_roots):
    require(type(actual) is list and len(actual) == sum(len(n['imports']) for n in nodes.values()),
            'missing or extra resolver edges')
    edges = (dict(importer=name, **edge) for name in sorted(nodes) for edge in nodes[name]['imports'])
    seen = set()
    for row, edge in zip(actual, edges, strict=True):
        require(type(row) is dict and row.keys() == edge.keys() | {
            'artifact', 'artifact_root', 'artifact_sha256', 'available_regions'} and
            all(type(row[k]) is type(v) and row[k] == v for k, v in edge.items()), 'wrong resolver import edge')
        module = edge['module']
        namespace = module.partition('.')[0]
        relative = PurePosixPath(module.replace('.', '/') + '.olean')
        artifact = observed_path(row['artifact'])
        if namespace == 'Zcash' or namespace in VENDOR:
            owner, base = 'package', package / BUILD
        elif namespace in UPSTREAM:
            owner = UPSTREAM[namespace]
            base = client / '.lake/packages' / owner / BUILD
        else:
            owner = 'toolchain'
            require(len(artifact.parts) > len(relative.parts) + 2, 'missing Lean distribution root')
            base = artifact.parents[len(relative.parts) - 1]
            require(base.parts[-2:] == ('lib', 'lean'), 'wrong Lean distribution layout')
            toolchain_roots.add(base)
            require(len(toolchain_roots) == 1, 'resolver switched Lean distributions')
        require(row['artifact_root'] == owner and artifact == base / relative and valid_hash(row['artifact_sha256']),
                f'wrong resolver artifact for {module}')
        allowed = (str(artifact) + '.server', str(artifact) + '.private',
                   str(artifact.with_suffix('.ir')), str(artifact.with_suffix('.ir.sig')))
        parts = row['available_regions']
        require(type(parts) is list and all(type(part) is dict and part.keys() == {'path', 'sha256'} and
                type(part['path']) is str and part['path'] in allowed and valid_hash(part['sha256']) for part in parts),
                f'invalid artifact regions for {module}')
        region_paths = tuple(part['path'] for part in parts)
        require(region_paths == tuple(name for name in allowed if name in region_paths) and
                (module not in nodes or region_paths == (allowed if nodes[module]['module_header'] else ())),
                f'inconsistent module-mode artifact regions for {module}')
        group = (artifact, row['artifact_sha256'], tuple(part['sha256'] for part in parts), region_paths)
        require(groups.setdefault(module, group) == group, f'artifact changed within external build: {module}')
        seen.add(module)
    return len(seen)


def executable_description(value, host, *, object_file=False):
    require(type(value) is str and not any(c in value for c in '\x00\r\n'), 'invalid binary descriptor')
    if host == 'darwin-arm64':
        return value == ('Mach-O 64-bit object arm64' if object_file else 'Mach-O 64-bit executable arm64')
    fields = value.split(', ')
    shape = fields[0] == 'ELF 64-bit LSB relocatable' if object_file else (
        fields[0] in ('ELF 64-bit LSB pie executable', 'ELF 64-bit LSB executable'))
    return shape and fields[1:2] == ['x86-64']


def recorded_identity(row, path, *, bytes_required=True, descriptor=False):
    fields = {'path', 'sha256'} | ({'bytes'} if bytes_required else set()) | ({'file_type'} if descriptor else set())
    require(type(row) is dict and row.keys() == fields and row['path'] == str(path) and valid_hash(row['sha256']) and
            (not bytes_required or type(row['bytes']) is int and row['bytes'] > 0), f'invalid identity for {path.name}')
    return {key: value for key, value in row.items() if key != 'path'}


def execution(row, output, timeout=None):
    require(type(row) is dict and row.keys() == {'output', 'elapsed_ms', 'timeout_seconds'} and
            row['output'] == output and type(row['timeout_seconds']) is int and row['timeout_seconds'] > 0 and
            (timeout is None or row['timeout_seconds'] == timeout) and type(row['elapsed_ms']) is int and
            0 <= row['elapsed_ms'] <= row['timeout_seconds'] * 1000, f'unexpected linked result: {output.strip()}')
    return row


def native_link(row, client, host):
    link = row['certificate_native_link']
    require(type(link) is dict and link.keys() == set(LINK_FILES), 'different certificate link inputs')
    objects = {name: recorded_identity(link[name], client / name, descriptor=True) for name in LINK_FILES}
    require(executable_description(objects['setup_pairing.o']['file_type'], host, object_file=True) and
            objects['libsapling_setup.a']['file_type'] == 'current ar archive', 'wrong native pairing link descriptors')
    args = row['certificate_native_link_args']
    require(type(args) is list and args[:2] == [str(client / name) for name in LINK_FILES], 'wrong native link files')
    flags = args[2:]
    if host == 'darwin-arm64':
        require(len(flags) == 5 and type(flags[0]) is str and flags[0].startswith('-L') and
                observed_path(flags[0][2:]).parts[-2:] == ('usr', 'lib') and
                flags[1:] == ['-liconv', '-lSystem', '-lc', '-lm'], 'wrong Darwin native link flags')
    else:
        require(flags == ['-lgcc_s', '-lutil', '-lrt', '-lpthread', '-lm', '-ldl', '-lc'], 'wrong Linux native link flags')
    return objects, args


def semantics(row, target, client, fixtures, console):
    linked = row['linked']
    if target in ('focused_client', 'public_client'):
        expected = {'focused_client': 'focused parser and original-byte hashing: ok\n',
                    'public_client': 'public workflows: parse, hash, accounting, provider: ok\n'}[target]
        if console is not None:
            # The NU8 driver streams these two original clients in order:
            # interpreted, then linked. Its JSON holds only their timings.
            line = expected.encode()
            start = console.find(b'\n' + line + line)
            require('interpreted' not in row and type(linked) is dict and
                    linked.keys() == {'elapsed_ms', 'timeout_seconds'} and
                    start >= 0 and console.count(line) == 2,
                    f'{target}: missing or different NU8 interpreter/linked output pair')
            linked_start = start + 1 + len(line)
            output = console[linked_start:linked_start + len(line)].decode()
            return execution(dict(linked, output=output), expected, 30)
        require(row['interpreted'] == {'output': expected}, f'{target}: different interpreted workflow')
        return execution(linked, expected, 30)
    if target == 'sapling_proof_client':
        observed = recorded_identity(row['proof_block'], client / 'sapling-proof-block.raw')
        require(observed == fixtures['h429.raw'], 'Sapling original block selection')
        return execution(linked, 'V6 transaction 1: selected Sapling Spend 0 and Output 0 verified; '
                         'changed Output instance rejected', 600)
    if target == 'ironwood_client':
        job = recorded_identity(row['job'], client / 'ironwood-job.json', bytes_required=False)
        require(job['sha256'] == fixtures['h424-ironwood.json']['sha256'], 'Ironwood local job selection')
        require(type(linked) is dict and linked.keys() == {'startup', 'check'}, 'wrong Ironwood execution roster')
        return dict(startup=execution(linked['startup'], 'ok: linked Pallas/Ironwood startup', 30),
                    check=execution(linked['check'], 'localAccept', 600))
    if target == 'nu8_local_sapling_client':
        return execution(linked, 'NU8 local Sapling consumer OK', 30)
    if target == RUNTIME_EXECUTABLE:
        return execution(linked, 'ok: genuine concrete Binding callback; unsupported typed metadata, '
                         'rejected policy metadata and inactive key', 30)
    require(target == CERTIFICATE and row['certificate_evaluator'] == 'native-pairing-substitution',
            'wrong certificate evaluator')
    inputs = row['certificate_inputs']
    require(type(inputs) is dict and inputs.keys() == fixtures.keys(), 'different certificate input roster')
    require(all(recorded_identity(inputs[name], client / name) == expected for name, expected in fixtures.items()),
            'certificate did not consume the selected full-size inputs')
    require(type(linked) is dict and linked.keys() == {'spend', 'output'}, 'missing composed certificate role')
    return {role: execution(linked[role], f'certified role={role}') for role in ('spend', 'output')}


def report(path, host, targets, revision, selection, closures, fixtures, *, console=None):
    raw = path.read_bytes()
    rows = decode(raw)
    require(type(rows) is list and all(type(row) is dict for row in rows) and
            tuple(row['target'] for row in rows) == targets, f'{host}: different {path.name} target order or roster')
    first = rows[0]
    package = observed_path(first['package'])
    require(package.parts[-5:] == ('client', '.lake', 'packages', 'zcashLean', 'lean'), 'wrong external package root')
    client = package.parents[3]
    workspace = client.parent
    require(re.fullmatch(r'zpoon-external-[a-z0-9_]+', workspace.name), 'not an isolated external workspace')
    packages = manifest_packages(first['manifest'], 'zpoonPublicClient')
    root_package = packages.pop('zcashLean')
    url = root_package['url']
    origin = urlsplit(url)
    require(origin.scheme == 'file' and not (origin.netloc or origin.query or origin.fragment), 'wrong Git origin kind')
    checkout = observed_path(unquote(origin.path))
    require(not workspace.is_relative_to(checkout.parent) and not checkout.is_relative_to(workspace),
            'consumer workspace inside original checkout scope')
    package_inputs, client_toolchain, inherited = selection
    require(packages == inherited and root_package == {
        'name': 'zcashLean', 'scope': '', 'configFile': 'lakefile.toml', 'manifestFile': 'lake-manifest.json',
        'inherited': False, 'type': 'git', 'url': url, 'rev': revision, 'inputRev': revision, 'subDir': 'lean'},
        'different external dependency pin or inherited manifest')
    cert = targets == (CERTIFICATE,)
    objects, link = native_link(first, client, host) if cert else ({}, ())
    inputs = first['inputs']
    require(type(inputs) is dict and inputs.keys() == set(INPUTS) and
            inputs['lean-toolchain'] == client_toolchain and valid_hash(inputs['lake-manifest.json']) and
            inputs['lakefile.toml'] == client_config(targets, url, revision, link), 'wrong external client inputs')
    system, machine, sandbox, triple = HOSTS[host]
    metadata = dict(schema=SCHEMA, toolchain=TOOLCHAIN, package=str(package), host=dict(
        system=system, machine=machine, sandbox=sandbox), package_inputs=package_inputs,
        manifest=first['manifest'], inputs=inputs, toolchain_version=first['toolchain_version'],
        dependency_stage_ms=first['dependency_stage_ms'], lake_update_ms=first['lake_update_ms'])
    require(type(metadata['toolchain_version']) is str and re.fullmatch(
        rf'Lean \(version 4\.37\.1, {triple}, commit {LEAN_COMMIT}, Release\)', metadata['toolchain_version']),
        f'{host}: wrong native Lean compiler')
    for key in ('dependency_stage_ms', 'lake_update_ms'):
        require(type(metadata[key]) is int and metadata[key] > 0, f'{host}: missing {key} observation')
    groups, toolchain_roots, results, executable_hashes = {}, set(), {}, set()
    for row in rows:
        target = row['target']
        module, nodes = MODULES.get(target, target), closures[target]
        if target in RUNTIME_IMPORTS:
            evidence = ({'executable', 'executable_sha256', 'executable_bytes', 'executable_architecture', 'linked'}
                        if target == RUNTIME_EXECUTABLE else {'olean_sha256'})
            require(row.keys() == metadata.keys() | {'target', 'client', 'build_ms', 'sources', 'bindings'} | evidence,
                    f'{target}: different runtime evidence roster')
        require(all(row[key] == value for key, value in metadata.items()) and row['client'] == module and
                type(row['build_ms']) is int and row['build_ms'] > 0 and
                (path.name != 'clients.json' or row['visibility_checked'] is True), f'{host}: inconsistent {target} build observation')
        seen = row['sources']
        require(type(seen) is dict and seen.keys() == nodes.keys(), f'{target}: different source closure')
        for name, node in nodes.items():
            path = client / f'{module}.lean' if name == module else package / node['source'].removeprefix('lean/')
            require(seen[name] == (node | {'source': str(path)}) and type(seen[name]['module_header']) is bool and
                    type(seen[name]['prelude']) is bool, f'{target}: source or parsed imports differ for {name}')
            require(all(type(edge[key]) is bool for edge in seen[name]['imports']
                        for key in ('exported', 'import_all', 'implicit')), f'{target}: invalid import flags for {name}')
        result = dict(sourceModules=len(nodes), artifactGroups=artifact_bindings(
            row['bindings'], nodes, client, package, groups, toolchain_roots), buildMs=row['build_ms'])
        if target in EXECUTABLES:
            binary = {'path': row['executable'], 'sha256': row['executable_sha256'], 'bytes': row['executable_bytes'],
                      'file_type': row['executable_architecture']}
            artifact = recorded_identity(binary, client / '.lake/build/bin' / target, descriptor=True)
            require(executable_description(artifact['file_type'], host) and artifact['sha256'] not in executable_hashes,
                    f'{host}: wrong or reused executable for {target}')
            executable_hashes.add(artifact['sha256'])
            result.update(executable=artifact, linked=semantics(row, target, client, fixtures, console))
        if target not in EXECUTABLES or target == 'ironwood_client':
            require(valid_hash(row['olean_sha256']) and (target != 'ironwood_client' or
                    row['olean'] == str(client / BUILD / f'{module}.olean')), f'{target}: missing elaborated client')
            result['oleanSha256'] = row['olean_sha256']
        results[target] = result
    return dict(reportSha256=sha(raw), revision=revision, host=metadata['host'], compiler=metadata['toolchain_version'],
                targets=results, nativeLink=objects), workspace, executable_hashes


def measurements(path, host, runs):
    raw = path.read_text(encoding='utf-8')
    if host == 'darwin-arm64':
        seconds = re.search(r'^\s*(\d+(?:\.\d+)?) real\s', raw, re.M)
        rss = re.search(r'^\s*(\d+)\s+maximum resident set size$', raw, re.M)
        require(seconds and rss, 'missing Darwin certificate measurements')
        seconds, rss_bytes = float(seconds[1]), int(rss[1])
    else:
        require(re.search(r'^\s*Exit status: 0$', raw, re.M), 'Linux certificate did not complete')
        elapsed = re.search(r'^\s*Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): '
                            r'(?:(\d+):)?(\d+):([0-5]\d(?:\.\d+)?)$', raw, re.M)
        rss = re.search(r'^\s*Maximum resident set size \(kbytes\): (\d+)$', raw, re.M)
        require(elapsed and rss, 'missing Linux certificate measurements')
        hours, minutes = int(elapsed[1] or 0), int(elapsed[2])
        require(elapsed[1] is None or minutes < 60, 'invalid Linux wall-clock minutes')
        seconds = hours * 3600 + minutes * 60 + float(elapsed[3])
        rss_bytes = int(rss[1]) * 1024
    require(math.isfinite(seconds) and seconds > 0 and
            seconds + .02 >= sum(run['elapsed_ms'] for run in runs.values()) / 1000 and
            rss_bytes > 0, 'invalid certificate wall time or peak RSS')
    return dict(seconds=seconds, rssBytes=rss_bytes)


def previous_inputs(packet, cache, identities):
    previous = cache.copy()
    for path, digest in identities.items():
        raw = member(packet, 'predecessor/' + path).read_bytes()
        require(sha(raw) == digest, f'wrong predecessor proof input: {path}')
        previous[path] = {'source_sha256': digest, **header(raw)}
    return previous


def changed_targets(closures, identities):
    return {name for name, nodes in closures.items()
            if any(row['source'] in identities for row in nodes.values())}


def check(root, packet, source):
    root = Path(root).resolve()
    packet, source = root / packet, root / source
    delivery = decode(member(root, 'DELIVERY.json').read_bytes())
    track = source.name
    require(track in ('main', 'nu8') and source == member(root, 'source/' + track, directory=True) and
            packet == member(root, packet.relative_to(root).as_posix(), directory=True), 'incorrect external selection')
    # Selection also includes generated contracts and detached readers. The
    # consumer pins its actual build cut; every observed import and source
    # below is checked against the selected track, not that cut's checkout.
    revision = delivery['clientRevisions'][track]
    require(valid_hash(revision, 40), 'invalid external dependency revision')
    # External drivers select executables, legacy consumers, runtime bridges,
    # then proof clients in their declared order, independent of CLI order.
    targets = TARGETS + (('nu8_local_sapling_client',) if track == 'nu8' else ()) + (LEGACY_PROOF,)
    if track == 'nu8':
        targets += (LOCAL_PUBLICATION, *CIRCUIT_CLIENTS, 'NU8BatchPublication')
    else:
        targets += CIRCUIT_CLIENTS
    fixtures = pinned_files(packet, FIXTURES)
    selection = input_selection(source)
    cache = {}
    closures = {target: target_closure(source, track, target, cache) for target in targets}
    # Each workspace is checked against its own source closure. No predecessor
    # result stands in for a target reached by a changed import.
    extra = delivery['proofRevisions'][track]
    require(type(extra) is dict and extra.keys() == ({'lifecycle', 'refined', 'joint', 'runtime', 'worker'}
                                                  if track == 'nu8' else {'joint'}) and
            all(valid_hash(rev, 40) for rev in extra.values()), 'different proof workspace roster')
    joint = {JOINT: target_closure(source, track, JOINT, cache)}
    if track == 'nu8':
        runtime = {target: target_closure(source, track, target, cache) for target in RUNTIME_CLIENTS}
        worker = {WORKER: target_closure(source, track, WORKER, cache)}
        local = {target: target_closure(source, track, target, cache) for target in LIFECYCLE}
        require(changed_targets(closures | local, SITE_INPUTS) == set(REFINED), 'wrong joint site refresh scope')
        # NU8LocalPublication reaches the historical actor through its prefix.
        # Only the joint workspace observes the typed publication cutover.
        require(changed_targets(closures | local, ACTOR_INPUTS) == {LOCAL_PUBLICATION},
                'wrong historical actor refresh scope')
        joint[LOCAL_PUBLICATION] = closures[LOCAL_PUBLICATION]
        previous = previous_inputs(packet, cache, ACTOR_INPUTS)
        refined = {target: target_closure(source, track, target, previous) for target in REFINED}
        earlier = previous_inputs(packet, previous, SITE_INPUTS)
        local = {target: target_closure(source, track, target, earlier) for target in LIFECYCLE}
        revised = {target: target_closure(source, track, target, earlier) for target in NU8_REFRESH}
        require(changed_targets(closures, PREDECESSOR) == set(NU8_REFRESH), 'wrong client refresh scope')
        prior = previous_inputs(packet, earlier, PREDECESSOR)
        for target in NU8_REFRESH:
            closures[target] = target_closure(source, track, target, prior)
    else:
        require(not changed_targets(closures, SITE_INPUTS.keys() | ACTOR_INPUTS.keys()), 'main client refresh required')
    umbrella = scan(source, 'Zcash', 'lean/Zcash.lean', cache)
    require(not changed_targets({'Zcash': umbrella}, PREDECESSOR.keys() | SITE_INPUTS.keys() | ACTOR_INPUTS.keys()),
            'client refresh affected the umbrella visibility probe')
    require(umbrella['Zcash']['module_header'] and not any(
        name.startswith(SETUP_EXCLUSIONS) or any(name == prefix or name.startswith(prefix + '.')
                                                for prefix in UMBRELLA_EXCLUSIONS)
        for name in umbrella.keys() - UMBRELLA_INPUTS),
            'ordinary Zcash umbrella reaches opt-in implementation')
    cert_inputs, native_source = {}, {}
    if track == 'main':
        lanes = delivery['checkpoint']
        require(lanes['sapling-setup']['track'] == lanes['sapling-ceremony']['track'] == 'main',
                'wrong certificate input lanes')
        setup = member(root, lanes['sapling-setup']['packet'], directory=True)
        ceremony = member(root, lanes['sapling-ceremony']['packet'], directory=True)
        cert_inputs = pinned_files(setup, SETUP_PINS) | pinned_files(member(ceremony, 'basis', directory=True), BASIS_PINS)
        closures[CERTIFICATE] = target_closure(source, track, CERTIFICATE, cache)
        for name, expected in NATIVE_SOURCE.items():
            path = f'tools/sapling-setup/{name}'
            native_source[path] = identity(member(source, path))
            require(native_source[path]['sha256'] == expected, f'different native pairing source: {name}')
    hosts, workspaces, binary_hashes, link_hashes = {}, set(), set(), set()
    for host in HOSTS:
        previous_hosts = binary_hashes.copy()
        directory = member(packet, host, directory=True)
        console = member(directory, 'clients.log').read_bytes() if track == 'nu8' else None
        clients, workspace, hashes = report(member(directory, 'clients.json'), host, targets, revision,
                                            selection, closures, fixtures, console=console)
        if console is not None:
            clients['consoleSha256'] = sha(console)
        require(workspace not in workspaces and not binary_hashes & hashes, 'reused external build across hosts or lanes')
        workspaces.add(workspace)
        binary_hashes.update(hashes)
        hosts[host] = dict(clients=clients)
        if track == 'nu8':
            clients['superseded'] = {name: clients['targets'].pop(name) for name in NU8_REFRESH}
            refreshed, workspace, artifacts = report(member(directory, 'revised.json'), host, NU8_REFRESH,
                                                       NU8_REVISION, selection, revised, fixtures)
            require(workspace not in workspaces and not artifacts & (binary_hashes - hashes),
                    'reused revised build workspace or foreign executable')
            workspaces.add(workspace)
            binary_hashes.update(artifacts)
            hosts[host]['revised'] = refreshed

        def supplemental(name, roster, expected, *, distinct_binaries=False):
            record, place, products = report(member(directory, name + '.json'), host, roster,
                                              extra[name], selection, expected, fixtures)
            require(place not in workspaces and not products & (binary_hashes if distinct_binaries else previous_hosts),
                    f'{host}: reused {name} workspace or foreign executable')
            workspaces.add(place)
            binary_hashes.update(products)
            hosts[host][name] = record

        supplemental('joint', tuple(joint), joint)
        if track == 'nu8':
            supplemental('lifecycle', LIFECYCLE, local)
            supplemental('refined', REFINED, refined)
            prior = hosts[host]['refined']
            prior['superseded'] = {LOCAL_PUBLICATION: prior['targets'].pop(LOCAL_PUBLICATION)}
            for previous in ('lifecycle', 'revised'):
                old = hosts[host][previous]
                old['superseded'] = {name: old['targets'].pop(name) for name in REFINED if name in old['targets']}
            supplemental('runtime', tuple(runtime), runtime, distinct_binaries=True)
            supplemental('worker', (WORKER,), worker)
        if cert_inputs:
            certificate, workspace, hashes = report(member(directory, 'certificate.json'), host, (CERTIFICATE,),
                                                    CERT_REVISIONS[host], selection, closures, cert_inputs)
            require(workspace not in workspaces and not binary_hashes & hashes, 'reused certificate executable or build')
            workspaces.add(workspace)
            binary_hashes.update(hashes)
            links = {item['sha256'] for item in certificate['nativeLink'].values()}
            require(len(links) == len(LINK_FILES) and not link_hashes & links, 'reused native pairing link identity')
            link_hashes.update(links)
            certificate['measurements'] = measurements(member(directory, 'certificate.time'), host,
                                                       certificate['targets'][CERTIFICATE]['linked'])
            hosts[host]['certificate'] = certificate
    result = dict(scope='retained external build and execution observations, not a native rerun',
                  fixtures=fixtures, hosts=hosts, visibility=dict(umbrellaModules=len(umbrella),
                  compilerProbe='producer reported', negativeReferences=3 if track == 'nu8' else 2),
                  artifactScope='resolver edge ownership and observed artifact identities; loading not replayed',
                  manifestScope='selected package graph and reconstructed config; generated manifest bytes not retained')
    if cert_inputs:
        result['certificate'] = dict(evaluator='native-pairing-substitution', inputs=cert_inputs,
                                     nativeSources=native_source, scope='linked checked association using native pairing; '
                                     'not a pure Lean execution or a ceremony-honesty claim')
    return result
