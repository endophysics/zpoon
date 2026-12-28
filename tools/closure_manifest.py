"""Content-addressed closure receipts for the ordinary Lean integrity exporter.

A seal authenticates an issuer's observation, not the execution of a compiler or
campaign. This module checks the effective closure without running either.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import shlex
import tomllib

if __package__:
    from . import review_transport as transport
    from .lean_header import read_header
    from .integrity import canonical_json, digest, merge_selected_environment, LEAN_EXPORT_SCHEMA
    from .lean_artifacts import CORE_MODULES, MODULE_COMPANIONS, PACKAGE_MODULES, PROJECT_MODULES, expected_git_packages
else:
    import review_transport as transport
    from lean_header import read_header
    from integrity import canonical_json, digest, merge_selected_environment, LEAN_EXPORT_SCHEMA
    from lean_artifacts import CORE_MODULES, MODULE_COMPANIONS, PACKAGE_MODULES, PROJECT_MODULES, expected_git_packages

SCHEMA = 'zpoon.integrity.changed-closure.v1'
GROUP = 'zpoon.integrity.group.v1'
SELECTION = 'zpoon.integrity.selection.v1'
QUALIFICATION = 'zpoon.integrity.qualification-equivalence.v1'
MANIFEST = 'closure.json'
ARCHIVE_LIMIT = 200_000_000
ROOT_CONFIG = frozenset('workspace/lean/' + name for name in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain'))

# Lake's ordinary import trace does not track include_str. These reviewed
# inputs are compile-time literals, not just runtime launch parameters.
_SUPERVISOR = 'workspace/tools/nu8_transport_exchange.py'
_PROFILE = 'workspace/fixtures/nu8-economics/configured-regtest-nu8-'
EMBEDDED = {
    'Zcash.Runtime.FeesProfile': ('workspace/profiles/configured-regtest-nu7.json',),
    'Zcash.Runtime.NU8Acceptance': (_PROFILE + 'funded.json',),
    'Zcash.Runtime.NU8EconomicsProbe': tuple(_PROFILE + n + '.json' for n in
                                           ('funded', 'direct', 'expiry-activation', 'small-subsidy', 'history')),
    'Zcash.Runtime.V7PQDriver': (_SUPERVISOR,),
    'Zcash.Runtime.Historical.ScriptBackend': (_SUPERVISOR,),
}
EMBEDDED_FILES = frozenset(path for paths in EMBEDDED.values() for path in paths)

require = transport.require


def seal(value):
    require(isinstance(value, str) and re.fullmatch('[a-f0-9]{64}', value), 'invalid SHA-256 identity')
    return value


def file_row(value):
    require(isinstance(value, dict) and value.keys() == {'sha256', 'bytes'} and
            type(value['bytes']) is int and value['bytes'] >= 0, 'invalid file identity')
    seal(value['sha256'])
    return value


def object_path(key):
    return Path('objects', seal(key))


class Objects:
    """One flat effective object store, optionally composed with one compact base."""
    def __init__(self, path, *, base=None):
        self.path = path.absolute()
        self.base = base
        self.json = {}
        self.verified = set()
        self.emitted = 0
        self.emitted_bytes = 0

    def find(self, key):
        name = object_path(key)
        path = self.path / name
        if path.exists() or path.is_symlink():
            if key not in self.verified:
                transport.regular(path)
                require(transport.digest(path) == key, f'substituted closure object: {key}')
                self.verified.add(key)
            if self.base is not None and (self.base.path / name).exists():
                self.base.find(key)  # Reject corrupt overlapping names, even if the primary copy is sound.
            return path
        require(self.base is not None, f'missing closure object: {key}')
        return self.base.find(key)

    def get(self, key):
        if key not in self.json:
            path = self.path / object_path(key)
            if self.base is not None and not (path.exists() or path.is_symlink()):
                return self.base.get(key)
            self.json[key] = transport.load(self.find(key))
        return self.json[key]

    def put(self, value):
        data = canonical_json(value)
        key = sha256(data).hexdigest()
        path = self.path / object_path(key)
        if not (path.exists() or path.is_symlink() or
                (self.base is not None and (self.base.path / object_path(key)).exists())):
            path.parent.mkdir(parents=True, exist_ok=True)
            require(path.parent.resolve() == path.parent, 'indirect closure object store')
            with path.open('xb') as stream:
                stream.write(data)
            self.verified.add(key)
            self.emitted += 1
            self.emitted_bytes += len(data)
        else:
            self.find(key)
        if self.base is None or key not in self.base.json:
            self.json.setdefault(key, value)
        return key

    def retain(self, file, row):
        key = file_row(row)['sha256']
        path = self.path / object_path(key)
        if not (path.exists() or path.is_symlink() or
                (self.base is not None and (self.base.path / object_path(key)).exists())):
            path.parent.mkdir(parents=True, exist_ok=True)
            require(path.parent.resolve() == path.parent, 'indirect closure object store')
            with file.open('rb') as source, path.open('xb') as target:
                shutil.copyfileobj(source, target)
            self.emitted += 1
            self.emitted_bytes += row['bytes']
        require(self.find(key).stat().st_size == row['bytes'], 'retained companion size differs')
        return key


def read_manifest(path, expected):
    transport.regular(path)
    require(transport.digest(path) == seal(expected), 'wrong closure manifest seal')
    record = transport.load(path)
    require(isinstance(record, dict) and record.get('schema') == SCHEMA, 'wrong closure manifest schema')
    return record


def module_rel(module):
    require(isinstance(module, str) and all(re.fullmatch(r"[A-Za-z_][\w'!?]*", part)
                                           for part in module.split('.')), 'invalid Lean module name')
    return Path(*module.split('.'))


def module_paths(module, split):
    """Release-specific occurrence paths. Content equality never changes owners."""
    relative = module_rel(module).as_posix()
    top = module.split('.')[0]
    if top in CORE_MODULES:
        prefix, source = 'toolchain/lib/lean/', None
    elif top in PACKAGE_MODULES:
        package = 'workspace/lean/.lake/packages/' + PACKAGE_MODULES[top] + '/'
        prefix, source = package + '.lake/build/lib/lean/', package + relative + '.lean'
    else:
        src = PROJECT_MODULES.get(top, '')
        source = 'workspace/lean/' + (src + '/' if src else '') + relative + '.lean'
        prefix = 'workspace/lean/.lake/build/lib/lean/'
    return source, [prefix + relative + suffix for suffix in (MODULE_COMPANIONS if split else ('.olean',))]


def reachable(graph, roots):
    pending, seen = list(roots), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        require(name in graph, f'unresolved compiled module: {name}')
        seen.add(name)
        pending.extend(edge['module'] for edge in graph[name]['imports'])
    return seen


def shard(store, export, graph):
    decls = {row['module']: [] for row in graph}
    for row in export['declarations']:
        decls[row['home_module']].append(row)
    return store.put({
        **{k: v for k, v in export.items() if k not in ('declarations', 'modules', 'integrity_violations')},
        'schema': GROUP,
        'modules': {row['module']: store.put({'module': row, 'declarations': decls[row['module']]}) for row in graph},
    })


def unshard(store, key, roots, files, graph_only, reachable_objects):
    group = store.get(key)
    reachable_objects.add(key)
    require(group.keys() == {'schema', 'toolchain', 'requested_modules', 'owned_prefixes',
                            'dependency_modules', 'modules', 'axiom_modules'} and group['schema'] == GROUP and
            group['requested_modules'] == roots and isinstance(group['modules'], dict), 'wrong export group')
    graph, declarations, project, expected_files = {}, {}, [], set()
    prefixes = group['owned_prefixes']
    require(isinstance(prefixes, list) and prefixes and len(set(prefixes)) == len(prefixes)
            and all(isinstance(prefix, str) and prefix for prefix in prefixes), 'invalid ownership policy')
    excluded = set(group['dependency_modules'])
    for name, reference in group['modules'].items():
        item = store.get(reference)
        reachable_objects.add(reference)
        require(isinstance(item, dict) and item.keys() == {'module', 'declarations'}, 'invalid module shard')
        row = item['module']
        require(row.keys() in ({'module', 'imports'}, {'module', 'imports', 'is_module'})
                and name == row['module'] and ('is_module' not in row or row['is_module'] is True)
                and isinstance(row['imports'], list), f'invalid module occurrence: {name}')
        graph[name] = row
        core = name.split('.')[0] in CORE_MODULES
        for edge in row['imports']:
            require(edge.keys() == {'module', 'import_all', 'exported', 'meta'} and
                    all(type(edge[k]) is bool for k in ('import_all', 'exported', 'meta')),
                    f'invalid import edge: {name}')
            module_rel(edge['module'])
            require(not core or edge['module'].split('.')[0] in CORE_MODULES,
                    'toolchain module imports a workspace module')
        source, companions = module_paths(name, row.get('is_module', False))
        expected_files.update(companions)
        expected_files.update(EMBEDDED.get(name, ()))
        if source is not None:
            expected_files.add(source)
        if not core:
            project.append(row)
        owned = not graph_only and name not in excluded and any(
            name == prefix or name.startswith(prefix + '.') for prefix in prefixes)
        require(isinstance(item['declarations'], list) and (owned or not item['declarations']),
                f'unowned declaration scope: {name}')
        for declaration in item['declarations']:
            label = declaration['name_text']
            require(isinstance(label, str) and label and label not in declarations and
                    declaration['home_module'] == name, f'invalid declaration occurrence: {label}')
            declarations[label] = declaration
    require(reachable(graph, roots) == set(graph), 'stale or unreachable module occurrence')
    require(expected_files == files.keys(), 'incomplete effective source/artifact occurrences')
    seen_axioms, violations = set(), []
    for label, declaration in sorted(declarations.items()):
        deps = declaration['dependencies']
        require(deps.keys() == {'type', 'body', 'semantic', 'owned'} and
                all(isinstance(xs, list) and all(isinstance(x, str) for x in xs) and len(xs) == len(set(xs))
                    for xs in deps.values()) and set(deps['semantic']) == set(deps['type']) | set(deps['body']) and
                set(deps['owned']) == set(deps['semantic']) & declarations.keys(),
                f'inconsistent declaration dependencies: {label}')
        seen_axioms.update(declaration['axioms'])
        violations.extend({'declaration': label, 'violation': item} for item in declaration['integrity_violations'])
    require(group['axiom_modules'].keys() <= seen_axioms and set(group['axiom_modules'].values()) <= graph.keys(),
            'unresolved or stale axiom owner')
    return {**group, 'schema': LEAN_EXPORT_SCHEMA, 'modules': project, 'declarations': list(declarations.values()),
            'integrity_violations': violations}


def selection(before, current):
    return {key: ('removed' if key not in current else 'added' if key not in before else
                  'unchanged-reused' if current[key] == before[key] else 'changed')
            for key in sorted(current.keys() | before.keys())}


def qualifier(executables, inputs, families, command, *, context):
    """Effectiveness key, not a pass. Existing campaign reader must reconsume receipts."""
    require(isinstance(families, (tuple, list)) and families and len(set(families)) == len(families),
            'qualification requires a nonempty exact family roster')
    require(isinstance(command, (tuple, list)) and command and all(isinstance(arg, str) for arg in command),
            'qualification requires an exact invocation')
    for row in (*executables.values(), *inputs.values()):
        file_row(row)
    return digest({'schema': QUALIFICATION, 'executables': executables, 'inputs': inputs,
                   'families': list(families), 'command': list(command), 'context': context})


def provider_paths(registration):
    """The one admitted provider recipe: one standalone C source and one object."""
    if registration is None:
        return None, None
    require(isinstance(registration, dict) and registration.keys() == {'sources', 'output', 'compiler'} and
            registration['compiler'] == 'bundled-clang-c-v1', 'invalid native provider registration')
    sources = registration['sources']
    require(isinstance(sources, list) and len(sources) == 1 and isinstance(sources[0], str) and
            sources[0].endswith('.c'), 'invalid native provider source registration')
    source = transport.relative(sources[0])
    output = transport.relative(registration['output'])
    output_dir = Path('lean/.lake/build')
    require(output.is_relative_to(output_dir) and output.suffix == '.o' and
            output.relative_to(output_dir).parts[0] not in ('bin', 'ir', 'lib') and
            not source.is_relative_to(Path('lean/.lake')), 'invalid native provider occurrence path')
    return 'workspace/' + source.as_posix(), 'workspace/' + output.as_posix()


def native_objects(files):
    """Pinned Lake links a C export object for each non-toolchain module."""
    objects = {}
    for path in files:
        if path.startswith('workspace/') and path.endswith('.olean'):
            base, relative = path.removesuffix('.olean').split('/build/lib/lean/', 1)
            source = base + '/build/ir/' + relative + '.c'
            objects[source + '.o.export'] = (relative.replace('/', '.'), source)
    return objects


def linked_products(target, objects, provider_output):
    binary = 'workspace/lean/.lake/build/bin/' + target
    products = {binary, binary + '.rsp', binary + '.trace'}
    for path, (_, source) in objects.items():
        products.update((source, path, path + '.trace'))
    if provider_output is not None:
        products.add(provider_output)
    return products


def _context(context, linking):
    audit, build = context['audit'], context['build']
    common = {'compiler', 'target', 'host', 'packages', 'configuration', 'environment', 'commands', 'tools'}
    require(context.keys() == {'audit', 'build'} and build.keys() == common and
            audit.keys() == common | {'reader_policy', 'exporter', 'checker', 'owned_prefixes', 'excluded', 'frontend'} and
            audit['reader_policy'] == SCHEMA and all(audit[k] == build[k] for k in common - {'tools'}),
            'contradictory build and audit toolchain')
    packages = audit['packages']
    expected = set(ROOT_CONFIG)
    if packages:
        require(packages == expected_git_packages(), 'different pinned package inventory')
        expected.add('workspace/toolchains.lock.toml')
        for name, spec in packages.items():
            expected.update(f'workspace/lean/.lake/packages/{name}/{file}'
                            for file in (spec['configFile'], spec['manifestFile'], 'lean-toolchain'))
    require(audit['configuration'].keys() == expected, 'incomplete compiler configuration')
    require(audit['checker'].keys() == {'changed_closure.py', 'closure_manifest.py', 'integrity.py', 'lean_artifacts.py',
            'LeanArtifactHashes.lean', 'lean_owners.py', 'lean_header.py', 'review_transport.py'} and
            audit['exporter'].keys() == {'workspace/lean/Zcash/Meta/' + name + '.lean'
                                         for name in ('CompilerLowering', 'IntegrityExport')}, 'incomplete checker inventory')
    for pin in audit['checker'].values():
        seal(pin)
    for inventory in (audit['configuration'], audit['exporter'], audit['tools'], build['tools']):
        for name, item in inventory.items():
            transport.relative(name)
            file_row(item)
    tools = audit['tools']
    required = {'toolchain/bin/lean', 'toolchain/bin/lake'}
    require(required <= tools.keys() and any(k.startswith('toolchain/lib/lean/libleanshared.') for k in tools) and
            all(build['tools'].get(k) == v for k, v in tools.items()), 'incomplete or conflicting compiler inventory')
    if linking:
        linker = 'ld64.lld' if 'darwin' in audit['target'] else 'ld.lld'
        required.update(('toolchain/bin/leanc', 'toolchain/bin/clang', 'toolchain/bin/' + linker,
                         'toolchain/include/lean/lean.h', 'toolchain/lib/lean/libleanrt.a'))
    require(required <= build['tools'].keys() and (linking or build['tools'] == tools), 'incomplete link toolchain')


def _source_edges(store, files, modules):
    for name, row in modules.items():
        path, _ = module_paths(name, False)
        header = read_header(store.find(files[path]['sha256']).read_text(encoding='utf-8'))
        require(header.is_module == row.get('is_module', False), f'source and compiled module mode differ: {name}')
        explicit = {(edge.module, edge.exported, edge.meta, edge.import_all) for edge in header.imports}
        compiled = {(edge['module'], edge['exported'], edge['meta'], edge['import_all']) for edge in row['imports']}
        implicit = set() if header.prelude else {('Init', True, False, False), ('Init', True, True, False)}
        require(explicit <= compiled <= explicit | implicit, f'source and compiled imports differ: {name}')


def _lake_inputs(store, record, source_root):
    config = record['context']['audit']['configuration']

    def retained(name):
        key = 'workspace/lean/' + name
        if source_root is None:
            return store.find(config[key]['sha256']).read_bytes()
        # A caller may independently supply the original source for an older
        # non-provider capture. Never consult a checkout implicitly.
        path = source_root / 'lean' / name
        transport.regular(path)
        require(transport.digest(path) == config[key]['sha256'] and path.stat().st_size == config[key]['bytes'],
                f'wrong independently selected configuration: {name}')
        return path.read_bytes()

    lake = tomllib.loads(retained('lakefile.toml').decode())
    packages = record['context']['audit']['packages']
    manifest = json.loads(retained('lake-manifest.json'), object_pairs_hook=transport.unique)
    require(retained('lean-toolchain').strip() == b'leanprover/lean4:v4.37.1' and lake['name'] == manifest['name'] and
            (lake['name'] == 'zcashLean') == bool(packages) and len(packages) == len(manifest['packages']) and
            {p['name']: p for p in manifest['packages']} == packages, 'wrong retained package selection')
    entries = lake.get('lean_exe', [])
    targets = {entry['name']: entry for entry in entries}
    require(len(targets) == len(entries), 'duplicate registered Lake executable')
    for name, module in record['selection']['targets'].items():
        row = record['build'][name]
        entry = targets.get(name)
        _, output = provider_paths(row['registration'])
        args = [] if output is None else [output.removeprefix('workspace/lean/')]
        require(entry is not None and entry.get('root', name) == module and entry.get('moreLinkArgs', []) == args,
                f'provider or target contradicts registered Lake executable: {name}')
        if source_root is not None:
            require(not args and packages, 'registered provider requires retained native link records')
            continue
        binary = 'workspace/lean/.lake/build/bin/' + name
        trace = store.get(row['products'][binary + '.trace']['sha256'])
        rsp = store.find(row['products'][binary + '.rsp']['sha256']).read_text(encoding='utf-8')
        info = transport.unique(transport.unique(trace['inputs'])[module + ':linkInfo'])
        declared = 'Module.moreLinkArgs: #[' + ', '.join(args) + ']'
        require(trace['synthetic'] is False and trace['schemaVersion'] == '2025-09-10' and
                info.keys() == {'Module.moreLinkObjs', 'Module.moreLinkLibs', declared},
                f'inconsistent registered linker trace: {name}')
        linked = list(transport.unique(info['Module.moreLinkObjs']))
        command = shlex.split(rsp)
        prefix = [*linked, *args]
        require(command[:len(prefix)] == prefix and not any(arg.endswith(('.o', '.o.export'))
                for arg in command[len(prefix):]), f'inconsistent native response file: {name}')
        selection = record['selection']
        owner = 'worker:' + module if module in selection['applications'] else 'target:' + name
        generated = native_objects(record['audit'][owner]['files'])
        entrypoint = next(obj for obj, (source, _) in generated.items() if source == module)
        suffix = Path(entrypoint.removeprefix('workspace/')).parts
        require(linked and Path(linked[0]).is_absolute() and Path(linked[0]).parts[-len(suffix):] == suffix,
                f'wrong first linked object: {name}')
        origin = Path(linked[0]).parents[len(suffix) - 1]
        require(set(linked) == {str(origin / obj.removeprefix('workspace/')) for obj in generated},
                f'wrong linked module roster: {name}')


def effective(record, store, *, require_retained=False, source_root=None):
    require(record.keys() == {'schema', 'source', 'context', 'selection', 'audit', 'build', 'tombstones',
                              'retained', 'effective', 'metrics', 'base'} and record['schema'] == SCHEMA,
            'unexpected closure manifest fields')
    seal(record['source'])
    context = record['context']
    _context(context, bool(record['build']))
    compiler = re.fullmatch(r'Lean \(version (4\.37\.1), ([\w.-]+), commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release\)',
                            context['audit']['compiler'])
    require(compiler is not None and compiler[2] == context['audit']['target'], 'contradictory target ABI')
    if record['base'] is not None:
        seal(record['base'])
    chosen = record['selection']
    require(chosen.keys() == {'schema', 'library', 'applications', 'extra', 'targets'} and
            chosen['schema'] == SELECTION and chosen['library'], 'invalid root selection')
    for key in ('library', 'applications', 'extra'):
        require(isinstance(chosen[key], list) and len(chosen[key]) == len(set(chosen[key])), 'ambiguous root selection')
        for module in chosen[key]:
            module_rel(module)
    require(not set(chosen['library']) & set(chosen['applications']), 'shared library and application root')
    groups = {'library': chosen['library'], **{'worker:' + name: [name] for name in chosen['applications']},
              **{'extra:' + name: [name] for name in chosen['extra']}}
    groups.update({f'target:{name}': [module] for name, module in chosen['targets'].items()
                   if module not in chosen['applications']})
    require(groups.keys() == record['audit'].keys() and chosen['targets'].keys() == record['build'].keys(),
            'incomplete or stale root inventory')
    objects, exports, files, modules = set(), {}, {}, {}
    for key, roots in groups.items():
        row = record['audit'][key]
        require(row.keys() == {'object', 'files', 'key'} and
                digest({'context': record['context']['audit'], 'roots': roots, 'files': row['files']}) == row['key'],
                f'invalid associated audit key: {key}')
        for path, identity in row['files'].items():
            transport.relative(path)
            require(files.setdefault(path, file_row(identity)) == identity, 'contradictory audit inputs')
        graph_only = key.startswith(('extra:', 'target:'))
        exported = unshard(store, row['object'], roots, row['files'], graph_only, objects)
        prefixes = context['audit']['owned_prefixes']
        require(exported['toolchain'] == {'lean': compiler[1]} and
                exported['dependency_modules'] == context['audit']['excluded'] and
                exported['owned_prefixes'] == list(dict.fromkeys([*prefixes, *(roots if graph_only else [])])),
                f'contradictory exporter scope: {key}')
        exports[key] = exported
        for row in exported['modules']:
            require(modules.setdefault(row['module'], row) == row, 'contradictory module occurrence')
    require(context['audit']['frontend'] == digest(record['audit']['extra:Zcash.Meta.CompilerLowering']['files']),
            'contradictory exporter import closure')
    portable = {path for path in files if path.startswith('workspace/')}
    if source_root is None:
        portable.update(ROOT_CONFIG)
        files.update({name: context['audit']['configuration'][name] for name in ROOT_CONFIG})
    for target, row in record['build'].items():
        module = chosen['targets'][target]
        key = 'worker:' + module if module in chosen['applications'] else 'target:' + target
        audit_inputs = record['audit'][key]['files']
        require(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9-]*', target) and
                row.keys() == {'inputs', 'products', 'registration', 'key'} and
                digest({'context': record['context']['build'], 'target': target, 'registration': row['registration'],
                        'audit_inputs': audit_inputs, 'native_inputs': row['inputs']}) == row['key'],
                f'invalid associated build key: {target}')
        provider_src, provider_obj = provider_paths(row['registration'])
        require(row['inputs'].keys() == (set() if provider_src is None else {provider_src}),
                f'incomplete or undeclared native provider inputs: {target}')
        require(provider_obj is None or provider_obj in row['products'],
                f'missing registered native provider product: {target}')
        generated = native_objects(audit_inputs)
        require(any(name == module for name, _ in generated.values()) and
                row['products'].keys() == linked_products(target, generated, provider_obj),
                f'incomplete or undeclared linked products: {target}')
        portable.update(row['inputs'])
        if source_root is None:
            binary = 'workspace/lean/.lake/build/bin/' + target
            portable.update((binary + '.rsp', binary + '.trace'))
        for inventory in (row['inputs'], row['products']):
            for path, identity in inventory.items():
                require(files.setdefault(path, file_row(identity)) == identity, 'contradictory linked inputs')
    for scope in ('audit', 'build'):
        require(isinstance(record['tombstones'][scope], list) and len(set(record['tombstones'][scope])) ==
                len(record['tombstones'][scope]) and not set(record['tombstones'][scope]) & record[scope].keys(),
                'removed root survives in selected inventory')
    retained = record['retained']
    require(isinstance(retained, list) and all(isinstance(path, str) for path in retained),
            'invalid retained occurrence inventory')
    retained_paths = set(retained)
    require(len(retained_paths) == len(retained), 'duplicate retained occurrence')
    extra = retained_paths - portable
    require(not extra, f'undeclared or non-portable retained occurrence: {min(extra, default="")}')
    if require_retained or retained:
        missing = portable - retained_paths
        require(not any(path.endswith(MODULE_COMPANIONS) or path in EMBEDDED_FILES for path in missing),
                'standalone audit is missing private/interpreter inputs')
        require(not missing, f'standalone audit is missing retained source inputs: {min(missing, default="")}')
    for path in retained:
        identity = files[path]
        require(store.find(identity['sha256']).stat().st_size == identity['bytes'], 'wrong retained bytes')
        objects.add(identity['sha256'])
    if require_retained or retained:
        _source_edges(store, files, modules)
        _lake_inputs(store, record, source_root)
    export = merge_selected_environment(exports['library'], ((name, exports['worker:' + name])
                                        for name in chosen['applications']))
    # The unsharder groups declarations by owner. Merge normalizes the legacy
    # library/worker order by the resulting names, as in the full contract path.
    require(digest(export) == record['effective'], 'contradictory complete effective export')
    return export, objects


def read(path, expected, *, base=None, base_seal=None, require_retained=False, source_root=None):
    record = read_manifest(path, expected)
    if record['base'] is None:
        require(base is None and base_seal is None, 'unexpected closure base')
        base_store = None
    else:
        require(base is not None and base_seal == record['base'] and base_seal != expected,
                'blocked: missing, wrong or cyclic closure base')
        previous = read_manifest(base, base_seal)
        require(previous['base'] is None, 'compact closure base required')
        base_store = Objects(base.parent)
        effective(previous, base_store, require_retained=require_retained, source_root=source_root)
    store = Objects(path.parent, base=base_store)
    export, objects = effective(record, store, require_retained=require_retained, source_root=source_root)
    if base_store is not None:
        for scope in ('audit', 'build'):
            require(set(record['tombstones'][scope]) == previous[scope].keys() - record[scope].keys(),
                    'incorrect selected root deletions')
            stated = {key: value['status'] for key, value in record['metrics']['selection'][scope].items()}
            require(stated == selection(previous[scope], record[scope]), 'incorrect claimed root reuse')
    return record, export, objects, store


def compact(path, expected, destination, *, base=None, base_seal=None, require_retained=False):
    record, _, objects, store = read(path, expected, base=base, base_seal=base_seal,
                                     require_retained=require_retained)
    record['base'] = None
    destination.mkdir()
    (destination / 'objects').mkdir()
    for key in sorted(objects):
        shutil.copyfile(store.find(key), destination / object_path(key))
    data = canonical_json(record)
    (destination / MANIFEST).write_bytes(data)
    return sha256(data).hexdigest()


def pack(path, expected, archive, *, base=None, base_seal=None):
    require(archive.name.endswith('.tar.xz'), 'closure archive must use tar.xz')
    record, _, objects, store = read(path, expected, base=base, base_seal=base_seal, require_retained=True)
    files = {object_path(key).as_posix(): store.find(key) for key in objects
             if record['base'] is None or not (store.base.path / object_path(key)).exists()}
    result = transport.pack(archive, files, MANIFEST, path.read_bytes())
    if archive.stat().st_size > ARCHIVE_LIMIT:
        archive.unlink()
        raise ValueError('closure exceeds archive bound; issue separately selected role shards')
    return result
