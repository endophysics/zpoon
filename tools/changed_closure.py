"""Select, build and export exact closures with the pinned Lake and integrity exporter.

The trust input is an independently selected immutable manifest seal. Local
artifacts must still be present, regular and byte-identical on a cache hit.
Maintained native campaigns with undeclared build/runtime inputs must run through
normal qualification; a build hit never grants campaign credit.
"""
from dataclasses import dataclass
import json
import os
from pathlib import Path
import platform
import re
import resource
import shlex
import subprocess
import time
import tomllib

if __package__:
    from . import closure_manifest as manifest, integrity, lean_artifacts as artifacts, review_transport as transport
    from .lean_owners import OWNED_PREFIXES
else:
    import closure_manifest as manifest
    import integrity
    import lean_artifacts as artifacts
    import review_transport as transport
    from lean_owners import OWNED_PREFIXES

require = transport.require
digest = integrity.digest
AUDITOR = 'Zcash.Meta.CompilerLowering'
EXPORTER = 'lean/Zcash/Meta/IntegrityExport.lean'
BUILD_FLAGS = ('--no-cache', '--rehash', '--fail-fast', '--no-ansi')
PIN = re.compile(r'^Lean \(version 4\.37\.1, ([\w.-]+), commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release\)$')


@dataclass(frozen=True)
class Provider:
    """A selected external link input built by the pinned C compiler.

    This is trusted integration configuration, not metadata supplied by a
    candidate. Sources/headers must be registered; local includes, alternate
    flag sets and arbitrary Cargo build scripts aren't inferred from filenames.
    """
    sources: tuple[str, ...]
    output: str


@dataclass(frozen=True)
class Request:
    output: Path
    source: str
    base: tuple[Path, str] | None = None
    retained: bool = False
    logs: Path | None = None


@dataclass
class Result:
    export: dict
    record: dict
    seal: str


def _elapsed(start):
    now = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round(now.ru_utime + now.ru_stime - start, 6)


def _child_cpu():
    now = resource.getrusage(resource.RUSAGE_CHILDREN)
    return now.ru_utime + now.ru_stime


class UnresolvedClosure(integrity.IntegrityError):
    """The integration has no cache policy for these registered inputs."""


class Producer:
    def __init__(self, root, request, lake, isolated):
        self.root = root.resolve()
        self.package = self.root / 'lean'
        self.request = request
        self.isolated = isolated
        self.logs = request.logs
        self.metrics = {'launches': [], 'hashed_files': 0, 'hashed_bytes': 0, 'hash_seconds': 0.0,
                        'lookup_seconds': 0.0, 'serialization_seconds': 0.0}
        self.cache = {}
        self.static = {}
        # Do not let a candidate's ambient import paths, cache opts, compiler
        # flags, plugin paths or dynamic loader overrides select dependencies.
        guard = artifacts.require_fixture_package if isolated else artifacts.require_package
        guard(self.package)
        artifacts.guard_project_roots(self.package)
        config = tomllib.loads((self.package / 'lakefile.toml').read_text())
        for entry in (config, *config.get('lean_lib', []), *config.get('lean_exe', [])):
            if (entry.keys() & {'moreLeanLibs', 'moreLeanPlugins', 'moreLinkObjs', 'extraDepTargets',
                                'weakLeanArgs', 'weakLinkArgs'}
                    or any(not re.fullmatch(r'-D[\w.]+=[\w.+-]+', arg) for arg in entry.get('moreLeanArgs', []))):
                raise UnresolvedClosure('unregistered Lake dependency or compiler option')
        startup = {'PATH': os.environ['PATH']}
        for name in ('HOME', 'ELAN_HOME'):
            if name in os.environ:
                startup[name] = os.environ[name]
        prefix = self.launch('locate-toolchain', [lake, 'env', 'lean', '--print-prefix'], self.package, env=startup)
        self.prefix = Path(prefix.stdout.strip())
        require(self.prefix.is_absolute() and self.prefix.resolve() == self.prefix and self.prefix.is_dir(),
                'unapproved compiler installation')
        self.lake = str(self.prefix / 'bin/lake')
        self.lean = str(self.prefix / 'bin/lean')
        self.clang = str(self.prefix / 'bin/clang')
        self.env = {'PATH': str(self.prefix / 'bin') + os.pathsep + os.defpath,
                    'LANG': 'C', 'LC_ALL': 'C', 'LEAN_NUM_THREADS': '2'}
        version = self.launch('compiler', [self.lean, '--version'], self.package).stdout.strip()
        match = PIN.fullmatch(version)
        require(match is not None, f'unapproved pinned Lean compiler: {version}')
        if not isolated:
            artifacts.checked_lean_toolchain(self.root, version)
        self.version = version
        self.target = match[1]
        self.package_pins = {} if isolated else artifacts.expected_git_packages()

    def launch(self, label, command, cwd, stdin=None, *, env=None):
        environment = self.env if env is None else env
        cpu, started = _child_cpu(), time.monotonic()
        # A cold maintained proof build can exceed ten minutes. As with the
        # uncached build, let the enclosing job own the full process tree's
        # deadline; killing Lake alone strands writers in the artifact store.
        timeout = None if label == 'lake-build' and not self.isolated else 600
        result = subprocess.run(command, cwd=cwd, input=stdin, env=environment,
                                capture_output=True, text=True, timeout=timeout)
        row = {'kind': label, 'argv': command, 'cwd': str(cwd), 'exit': result.returncode,
               'wall_seconds': round(time.monotonic() - started, 6), 'cpu_seconds': _elapsed(cpu)}
        if self.logs is not None:
            for name, value in (('stdout', result.stdout), ('stderr', result.stderr), ('stdin', stdin)):
                if value is not None:
                    file = self.logs / f'{len(self.metrics["launches"]):03d}.{label}.{name}.log'
                    with file.open('x') as stream:
                        stream.write(value)
                    row[name] = {'name': file.name, 'sha256': transport.digest(file), 'bytes': file.stat().st_size}
        self.metrics['launches'].append(row)
        if result.returncode:
            raise integrity.IntegrityError(f'{label} failed ({result.returncode}): ' + (result.stderr or result.stdout)[-5000:])
        return result

    def encode(self, path):
        if path.is_relative_to(self.prefix):
            return 'toolchain/' + path.relative_to(self.prefix).as_posix()
        require(path.is_relative_to(self.root), f'foreign closure input: {path}')
        return 'workspace/' + path.relative_to(self.root).as_posix()

    def physical(self, name):
        namespace, _, rest = name.partition('/')
        require(namespace in ('toolchain', 'workspace'), f'unknown closure namespace: {name}')
        return (self.root if namespace == 'workspace' else self.prefix) / transport.relative(rest)

    def identity(self, name):
        if name not in self.cache:
            path = self.physical(name)
            started = time.monotonic()
            transport.regular(path)
            before = path.stat()
            identity = transport.digest(path)
            after = path.stat()
            require((before.st_ino, before.st_size, before.st_ctime_ns, before.st_mtime_ns) ==
                    (after.st_ino, after.st_size, after.st_ctime_ns, after.st_mtime_ns),
                    f'closure input changed while hashing: {path}')
            self.cache[name] = {'sha256': identity, 'bytes': before.st_size}
            self.metrics['hashed_files'] += 1
            self.metrics['hashed_bytes'] += before.st_size
            self.metrics['hash_seconds'] += time.monotonic() - started
        return self.cache[name]

    def identities(self, names):
        return {name: self.identity(name) for name in sorted(set(names))}

    def selected_tool_files(self, *, linking):
        bin_dir = self.prefix / 'bin'
        tool = ['lean', 'lake'] + (['leanc', 'clang', 'ld64.lld' if platform.system() == 'Darwin' else 'ld.lld'] if linking else [])
        files = {self.encode((bin_dir / name).resolve(strict=True)) for name in tool}
        for lib in (self.prefix / 'lib', self.prefix / 'lib/lean', self.prefix / 'lib/libc'):
            if lib.is_dir():
                for path in lib.iterdir():
                    relevant = (path.suffix in ('.a', '.tbd') and linking) or path.suffix == '.dylib' or '.so' in path.name
                    if relevant and (path.is_file() or path.is_symlink()):
                        resolved = path.resolve(strict=True)
                        require(resolved.is_relative_to(self.prefix), f'toolchain library escapes installation: {path}')
                        files.add(self.encode(resolved))
        if linking:
            include = self.prefix / 'include'
            files.update(self.encode(path.resolve(strict=True)) for path in include.rglob('*') if path.is_file())
        return self.identities(files)

    def context(self, has_targets):
        package = ['workspace/lean/lean-toolchain', 'workspace/lean/lakefile.toml',
                   'workspace/lean/lake-manifest.json']
        if not self.isolated:
            package.append('workspace/toolchains.lock.toml')
            for name, pin in self.package_pins.items():
                directory = 'workspace/lean/.lake/packages/' + name + '/'
                for path in (pin['configFile'], pin['manifestFile'], 'lean-toolchain'):
                    candidate = directory + path
                    if self.physical(candidate).exists() or self.physical(candidate).is_symlink():
                        package.append(candidate)
        else:
            package = [name for name in package if self.physical(name).exists()]
        compiler = {'compiler': self.version, 'target': self.target, 'host': platform.platform(),
                    'packages': self.package_pins, 'configuration': self.identities(package),
                    'environment': {'LANG': 'C', 'LC_ALL': 'C', 'LEAN_NUM_THREADS': '2', 'path': 'pinned compiler then system'},
                    'commands': list(BUILD_FLAGS)}
        sources = {path.name: transport.digest(path) for path in (
            Path(__file__), Path(integrity.__file__), Path(artifacts.__file__), Path(manifest.__file__),
            Path(__file__).with_name('LeanArtifactHashes.lean'), Path(__file__).with_name('lean_owners.py'),
            Path(__file__).with_name('lean_header.py'), Path(__file__).with_name('review_transport.py'))}
        policy = self.identities('workspace/' + name for name in (EXPORTER, 'lean/Zcash/Meta/CompilerLowering.lean'))
        return {'audit': {**compiler, 'tools': self.selected_tool_files(linking=False), 'exporter': policy,
                          'checker': sources, 'reader_policy': manifest.SCHEMA},
                'build': {**compiler, 'tools': self.selected_tool_files(linking=has_targets)}}

    def inspect(self, row, roots, previous_roots, context):
        if row is None or roots != previous_roots:
            return 'new selection'
        # Check source identity before artifacts. Changed sources legitimately
        # leave older artifacts installed; an unexplained artifact change with
        # the same sources is not a cache miss the candidate can bless.
        names = row['files']
        sources = [name for name in names if name.endswith('.lean') or name in manifest.EMBEDDED_FILES]
        for name in sources:
            path = self.physical(name)
            if not path.exists() and not path.is_symlink():
                return f'unresolved previous source edge: {name}'
            if self.identity(name) != names[name]:
                require(name not in manifest.EMBEDDED_FILES,
                        f'embedded input changed without a fresh module build: {name}')
                return f'source changed: {name}'
        if digest({'context': context, 'roots': roots, 'files': names}) != row['key']:
            return 'toolchain, configuration or exporter/policy changed'
        for name in names.keys() - set(sources):
            require(self.identity(name) == names[name], f'unchanged source has wrong artifact: {name}')
        return None

    def audit(self, roots, prefixes, vendor, *, graph_only=False):
        resolution = {}
        export = integrity.export_environment(
            self.root, roots, owned_prefixes=prefixes, reviewed_vendor=vendor, isolated_fixture=self.isolated,
            lake=self.lake, env=self.env, resolution=resolution, graph_only=graph_only,
            capture=lambda args, cwd: self.launch('graph' if graph_only else 'export', args, cwd),
        )
        require(Path(resolution['toolchain_lib']) == self.prefix / 'lib/lean', 'compiler toolchain resolution changed')
        for row in resolution['modules']:
            module = row['module']
            _, expected = manifest.module_paths(module, row.get('is_module', False))
            olean = Path(os.path.abspath(self.package / resolution['artifacts'][module]))
            group = artifacts.compiled_module_files(olean, split=row.get('is_module', False))
            require([self.encode(path) for path in group.values()] == expected, f'wrong module occurrence: {module}')
        return export, resolution['modules'], self.occurrences(resolution['modules'])

    def occurrences(self, graph):
        paths = set()
        for row in graph:
            module = row['module']
            source, expected = manifest.module_paths(module, row.get('is_module', False))
            paths.update(expected)
            if source is not None:
                paths.add(source)
            if source is None or '/.lake/' in source or source in self.static:
                continue
            text = self.physical(source).read_text()
            includes = re.findall(r'\binclude_str\s+"([^"\\]+)"', text)
            require(len(includes) == len(re.findall(r'\binclude_(?:str|bytes)\b', text)),
                    f'unresolved embedded module input: {module}')
            embedded = tuple(self.encode(Path(os.path.abspath(self.physical(source).parent / rel))) for rel in includes)
            require(embedded == manifest.EMBEDDED.get(module, ()), f'unregistered embedded input: {module}')
            if embedded:
                # A warm Lake trace alone does not establish that a changed
                # literal reached the private implementation and interpreter.
                for path in embedded:
                    self.identity(path)
                    literal = self.physical(path).read_bytes()
                    require(literal and all(literal in self.physical(p).read_bytes() for p in expected
                                             if p.endswith(('.olean.private', '.ir'))),
                            f'stale embedded input: {module} {path}')
            self.static[source] = embedded
        for source in self.static.keys() & paths:
            paths.update(self.static[source])
        return self.identities(paths)

    def linked_inputs(self, target, provider):
        binary = self.package / '.lake/build/bin' / target
        paths = {self.encode(Path(str(binary) + suffix)) for suffix in ('', '.rsp', '.trace')}
        rsp = binary.with_suffix('.rsp') if '.' not in target else Path(str(binary) + '.rsp')
        trace = transport.load(Path(str(binary) + '.trace'))
        require(trace['synthetic'] is False and trace['schemaVersion'] == '2025-09-10'
                and re.fullmatch('[a-f0-9]{16}', trace['outputs']), f'unresolved native build trace: {target}')
        require(binary.stat().st_mode & 0o111, f'non-executable linked product: {target}')
        expected_hashes = {self.encode(binary): trace['outputs']}
        provider_path = None if provider is None else self.root / transport.relative(provider.output)
        provider_used = False
        def link_path(arg):
            file = Path(arg)
            if not file.is_absolute():
                file = self.package / file
            if file.is_relative_to(self.prefix) or file.is_relative_to(self.root):
                return file
            # Lake leaves producer absolute paths in its cloned response files.
            # Relocate only known generated object paths; never external inputs.
            match = re.fullmatch(r'.*/(lean/\.lake/(?:packages/[^/]+/\.lake/)?build/ir/.+)', arg)
            require(match is not None, f'unresolved native input: {arg}')
            return self.root / transport.relative(match[1])

        passthrough = ('-Wl,-dead_strip', '-Wl,--gc-sections', '-fuse-ld=lld', '-pthread', '-ldl', '-lrt', '-lm', '-lpthread')
        allowed_tools = {p.name for directory in (self.prefix / 'lib', self.prefix / 'lib/lean', self.prefix / 'lib/libc')
                         if directory.is_dir() for p in directory.iterdir()}
        args = iter(shlex.split(rsp.read_text()))
        for arg in args:
            if arg in ('-L', '--sysroot'):
                directory = Path(next(args, ''))
                require(directory.is_absolute() and directory.resolve() == directory and
                        directory.is_relative_to(self.prefix) and directory.is_dir(), f'unresolved link search path: {directory}')
                continue
            if arg in passthrough or (arg.startswith('-l') and any(file.split('.')[0] == 'lib' + arg[2:]
                                                                   for file in allowed_tools)):
                continue
            require(not arg.startswith(('-', '@')), f'unresolved link flag: {arg}')
            file = link_path(arg)
            if file == provider_path:
                provider_used = True
                paths.add(self.encode(file))
                continue
            require(file.is_relative_to(self.package) and file.name.endswith(('.c.o', '.c.o.export')) and
                    'build/ir/' in file.as_posix(), f'unregistered native link object: {arg}')
            obj_trace = Path(str(file) + '.trace')
            record = transport.load(obj_trace)
            require(record['synthetic'] is False and record['schemaVersion'] == '2025-09-10'
                    and re.fullmatch('[a-f0-9]{16}\\.o', record['outputs']), f'unresolved compiler object: {file}')
            src = Path(str(file).removesuffix('.export').removesuffix('.o'))
            candidates = [x for x in record['inputs'] if isinstance(x, list) and len(x) == 2 and
                          isinstance(x[0], str) and x[0].endswith(':c')]
            source_traces = [item for _, rows in candidates for item in rows
                             if isinstance(item, list) and len(item) == 2 and item[0].endswith('.c')]
            require(len(source_traces) == 1 and link_path(source_traces[0][0]) == src,
                    f'wrong generated C input: {file}')
            paths.update(self.encode(path) for path in (file, obj_trace, src))
            expected_hashes[self.encode(file)] = record['outputs'][:16]
            expected_hashes[self.encode(src)] = source_traces[0][1]
        require(provider is None or provider_used, 'declared provider was not linked')
        return self.identities(paths), expected_hashes

    def verify_linked(self, hashes):
        if hashes:
            command = [self.lake, 'env', 'lean', '--run', str(Path(__file__).with_name('LeanArtifactHashes.lean').resolve())]
            row = self.launch('verify-link', command, self.package,
                              json.dumps([[str(self.physical(name)) for name in hashes], []]))
            require(json.loads(row.stdout) == list(hashes.values()), 'linked artifact differs from its Lake trace')


def _group_plan(library, applications, extra_modules, targets):
    extra = sorted(set(extra_modules) | {AUDITOR})
    chosen = {'schema': manifest.SELECTION, 'library': list(library), 'applications': list(applications),
              'extra': extra, 'targets': targets}
    groups = {'library': list(library), **{'worker:' + name: [name] for name in applications},
              **{'extra:' + name: [name] for name in extra},
              **{'target:' + name: [module] for name, module in targets.items() if module not in applications}}
    require(chosen['library'] and len(groups) == 1 + len(applications) + len(extra) +
            sum(module not in applications for module in targets.values()), 'ambiguous closure roots')
    return chosen, groups


def update(root, request, library, applications, *, targets=(), extra_modules=(), providers=None,
           lake='lake', owned_prefixes=OWNED_PREFIXES, reviewed_vendor=None, isolated_fixture=False):
    """Build only invalidated selected targets and use the exact full contract projection.

    `targets` are selected names from Lake's executable inventory. Applications
    are the authoritative audited roots, including ones not linked by this call.
    The combined library environment is deliberately one audit key: downstream
    modules may install compiler attributes on ancestors. No independent-root
    assumption is made across that load context.
    """
    started, cpu, child = time.monotonic(), time.process_time(), _child_cpu()
    root = root.resolve()
    manifest.seal(request.source)
    target_map = artifacts.lake_executables(root / 'lean')
    selected_targets = {name: target_map[name] for name in targets}
    require(len(selected_targets) == len(targets), 'duplicate executable target')
    selection, groups = _group_plan(library, applications, extra_modules, selected_targets)
    providers = {} if providers is None else providers
    require(providers.keys() <= selected_targets.keys(), 'provider without selected executable target')
    base, base_id, base_store = None, None, None
    previous_audit, previous_build = {}, {}
    base_lookup = time.monotonic()
    if request.base is not None:
        base_path, base_id = request.base
        base, _, _, base_store = manifest.read(base_path.absolute(), base_id)
        require(base['base'] is None, 'compact closure base required')
        previous_audit, previous_build = base['audit'], base['build']
    base_lookup = time.monotonic() - base_lookup
    request.output.mkdir()
    if request.logs is not None:
        request.logs.mkdir()
    store = manifest.Objects(request.output, base=base_store)
    producer = Producer(root, request, lake, isolated_fixture)
    context = producer.context(bool(selected_targets))
    prefixes = list(owned_prefixes)
    context['audit']['owned_prefixes'] = prefixes
    context['audit']['excluded'] = [] if isolated_fixture else integrity.declaration_exclusions(
        integrity.locked_vendor_files(root) if reviewed_vendor is None else reviewed_vendor)
    auditor_key = 'extra:' + AUDITOR
    previous_frontend = None if base is None else base['context']['audit']['frontend']
    context['audit']['frontend'] = previous_frontend
    lookup = time.monotonic()
    previous_groups = {} if base is None else _group_plan(
        base['selection']['library'], base['selection']['applications'], base['selection']['extra'],
        base['selection']['targets'])[1]
    reasons = {name: producer.inspect(previous_audit.get(name), mods, previous_groups.get(name), context['audit'])
               for name, mods in groups.items()}
    if reasons[auditor_key] is not None:
        # All exports execute the auditor; its compiled dependency changes have
        # broader impact than the roots' independent program graphs.
        reasons = {name: reason or 'exporter import closure changed' for name, reason in reasons.items()}
    build_reasons, registrations, provider_sources = {}, {}, {}
    target_groups = {}
    for target, module in selected_targets.items():
        key = 'worker:' + module if module in applications else 'target:' + target
        target_groups[target] = key
        spec = providers.get(target)
        provider_sources[target] = {} if spec is None else producer.identities('workspace/' + path for path in spec.sources)
        registrations[target] = None if spec is None else {'sources': list(spec.sources), 'output': spec.output,
                                                            'compiler': 'bundled-clang-c-v1'}
        row = previous_build.get(target)
        if row is None:
            build_reasons[target] = 'new selection'
        elif previous_module := base['selection']['targets'].get(target):
            previous_key = 'worker:' + previous_module if previous_module in base['selection']['applications'] else 'target:' + target
            check_key = digest({'context': context['build'], 'target': target, 'registration': registrations[target],
                                'audit_inputs': previous_audit[previous_key]['files'], 'native_inputs': provider_sources[target]})
            source_reason = reasons[key] if (reasons[key] or '').startswith(('source changed:', 'unresolved')) else None
            if source_reason is not None or check_key != row['key'] or previous_module != module:
                build_reasons[target] = source_reason or 'native input, link configuration or registered root changed'
            else:
                for path, want in row['products'].items():
                    require(producer.identity(path) == want, f'unchanged inputs have wrong linked artifact: {path}')
                build_reasons[target] = None
    producer.metrics['lookup_seconds'] = base_lookup + time.monotonic() - lookup
    build_context_changed = base is not None and any(
        current != base['context']['build'][key] for key, current in context['build'].items() if key != 'tools')
    if base is not None and (
            any(context['audit'][key] != base['context']['audit'][key] for key in ('compiler', 'target', 'tools')) or
            (bool(selected_targets) == bool(previous_build) and context['build']['tools'] != base['context']['build']['tools'])):
        if (producer.package / '.lake/build/lib/lean').exists():
            raise UnresolvedClosure('compiler or link inputs changed; a clean Lake artifact root is required')
    for target, reason in build_reasons.items():
        spec = providers.get(target)
        if reason is None or spec is None:
            continue
        output = root / transport.relative(spec.output)
        require(output.parent.resolve() == output.parent and output.suffix == '.o' and
                output.is_relative_to(producer.package / '.lake/build'), 'unsafe external provider output')
        require(len(spec.sources) == 1 and spec.sources[0].endswith('.c'), 'unresolved native provider input set')
        previous = previous_build.get(target)
        if previous is not None and previous['registration'] == registrations[target] and (
                previous['inputs'] == provider_sources[target] and
                context['build']['tools'] == base['context']['build']['tools']):
            occurrence = producer.encode(output)
            require(producer.identity(occurrence) == previous['products'][occurrence], 'substituted native provider artifact')
            continue
        if output.exists() or output.is_symlink():
            transport.regular(output)
        output.parent.mkdir(parents=True, exist_ok=True)
        # The provider subset admits only a standalone C translation unit. -MD
        # records what clang actually opened; reject undeclared includes.
        dependencies = output.with_suffix('.d')
        producer.launch('provider', [producer.clang, '-O2', '-nostdinc', '-MD', '-MF', str(dependencies),
                                      '-c', str(root / spec.sources[0]), '-o', str(output)], producer.package)
        _, colon, includes = dependencies.read_text().replace('\\\n', '').partition(':')
        require(colon == ':' and shlex.split(includes) == [str(root / spec.sources[0])], 'unregistered native include')
        trace = producer.package / '.lake/build/bin' / (target + '.trace')
        if trace.exists() or trace.is_symlink():
            transport.regular(trace)
            trace.unlink()  # Lake's link flag string can stay unchanged while provider bytes change.
    mods = sorted({mod for name, mods in groups.items() if build_context_changed or
                   (reasons[name] or '').startswith(('new selection', 'source changed:', 'unresolved'))
                   for mod in mods})
    changed_targets = [name for name, reason in build_reasons.items() if reason is not None]
    if mods or changed_targets:
        producer.launch('lake-build', [producer.lake, *BUILD_FLAGS, 'build', *('+' + name for name in mods),
                                       *changed_targets], producer.package)
        producer.cache.clear()
    exports, rows, local = {}, {}, set()
    serialized_at = 0.0
    # Put the auditor's actual imported artifacts into every logical key.
    order = [auditor_key, *(key for key in groups if key != auditor_key)]
    for key in order:
        roots = groups[key]
        previous = previous_audit.get(key)
        if reasons[key] is None:
            row = previous
        else:
            graph_only = key.startswith(('extra:', 'target:'))
            selected_prefixes = list(dict.fromkeys([*prefixes, *(roots if graph_only else [])]))
            export, graph, files = producer.audit(roots, selected_prefixes, reviewed_vendor, graph_only=graph_only)
            if key == auditor_key:
                context['audit']['frontend'] = digest(files)
            stamp = time.monotonic()
            row = {'object': manifest.shard(store, export, graph), 'files': files,
                   'key': digest({'context': context['audit'], 'roots': roots, 'files': files})}
            serialized_at += time.monotonic() - stamp
            # Keep only canonical module objects. A raw worker often repeats
            # most of the library, including millions of expression nodes.
            del export
            local.update(item['module'] for item in graph if manifest.module_paths(item['module'], False)[0] is not None
                         and '.lake/packages' not in manifest.module_paths(item['module'], False)[0])
        rows[key] = row
        exports[key] = manifest.unshard(store, row['object'], roots, row['files'],
                                        key.startswith(('extra:', 'target:')), set())
    if local:
        integrity.verify_artifact_groups(root, sorted(local), lake=producer.lake, isolated_fixture=isolated_fixture,
                                         relocated=True, env=producer.env,
                                         capture=lambda args, cwd, data: producer.launch('verify-modules', args, cwd, data))
    builds, native_hashes = {}, {}
    for target in selected_targets:
        if build_reasons[target] is None:
            builds[target] = previous_build[target]
        else:
            products, expected_hashes = producer.linked_inputs(target, providers.get(target))
            native_hashes.update(expected_hashes)
            native = provider_sources[target]
            builds[target] = {'inputs': native, 'products': products, 'registration': registrations[target],
                              'key': digest({'context': context['build'], 'target': target,
                                             'registration': registrations[target],
                                             'audit_inputs': rows[target_groups[target]]['files'], 'native_inputs': native})}
    producer.verify_linked(native_hashes)
    result = integrity.merge_selected_environment(exports['library'], ((name, exports['worker:' + name])
                                                  for name in applications))
    retained = set()
    if request.retained:
        # Retain exact sources and all logical companions, never linked machine code.
        files = {name: value for row in rows.values() for name, value in row['files'].items()}
        files.update({name: value for row in builds.values() for name, value in row['inputs'].items()})
        for path, value in sorted(files.items()):
            if path.startswith('workspace/'):
                store.retain(producer.physical(path), value)
                retained.add(path)
    statuses = {}
    for scope, previous, current, why in (('audit', previous_audit, rows, reasons), ('build', previous_build, builds, build_reasons)):
        statuses[scope] = {key: {'status': 'removed' if key not in current else 'added' if key not in previous else
                               'unchanged-reused' if why[key] is None else 'changed',
                               'reason': why.get(key) or ('removed from registered roots' if key not in current else
                                                          'inputs and authenticated products unchanged')}
                           for key in sorted(previous.keys() | current.keys())}
    metrics = {**producer.metrics, 'selection': statuses, 'serialized_objects': store.emitted, 'emitted_bytes': store.emitted_bytes,
               'serialized_seconds': round(serialized_at, 6), 'effective_modules': len(result['modules']),
               'effective_declarations': len(result['declarations']),
               'exported_modules': sum(len(exports[name]['modules']) for name in groups if reasons[name] is not None),
               'exported_declarations': sum(len(exports[name]['declarations']) for name in groups if reasons[name] is not None),
               'wall_seconds': round(time.monotonic() - started, 6),
               'cpu_seconds': round(time.process_time() - cpu + _elapsed(child), 6)}
    record = {'schema': manifest.SCHEMA, 'source': request.source, 'context': context, 'selection': selection,
              'audit': rows, 'build': builds, 'tombstones': {'audit': sorted(previous_audit.keys() - rows.keys()),
                                                         'build': sorted(previous_build.keys() - builds.keys())},
              'retained': sorted(retained), 'base': base_id, 'effective': digest(result), 'metrics': metrics}
    data = integrity.canonical_json(record)
    with (request.output / manifest.MANIFEST).open('xb') as stream:
        stream.write(data)
    return Result(result, record, transport.digest(request.output / manifest.MANIFEST))
