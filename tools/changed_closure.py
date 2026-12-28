"""Select, build and export exact closures with the pinned Lake and integrity exporter.

The trust input is an independently selected immutable manifest seal. Local
artifacts must still be present, regular and byte-identical on a cache hit.
Maintained native campaigns with undeclared build/runtime inputs must run through
normal qualification; a build hit never grants campaign credit.
"""
from dataclasses import dataclass
from hashlib import sha256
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
COMMIT = '6be762c4573d467cf3159beda61a8e74cc269a36'
PIN = re.compile(rf'^Lean \(version 4\.37\.1, ([\w.-]+), commit {COMMIT}, Release\)$')
TRACE_COMPILER = f'Lean 4.37.1, commit {COMMIT}'
TRACE_HASH = re.compile(r'[a-f0-9]{16}')
EMPTY_TRACE = '00000000000006bb'
# Config, manifest and lean-toolchain occurrences for the admitted dependency
# pins, including the executable Lakefiles. Changed code is not a new pin.
PINNED_PACKAGE_CONFIG = 'f2385e5fd694637393674170323819b781d8b598c219480db031953553c739bf'
# Compact Mathlib cache traces omit the input list. The independently sealed
# main and NU8 comparator closures (aa654c11… and 6e62f48a…) agree on these
# 2,133 external modules: sources, five logical regions and generated C.
PINNED_PACKAGE_LINK = 'd99b315f89a5524fa5026bcf34bc82cffe31913b3891a314d28f473651509ca8'
LEAN_OPTIONS = ('pp.unicode.fun', 'autoImplicit', 'relaxedAutoImplicit')
LAKE_COMMON = {'name', 'leanOptions', 'moreLeanArgs', 'allowNonModules', 'requiresModuleSystem'}


@dataclass(frozen=True)
class Provider:
    """A selected external link input built by the pinned C compiler.

    This is trusted integration configuration, not metadata supplied by a
    candidate. The admitted recipe accepts standalone C with no preprocessing
    or compiler extensions that can select additional files.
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


def _plain_provider(path, data):
    # Exclude directives, digraphs, trigraphs, splices and non-ASCII source
    # encodings. Also exclude strings (e.g. assembler .include/.incbin),
    # pragmas and reserved compiler names (e.g. __has_include and __FILE__).
    # No successful recipe can depend on an undeclared file not yet present.
    if not re.fullmatch(rb'[\t\n\x20-\x7e]*', data) or any(
            token in data for token in (b'#', b'%:', b'??', b'\\', b'"', b'_Pragma', b'__')):
        raise UnresolvedClosure(f'native provider requires preprocessor-free standalone C: {path}')


def _lean_options(options, prefix=''):
    return isinstance(options, dict) and all(
        (name in LEAN_OPTIONS and type(value) is bool) or
        (any(option.startswith(name + '.') for option in LEAN_OPTIONS) and _lean_options(value, name + '.'))
        for key, value in options.items() for name in (prefix + key,))


def _guard_config(config, registrations):
    # Explicitly admit only fields with understood dependency behavior.
    # Trace-excluded args, native compiler args, dynlibs/plugins, custom targets,
    # dependencies and layout overrides must not slip through a denylist.
    scopes = [('package', config, {'version', 'defaultTargets', 'require', 'lean_lib', 'lean_exe',
                                   'packagesDir', 'lakeDir'})]
    scopes.extend((f'lean_lib {entry.get("name")}', entry, {'roots', 'globs', 'srcDir'})
                  for entry in config.get('lean_lib', []))
    scopes.extend((f'lean_exe {entry.get("name")}', entry, {'root', 'moreLinkArgs'})
                  for entry in config.get('lean_exe', []))
    for scope, entry, allowed in scopes:
        def reject(option):
            # A normal Lake build may reuse the same stale native object. This
            # is a hard refusal, not an invitation to run the full exporter.
            raise ValueError(f'unregistered Lake dependency or compiler option ({scope}): {option}')

        unsupported = entry.keys() - LAKE_COMMON - allowed
        if unsupported:
            reject(min(unsupported))
        if not _lean_options(entry.get('leanOptions', {})):
            reject('leanOptions')
        args = entry.get('moreLeanArgs', [])
        if not isinstance(args, list) or any(not isinstance(arg, str) or
                                             not re.fullmatch(r'-DmaxRecDepth=[0-9]+', arg) for arg in args):
            reject('moreLeanArgs')
        if entry.get('srcDir', '.') not in ('.', 'vendor'):
            reject('srcDir')
        if 'moreLinkArgs' in allowed:
            args = entry.get('moreLinkArgs', [])
            if registrations is None:
                # The clean/full control uses Producer's compiler runner
                # directly, without requesting cache reuse.
                if args and (not isinstance(args, list) or len(args) != 1 or not isinstance(args[0], str) or
                             not re.fullmatch(r'\.lake/build/(?:[\w-]+/)*[\w-]+\.o', args[0])):
                    reject('moreLinkArgs')
            else:
                registration = registrations.get(entry['name'])
                expected = [] if registration is None else [Path(registration['output']).relative_to('lean').as_posix()]
                if args != expected:
                    reject('moreLinkArgs')


def _trace_entries(rows, message):
    require(isinstance(rows, list) and all(isinstance(row, list) and len(row) == 2 and
                                          isinstance(row[0], str) for row in rows), message)
    entries = dict(rows)
    require(len(entries) == len(rows), message)
    return entries


def _read_trace(path, message):
    transport.regular(path)
    trace = transport.load(path)
    require(isinstance(trace, dict) and trace.get('schemaVersion') == '2025-09-10', message)
    return trace


def _regular_trace(path, message):
    trace = _read_trace(path, message)
    require(trace.get('synthetic') is False, message)
    return trace


def _recorded_path(name, message):
    path = Path(name)
    require(path.is_absolute() and '..' not in path.parts and path.as_posix() == name and
            not any(c in name for c in ('\\', ':', '\x00')), message)
    return path


class Producer:
    def __init__(self, root, request, lake, isolated, *, registrations=None):
        self.root = root.resolve()
        self.package = self.root / 'lean'
        self.request = request
        self.isolated = isolated
        self.logs = request.logs
        self.metrics = {'launches': [], 'hashed_files': 0, 'hashed_bytes': 0, 'hash_seconds': 0.0,
                        'lookup_seconds': 0.0, 'serialization_seconds': 0.0}
        self.cache = {}
        self.static = {}
        self.object_hashes = {}
        self.module_c_hashes = {}
        self.package_link = set()
        self.package_link_verified = False
        # Do not let ambient import paths, compiler flags, plugin paths or
        # dynamic loader overrides select dependencies.
        guard = artifacts.require_fixture_package if isolated else artifacts.require_package
        guard(self.package)
        artifacts.guard_project_roots(self.package)
        _guard_config(tomllib.loads((self.package / 'lakefile.toml').read_text()), registrations)
        toolchain = self.package / 'lean-toolchain'
        transport.regular(toolchain)
        require(toolchain.read_text().strip() == 'leanprover/lean4:v4.37.1', 'unapproved Lean toolchain selection')
        self.package_pins = {} if isolated else artifacts.expected_git_packages()
        self.package_config = []
        for name, pin in self.package_pins.items():
            directory = 'workspace/lean/.lake/packages/' + name + '/'
            self.package_config.extend(directory + path for path in
                                       (pin['configFile'], pin['manifestFile'], 'lean-toolchain'))
            alternate = directory + ('lakefile.toml' if pin['configFile'] == 'lakefile.lean' else 'lakefile.lean')
            path = self.physical(alternate)
            if path.exists() or path.is_symlink():
                raise UnresolvedClosure(f'alternate pinned Lake configuration: {name}')
        if self.package_pins and digest(self.identities(self.package_config)) != PINNED_PACKAGE_CONFIG:
            raise UnresolvedClosure('unregistered pinned Lake dependency configuration')
        startup = {'PATH': os.environ['PATH']}
        for name in ('HOME', 'ELAN_HOME'):
            if name in os.environ:
                startup[name] = os.environ[name]
        # Do not load stale compiled dependency Lakefiles or their cached options.
        startup_flags = [] if isolated else ['--reconfigure']
        prefix = self.launch('locate-toolchain', [lake, *startup_flags, 'env', 'lean', '--print-prefix'],
                             self.package, env=startup)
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

    def identity(self, name, *, admit=None):
        if name not in self.cache:
            path = self.physical(name)
            started = time.monotonic()
            transport.regular(path)
            before = path.stat()
            if admit is None:
                identity = transport.digest(path)
            else:
                data = path.read_bytes()
                admit(path, data)
                identity = sha256(data).hexdigest()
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
        package = manifest.ROOT_CONFIG
        if not self.isolated:
            package = {*package, *self.package_config, 'workspace/toolchains.lock.toml'}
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

    def _module_c_trace(self, module):
        if module not in self.module_c_hashes:
            source, (olean,) = manifest.module_paths(module, False)
            message = f'unresolved Lean generated C trace: {module}'
            trace = _read_trace(self.physical(olean.removesuffix('.olean') + '.trace'), message)
            outputs = trace.get('outputs')
            generated = outputs.get('c') if isinstance(outputs, dict) else None
            if trace.keys() == {'schemaVersion', 'depHash', 'outputs'}:
                # Not a local build trace. Authenticate the entire external link
                # projection before using even one compact C descriptor.
                require(self.package_pins and source in self.package_link and
                        isinstance(trace['depHash'], str) and TRACE_HASH.fullmatch(trace['depHash']) and
                        isinstance(generated, str) and re.fullmatch(r'[a-f0-9]{16}\.c', generated), message)
                if not self.package_link_verified:
                    require(digest(self.identities(self.package_link)) == PINNED_PACKAGE_LINK,
                            'unapproved compact package link inputs')
                    self.package_link_verified = True
                self.module_c_hashes[module] = generated[:-2], '485c9e081f019b16'  # Lake hash of TRACE_COMPILER
                return self.module_c_hashes[module]
            require(trace.get('synthetic') is False, message)
            inputs = _trace_entries(trace.get('inputs'), message)
            compiler = inputs.get(TRACE_COMPILER)
            caption = inputs.get('Module.name: ' + module)
            expected = transport.relative(source.removeprefix('workspace/')).parts
            source_hashes = [value for name, value in inputs.items()
                             if name.startswith('/') and _recorded_path(name, message).parts[-len(expected):] == expected]
            require(isinstance(generated, str) and generated.endswith('.c') and
                    all(isinstance(value, str) and TRACE_HASH.fullmatch(value)
                        for value in (generated[:-2], compiler, caption, *source_hashes)) and
                    len(source_hashes) == 1, message)
            self.module_c_hashes[module] = generated[:-2], compiler
        return self.module_c_hashes[module]

    def _object_trace(self, path, module, source):
        if path not in self.object_hashes:
            message = f'unresolved compiler object trace: {path}'
            record = _regular_trace(self.physical(path + '.trace'), message)
            output = record.get('outputs', '')
            require(isinstance(output, str) and output.endswith('.o') and
                    TRACE_HASH.fullmatch(output[:-2]), message)
            inputs = _trace_entries(record.get('inputs'), message)
            caption = module + ':c'
            require(inputs.keys() == {caption, self.target, TRACE_COMPILER,
                                      'traceArgs: #[-O3, -DNDEBUG, -DLEAN_EXPORTING]'} and
                    all(isinstance(value, str) and TRACE_HASH.fullmatch(value)
                        for key, value in inputs.items() if key != caption), message)
            contents = _trace_entries(inputs[caption], message)
            require(len(contents) == 2 and contents.pop(TRACE_COMPILER, None) == inputs[TRACE_COMPILER], message)
            name, content_hash = next(iter(contents.items()))
            actual = _recorded_path(name, message)
            expected = transport.relative(source.removeprefix('workspace/'))
            require(actual.parts[-len(expected.parts):] == expected.parts and
                    isinstance(content_hash, str) and TRACE_HASH.fullmatch(content_hash),
                    f'wrong generated C input: {path}')
            require(self._module_c_trace(module) == (content_hash, inputs[TRACE_COMPILER]),
                    f'generated C differs from its Lean module trace: {source}')
            self.object_hashes[path] = output[:-2], content_hash
        return self.object_hashes[path]

    def _check_link_flags(self, flags):
        # The remaining args may only select bundled toolchain inputs (or
        # the pinned toolchain's implicit system libraries).
        directories = {self.prefix / 'lib/lean', self.prefix / 'lib', self.prefix / 'lib/libc'}
        libraries = {path.name.split('.')[0] for directory in directories if directory.is_dir()
                     for path in directory.iterdir() if path.name.startswith('lib') and
                     (path.suffix in ('.a', '.tbd', '.dylib') or '.so' in path.name)}
        passthrough = ('-Wl,-dead_strip', '-Wl,--gc-sections', '-fuse-ld=lld', '-pthread', '-ldl', '-lrt', '-lm', '-lpthread')
        seen = set()
        args = iter(flags)
        for arg in args:
            if arg in ('-L', '--sysroot'):
                name = next(args, '')
                directory = Path(name)
                require(directory.as_posix() == name and directory.resolve() == directory and directory.is_dir() and
                        (directory == self.prefix if arg == '--sysroot' else directory in directories),
                        f'unresolved link search path: {name}')
                key = (arg, name)
            else:
                require(arg in passthrough or (arg.startswith('-l') and 'lib' + arg[2:] in libraries),
                        f'unresolved link flag or input: {arg}')
                key = arg
            require(key not in seen, f'duplicate linker argument: {key}')
            seen.add(key)

    def linked_inputs(self, target, module, files, registration):
        binary = 'workspace/lean/.lake/build/bin/' + target
        message = f'unresolved native build trace: {target}'
        trace = _regular_trace(self.physical(binary + '.trace'), message)
        output = trace.get('outputs')
        require(isinstance(output, str) and TRACE_HASH.fullmatch(output), message)
        path = self.physical(binary)
        transport.regular(path)
        require(path.stat().st_mode & 0o111, f'non-executable linked product: {target}')
        _, provider_obj = manifest.provider_paths(registration)
        link_args = [] if provider_obj is None else [provider_obj.removeprefix('workspace/lean/')]
        caption = module + ':linkInfo'
        inputs = _trace_entries(trace.get('inputs'), message)
        metadata = {'LeanExe.exeOnlyLinkArgs: #[]', TRACE_COMPILER, self.target}
        if 'darwin' in self.target:
            metadata.add('MACOSX_DEPLOYMENT_TARGET: 99.0')
        require(inputs.keys() == metadata | {caption} and inputs['LeanExe.exeOnlyLinkArgs: #[]'] == EMPTY_TRACE and
                all(isinstance(inputs[key], str) and TRACE_HASH.fullmatch(inputs[key]) for key in metadata), message)
        info = _trace_entries(inputs[caption], message)
        options = 'Module.moreLinkArgs: #[' + ', '.join(link_args) + ']'
        require(info.keys() == {'Module.moreLinkObjs', 'Module.moreLinkLibs', options} and
                info['Module.moreLinkLibs'] == EMPTY_TRACE and
                isinstance(info[options], str) and TRACE_HASH.fullmatch(info[options]) and
                (link_args or info[options] == EMPTY_TRACE), f'unregistered linker trace inputs: {target}')
        objects = manifest.native_objects(files)
        traced = _trace_entries(info['Module.moreLinkObjs'], f'invalid linker object inventory: {target}')
        require(len(traced) == len(objects) and bool(traced), f'incomplete or undeclared linker objects: {target}')
        # A copied Lake build can carry the original absolute source root.
        # The root module is always linked first; relocate that one origin,
        # not arbitrary suffix matches for individual additions.
        first_ref = next(iter(traced))
        first = _recorded_path(first_ref, message)
        root_obj = next((name for name, (owner, _) in objects.items() if owner == module), None)
        require(root_obj is not None, f'unresolved native root module: {module}')
        root_rel = transport.relative(root_obj.removeprefix('workspace/'))
        require(len(first.parts) > len(root_rel.parts) and first.parts[-len(root_rel.parts):] == root_rel.parts,
                f'wrong native link entry point: {target}')
        origin = first.parents[len(root_rel.parts) - 1]
        expected_hashes = {binary: output}
        for ref, want in traced.items():
            actual = _recorded_path(ref, message)
            require(actual.is_relative_to(origin), f'foreign linker trace input: {ref}')
            obj = 'workspace/' + actual.relative_to(origin).as_posix()
            require(obj in objects and obj not in expected_hashes, f'unaccounted linker trace input: {ref}')
            owner, source = objects[obj]
            actual_hash, source_hash = self._object_trace(obj, owner, source)
            require(actual_hash == want, f'linker input differs from its compiler trace: {obj}')
            expected_hashes[obj] = actual_hash
            expected_hashes[source] = source_hash
        rsp = self.physical(binary + '.rsp')
        transport.regular(rsp)
        args = shlex.split(rsp.read_text())
        prefix = [*traced, *link_args]
        require(args[:len(prefix)] == prefix, f'linker response differs from registered trace inputs: {target}')
        self._check_link_flags(args[len(prefix):])
        products = manifest.linked_products(target, objects, provider_obj)
        return self.identities(products), expected_hashes

    def verify_linked(self, hashes, *, generated=False):
        if hashes:
            command = [self.lake, 'env', 'lean', '--run', str(Path(__file__).with_name('LeanArtifactHashes.lean').resolve())]
            row = self.launch('verify-generated-c' if generated else 'verify-link', command, self.package,
                              json.dumps([[str(self.physical(name)) for name in hashes], []]))
            require(json.loads(row.stdout) == list(hashes.values()), 'generated C differs from its Lean module trace'
                    if generated else 'linked artifact differs from its Lake trace')


def _changed_module_inputs(module, graph, files, before):
    seen, pending = set(), [module]
    while pending:
        owner = pending.pop()
        if owner in seen or owner not in graph:  # Core modules are selected by the compiler context.
            continue
        seen.add(owner)
        source, _ = manifest.module_paths(owner, False)
        if any(before.get(path) != files[path] for path in (source, *manifest.EMBEDDED.get(owner, ()))):
            return True
        pending.extend(edge['module'] for edge in graph[owner]['imports'])
    return False


def _guard_generated(producer, dirty, groups, rows, exports, previous_audit, previous_build):
    checked, hashes = {}, {}
    before_files = {name: identity for row in previous_audit.values() for name, identity in row['files'].items()
                    if name.endswith('.lean') or name in manifest.EMBEDDED_FILES}
    before_products = {name: identity for row in previous_build.values() for name, identity in row['products'].items()
                       if name.endswith(('.c', '.c.o.export'))}
    for target in dirty:
        key = groups[target]
        graph = {row['module']: row for row in exports[key]['modules']}
        files = rows[key]['files']
        for obj, (module, source) in manifest.native_objects(files).items():
            if source in hashes:
                continue
            actual = producer.identity(source)
            prior = before_products.get(source)
            require(prior is None or actual == prior or _changed_module_inputs(module, graph, files, before_files),
                    f'unchanged Lean module has wrong generated C: {source}')
            # An unchanged compiler input cannot justify a substituted cached
            # object, even if a provider change invalidates the final link.
            if prior == actual:
                path = producer.physical(obj)
                if path.exists() or path.is_symlink():
                    require(producer.identity(obj) == before_products[obj],
                            f'unchanged generated C has wrong object: {obj}')
            checked[source] = actual
            hashes[source] = producer._module_c_trace(module)[0]
        for name, identity in files.items():
            if name.startswith('workspace/'):
                require(producer.identity(name) == identity, f'link input differs from audited module: {name}')
                checked[name] = identity
    producer.verify_linked(hashes, generated=True)
    return checked, hashes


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
    registrations = {target: None if (spec := providers.get(target)) is None else
                     {'sources': list(spec.sources), 'output': spec.output, 'compiler': 'bundled-clang-c-v1'}
                     for target in selected_targets}
    provider_paths = {target: manifest.provider_paths(registration) for target, registration in registrations.items()}
    request.output.mkdir()
    if request.logs is not None:
        request.logs.mkdir()
    producer = Producer(root, request, lake, isolated_fixture, registrations=registrations)
    base, base_id, base_store = None, None, None
    previous_audit, previous_build = {}, {}
    base_lookup = time.monotonic()
    if request.base is not None:
        base_path, base_id = request.base
        base, _, _, base_store = manifest.read(base_path.absolute(), base_id)
        require(base['base'] is None, 'compact closure base required')
        previous_audit, previous_build = base['audit'], base['build']
    base_lookup = time.monotonic() - base_lookup
    store = manifest.Objects(request.output, base=base_store)
    context = producer.context(bool(selected_targets))
    prefixes = list(owned_prefixes)
    context['audit']['owned_prefixes'] = prefixes
    context['audit']['excluded'] = [] if isolated_fixture else integrity.declaration_exclusions(
        integrity.locked_vendor_files(root) if reviewed_vendor is None else reviewed_vendor)
    auditor_key = 'extra:' + AUDITOR
    previous_frontend = None if base is None else base['context']['audit']['frontend']
    context['audit']['frontend'] = previous_frontend
    lookup = time.monotonic()
    provider_sources = {target: {} if source is None else {source: producer.identity(source, admit=_plain_provider)}
                        for target, (source, _) in provider_paths.items()}
    previous_groups = {} if base is None else _group_plan(
        base['selection']['library'], base['selection']['applications'], base['selection']['extra'],
        base['selection']['targets'])[1]
    reasons = {name: producer.inspect(previous_audit.get(name), mods, previous_groups.get(name), context['audit'])
               for name, mods in groups.items()}
    if reasons[auditor_key] is not None:
        # All exports execute the auditor; its compiled dependency changes have
        # broader impact than the roots' independent program graphs.
        reasons = {name: reason or 'exporter import closure changed' for name, reason in reasons.items()}
    build_reasons, target_groups = {}, {}
    for target, module in selected_targets.items():
        key = 'worker:' + module if module in applications else 'target:' + target
        target_groups[target] = key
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
    mods = {mod for name, mods in groups.items() if build_context_changed or
            (reasons[name] or '').startswith(('new selection', 'source changed:', 'unresolved')) for mod in mods}
    changed_targets = [name for name, reason in build_reasons.items() if reason is not None]
    mods.update(selected_targets[target] for target in changed_targets if target not in previous_build or
                selected_targets[target] != base['selection']['targets'][target])
    if mods:
        # Prepare Lean outputs without compiling/linking unvalidated C.
        producer.launch('lake-build', [producer.lake, *BUILD_FLAGS, 'build', *('+' + name for name in sorted(mods))],
                        producer.package)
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
    for key in set(target_groups.values()):
        producer.package_link.update(name for name in rows[key]['files']
                                     if name.startswith('workspace/lean/.lake/packages/'))
    package_objects = manifest.native_objects(producer.package_link)
    producer.package_link.update(path for _, path in package_objects.values())
    generated_hashes = {}
    if changed_targets:
        comparable = base is not None and context['build'] == base['context']['build']
        checked, generated_hashes = _guard_generated(producer, changed_targets, target_groups, rows, exports,
                                                      previous_audit if comparable else {},
                                                      previous_build if comparable else {})
        for target in changed_targets:
            source, occurrence = provider_paths[target]
            if source is None:
                continue
            output = producer.physical(occurrence)
            source_file = producer.physical(source)
            require(output.parent.resolve() == output.parent, 'unsafe external provider output')
            previous = previous_build.get(target)
            if previous is not None and previous['registration'] == registrations[target] and (
                    previous['inputs'] == provider_sources[target] and
                    context['build']['tools'] == base['context']['build']['tools']):
                require(producer.identity(occurrence) == previous['products'][occurrence],
                        'substituted native provider artifact')
            else:
                dependencies = output.with_suffix('.d')
                for path in (output, dependencies):
                    if path.exists() or path.is_symlink():
                        transport.regular(path)
                output.parent.mkdir(parents=True, exist_ok=True)
                # Retain actual Clang depfile verification as a second check.
                producer.launch('provider', [producer.clang, '--no-default-config', '-O2', '-nostdinc', '-MD', '-MF',
                                              str(dependencies), '-c', str(source_file), '-o', str(output)],
                                producer.package)
                transport.regular(dependencies)
                _, colon, includes = dependencies.read_text().replace('\\\n', '').partition(':')
                require(colon == ':' and shlex.split(includes) == [str(source_file)], 'unregistered native include')
                producer.cache.pop(occurrence, None)
                trace = producer.package / '.lake/build/bin' / (target + '.trace')
                if trace.exists() or trace.is_symlink():
                    transport.regular(trace)
                    trace.unlink()  # Lake's link flag string can stay unchanged while provider bytes change.
            checked[occurrence] = producer.identity(occurrence)
            producer.cache.pop(source, None)
            require(producer.identity(source, admit=_plain_provider) == provider_sources[target][source],
                    f'registered provider source changed before linking: {source}')
            checked[source] = provider_sources[target][source]
        producer.launch('lake-build', [producer.lake, *BUILD_FLAGS, 'build', *changed_targets], producer.package)
        producer.cache.clear()
        producer.module_c_hashes.clear()
        for path, want in checked.items():
            require(producer.identity(path) == want, f'native build changed a validated compiler input: {path}')
    builds, native_hashes = {}, {}
    for target, module in selected_targets.items():
        files = rows[target_groups[target]]['files']
        products, expected_hashes = producer.linked_inputs(target, module, files, registrations[target])
        if build_reasons[target] is None:
            require(products == previous_build[target]['products'], f'unchanged linked products changed: {target}')
            builds[target] = previous_build[target]
        else:
            for path, value in expected_hashes.items():
                if path in generated_hashes:
                    require(value == generated_hashes[path], f'Lean generated C trace changed during link: {path}')
                else:
                    native_hashes[path] = value
            native = provider_sources[target]
            builds[target] = {'inputs': native, 'products': products, 'registration': registrations[target],
                              'key': digest({'context': context['build'], 'target': target,
                                             'registration': registrations[target],
                                             'audit_inputs': files, 'native_inputs': native})}
    producer.verify_linked(native_hashes)
    result = integrity.merge_selected_environment(exports['library'], ((name, exports['worker:' + name])
                                                  for name in applications))
    retained = set()
    if request.retained:
        # Retain exact sources and all logical companions, never linked machine code.
        files = {name: value for row in rows.values() for name, value in row['files'].items()}
        files.update({name: context['audit']['configuration'][name] for name in manifest.ROOT_CONFIG})
        for target, row in builds.items():
            files.update(row['inputs'])
            binary = 'workspace/lean/.lake/build/bin/' + target
            for name in (binary + '.rsp', binary + '.trace'):
                files[name] = row['products'][name]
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
