"""Fresh source-built module closures for isolated mutation experiments.

The inventory is derived from source headers, not from whatever happens to be
present in a build cache.  No package build products or ambient LEAN_PATH are
used.  Each experiment copies the independently built pristine closure, then
invalidates the entire affected reverse closure before compiling any mutant.
"""
from hashlib import file_digest, sha256
from itertools import chain
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tomllib

from lean_artifacts import module_files, require_package, source_workspace
from lean_header import ModuleSources, imports_from, read_header
from lean_owners import PALLAS_PORT, locked_vendor_files
from v7_digest_json import load


def _file_hash(path):
    with path.open('rb') as stream:
        return file_digest(stream, 'sha256').hexdigest()


def sysroot_digest(prefix):
    """Bind the installed Lean modules and bundled shared runtime libraries."""
    prefix = Path(prefix).resolve(strict=True)
    lib = prefix / 'lib'
    if not (lib / 'lean/Init.olean').is_file():
        raise ValueError('missing Lean sysroot')
    digest = sha256()
    roots = chain([(str(lib), [], [p.name for p in lib.iterdir() if p.is_file() or p.is_symlink()])],
                  os.walk(lib / 'lean', followlinks=False))
    for directory, children, files in roots:
        children.sort()
        files.sort()
        parent = Path(directory)
        for child in children:
            if (parent / child).is_symlink():
                raise ValueError('indirect Lean sysroot directory: ' + str(parent / child))
        for name in files:
            path = parent / name
            relative = path.relative_to(prefix).as_posix()
            if not (relative.startswith('lib/lean/') or name.endswith('.dylib') or '.so' in name):
                continue
            if path.is_symlink():
                target = path.resolve(strict=True)
                if not target.is_relative_to(prefix) or not target.is_file():
                    raise ValueError('foreign Lean sysroot link: ' + str(path))
                link = os.readlink(path).encode()
            else:
                target = path
                link = b''
            if not target.is_file():
                raise ValueError('invalid Lean sysroot file: ' + str(path))
            with target.open('rb') as stream:
                content = sha256()
                for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                    content.update(chunk)
            digest.update(relative.encode() + b'\0' + link + b'\0' + content.digest())
    return digest.hexdigest()


def _direct_root(directory):
    path = Path(directory).absolute()
    if path != path.resolve() or os.pathsep in str(path):
        raise ValueError('indirect or multiple module roots: ' + str(path))
    return path


def _members(directory, pending):
    """Consume the exact allowed paths, including directory components, without following links."""
    parents = {parent for name in pending for parent in name.parents}
    todo = [Path('.')]
    while todo:
        parent = todo.pop()
        with os.scandir(directory / parent) as entries:
            for entry in entries:
                name = parent / entry.name
                meta = entry.stat(follow_symlinks=False)
                if name in parents and stat.S_ISDIR(meta.st_mode):
                    todo.append(name)
                elif name in pending and stat.S_ISREG(meta.st_mode) and meta.st_nlink == 1:
                    pending.remove(name)
                else:
                    raise ValueError('unexpected module inventory member: ' + str(name))
    if pending:
        raise ValueError('missing module inventory member: ' + str(min(pending)))


def _paths(module):
    return module_files(Path(module.replace('.', '/') + '.olean'))


def _roles(directory, module):
    return {role: _file_hash(directory / path) for role, path in _paths(module).items()}


def _imports(text, module, *, package_audit=False):
    header = read_header(text)
    if not header.is_module:
        raise ValueError('module header required: ' + module)
    for dependency in imports_from(header, module):
        root = dependency.partition('.')[0]
        if root in ('Zcash', 'Tests') or (package_audit and dependency in PALLAS_PORT):
            yield dependency
        elif package_audit and module in PALLAS_PORT and root == 'Mathlib':
            # External imports are pinned by the package, not project-owned
            # artifacts. This mode is never used to build a standalone mutant.
            continue
        elif root not in ('Init', 'Lean', 'Std'):
            # This harness promises an independently source-built cone, with
            # no Lake artifacts. Use a package-backed overlay for other roots.
            raise ValueError('unapproved import root for source-built mutation: ' + dependency)


class Closure:
    def __init__(self, root, roots, directory, *, retained_435=False, source_only=False, package_audit=False):
        self.root = _direct_root(Path(root) / 'lean')
        if package_audit and (directory is not None or retained_435 or source_only):
            raise ValueError('package audit is a read-only inventory of the current package')
        if retained_435:
            if directory is not None:
                raise ValueError('historical closure is read-only')
            require_package(self.root, retained_435=True)
        else:
            source_workspace(self.root, source_only=source_only)
        self.directory = None if directory is None else _direct_root(directory)
        if package_audit:
            locked_vendor_files(self.root.parent, required=True)
            owners = ModuleSources(self.root)
        self.graph = {}
        self.order = []
        self.sources = {}
        self.source_files = {}
        active = set()

        def visit(module):
            if not (package_audit and module in PALLAS_PORT) and not re.fullmatch(
                    r"(?:Zcash|Tests)(?:\.[A-Za-z_][\w!?']*)*", module):
                raise ValueError('unapproved project module: ' + module)
            if module in self.graph:
                return
            if module in active:
                raise ValueError('cyclic source imports: ' + module)
            active.add(module)
            relative = module.replace('.', '/') + '.lean'
            source = owners.locate(module) if package_audit else self.root / relative
            if source.is_symlink() or not source.is_file() or source.absolute() != source.resolve() or source.stat().st_nlink != 1:
                raise ValueError('missing or indirect project module source: ' + module)
            content = source.read_bytes()
            self.sources[module] = sha256(content).hexdigest()
            self.source_files[module] = source
            deps = list(dict.fromkeys(_imports(content.decode(), module, package_audit=package_audit)))
            for dep in deps:
                visit(dep)
            active.remove(module)
            self.graph[module] = deps
            self.order.append(module)

        for root_module in roots:
            visit(root_module)
        # Copy include_str inputs into the same isolated parent as the cone.
        self.inputs = {}
        for module, name in (
                ('Zcash.Runtime.FeesProfile', 'profiles/configured-regtest-nu7.json'),
                ('Zcash.Runtime.NU8Acceptance', 'fixtures/nu8-economics/configured-regtest-nu8-funded.json')):
            if module not in self.graph:
                continue
            source = self.root.parent / name
            if source.resolve() != source or not source.is_file():
                raise ValueError('missing or indirect embedded profile')
            self.inputs[name] = _file_hash(source)
        if directory is None:
            return
        for name in self.inputs:
            target = self.directory.parent / name
            target.parent.mkdir(parents=True, exist_ok=False)
            shutil.copyfile(self.root.parent / name, target)
        self.env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH')}
        prefix = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=self.root, env=self.env, text=True).strip())
        self.lean = prefix / 'bin/lean'
        version = subprocess.check_output([str(self.lean), '--version'], cwd=self.root, env=self.env, text=True).strip()
        pin = tomllib.loads((self.root.parent / 'toolchains.lock.toml').read_text())['lean']
        if ((self.root / 'lean-toolchain').read_text().strip() != pin['toolchain'] or
                pin['release'].lstrip('v') not in version or pin['source_commit'] not in version):
            raise ValueError('wrong Lean toolchain')
        self.compiler = _file_hash(self.lean)
        self.sysroot = sysroot_digest(prefix)
        self.env['LEAN_PATH'] = str(self.directory)
        self.directory.mkdir(parents=True)
        for module in self.order:
            relative = self.relative(module)
            target = self.directory / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_files[module], target)
        self.inventory = {}
        for module in self.order:
            self.compile(module)
        self.check(self.directory, self.inventory)

    @staticmethod
    def relative(module):
        return module.replace('.', '/') + '.lean'

    @staticmethod
    def name(relative):
        return str(relative).removesuffix('.lean').replace('/', '.')

    def compile(self, module):
        source = self.directory / self.relative(module)
        out = source.with_suffix('.olean')
        command = [str(self.lean), '-R', str(self.directory), '-o', str(out), str(source)]
        self.check(self.directory, self.inventory)
        result = subprocess.run(command, cwd=self.root, env=self.env, capture_output=True, timeout=180)
        if result.returncode:
            raise ValueError('pristine closure compilation failed: ' + str(source) + '\n' +
                             result.stdout.decode() + result.stderr.decode())
        self.produced(self.directory, self.inventory, module)

    def capture(self, directory, modules):
        directory = _direct_root(directory)
        if any(module not in self.sources for module in modules):
            raise ValueError('foreign module selection')
        # Raw lean -o selects no editor files. Diagnostics and receipts live
        # outside LEAN_PATH, never alongside the source and its five roles.
        paths = {Path(self.relative(module)) for module in self.order}
        for module in modules:
            paths.update(_paths(module).values())
        _members(directory, paths)
        return {module: _roles(directory, module) for module in modules}

    def affected(self, changed, roots):
        changes = changed if isinstance(changed, dict) else {}
        changed = set(changed)
        if not changed <= self.sources.keys():
            raise ValueError('foreign source selection')
        graph = dict(self.graph)
        for module, text in changes.items():
            deps = list(dict.fromkeys(_imports(text, module)))
            if any(dep not in self.sources for dep in deps):
                raise ValueError('unselected project import')
            graph[module] = deps
        needed, active, order = set(), set(), []
        def visit(module):
            if module in active:
                raise ValueError('cyclic source imports: ' + module)
            if module in needed:
                return
            if module not in graph:
                raise ValueError('foreign root: ' + module)
            active.add(module)
            for dep in graph[module]:
                visit(dep)
            active.remove(module)
            needed.add(module)
            order.append(module)
        for module in roots:
            visit(module)
        if not changed <= needed:
            raise ValueError('mutation is not in selected root closure')
        # Invalidate every cached dependant, including other selected roots.
        for module in self.order:
            visit(module)
        affected = set(changed)
        while True:
            expanded = affected | {module for module in order
                                   if any(dep in affected for dep in
                                          (*graph[module], *self.graph[module]))}
            if expanded == affected:
                return [module for module in order if module in affected]
            affected = expanded

    def overlay(self, directory, modules):
        directory = _direct_root(directory)
        if any(module not in self.sources for module in modules):
            raise ValueError('foreign module invalidation')
        invalidated = set(modules)
        if len(invalidated) != len(modules) or any(
                module not in invalidated and any(dep in invalidated for dep in deps)
                for module, deps in self.graph.items()):
            raise ValueError('incomplete reverse module invalidation')
        self.check(self.directory, self.inventory)
        shutil.copytree(self.directory, directory, symlinks=True)
        self.check(directory, self.inventory)
        for module in modules:
            for path in _paths(module).values():
                (directory / path).unlink()
        expected = {module: roles for module, roles in self.inventory.items() if module not in modules}
        return {**self.env, 'LEAN_PATH': str(directory)}, expected

    def _sources(self, changes):
        if not changes:
            return self.sources
        if not self.sources.keys() >= changes.keys():
            raise ValueError('foreign source selection')
        self.affected(changes, list(self.graph))
        selected = self.sources.copy()
        for module, text in changes.items():
            for dep in _imports(text, module):
                if dep not in self.sources:
                    raise ValueError('unselected project import: ' + dep)
            selected[module] = sha256(text.encode()).hexdigest()
        return selected

    def check(self, directory, expected, changes=None):
        directory = _direct_root(directory)
        if self.capture(directory, expected) != expected:
            raise ValueError('module artifact substitution')
        for name, digest in self.inputs.items():
            profile = directory.parent / name
            if (not profile.is_file() or profile.resolve() != profile or profile.stat().st_nlink != 1
                    or _file_hash(profile) != digest):
                raise ValueError('missing or substituted embedded profile')
        for module, wanted in self._sources(changes).items():
            if _file_hash(directory / self.relative(module)) != wanted:
                raise ValueError('module source substitution: ' + module)

    def produced(self, directory, expected, module):
        if module in expected or module not in self.sources:
            raise ValueError('module was not invalidated: ' + module)
        for path in _paths(module).values():
            artifact = directory / path
            if (not artifact.is_file() or artifact.resolve() != artifact or artifact.stat().st_nlink != 1):
                raise ValueError('missing or indirect module artifact: ' + str(path))
        expected[module] = _roles(directory, module)

    def _live(self, modules, changes, source_only):
        # The interpreted probe (or the final rejected proof) has no compiled
        # output. All other roles are either rebuilt or bound to the pristine group.
        if not changes:
            if modules != self.order or source_only is not None:
                raise ValueError('incomplete pristine module selection')
            return {'pristine': {}, 'sourceOnly': None}
        if source_only is None:
            # Compiled entry points must retain the terminal's five roles too.
            affected = self.affected(changes, self.order)
            if modules != affected:
                raise ValueError('incomplete rebuilt module selection')
            return {'pristine': {m: roles for m, roles in self.inventory.items() if m not in affected},
                    'sourceOnly': None}
        if source_only not in self.sources:
            raise ValueError('missing source-only terminal')
        affected = self.affected(changes, [*modules, source_only])
        if (source_only not in affected or modules != [m for m in affected if m != source_only]
                or any(source_only in (list(_imports(changes[m], m)) if m in changes else self.graph[m])
                       for m in modules)):
            raise ValueError('incomplete rebuilt module selection')
        return {'pristine': {m: roles for m, roles in self.inventory.items() if m not in affected},
                'sourceOnly': source_only}

    def retain(self, directory, destination, modules, expected, changes=None, source_only=None):
        directory = _direct_root(directory)
        self.check(directory, expected, changes)
        live = self._live(modules, changes, source_only)
        selected = {module: expected[module] for module in modules}
        if expected != {**live['pristine'], **selected}:
            raise ValueError('incomplete live module selection')
        destination = Path(destination)
        destination.mkdir()
        for module in modules:
            for path in _paths(module).values():
                (destination / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(directory / path, destination / path)
        manifest = {'compiler': self.compiler, 'sysroot': self.sysroot,
                    'inputs': self.inputs, 'build': self.build_record(modules), 'roles': selected,
                    'sources': self._sources(changes), 'live': live}
        (destination / 'inventory.json').write_text(json.dumps(manifest, sort_keys=True) + '\n')

    @staticmethod
    def build_record(modules):
        return {'modules': list(modules),
                'argv': ['<selected-lean>', '-R', '<artifact-root>', '-o',
                         '<artifact-root>/<module>.olean', '<artifact-root>/<module>.lean']}

    def verify_retained(self, destination, modules, changes=None, compiler=None, sysroot=None, source_only=None):
        destination = _direct_root(destination)
        if not destination.is_dir():
            raise ValueError('missing retained module artifacts')
        live = self._live(modules, changes, source_only)
        paths = {Path('inventory.json')}
        for module in modules:
            paths.update(_paths(module).values())
        _members(destination, paths)
        manifest = load(destination / 'inventory.json')
        if (set(manifest) != {'compiler', 'sysroot', 'inputs', 'build', 'roles', 'sources', 'live'} or
                manifest['live'] != live or
                manifest['inputs'] != self.inputs or
                manifest['build'] != self.build_record(modules) or set(manifest['roles']) != set(modules)
                or any(not isinstance(manifest[key], str) or len(manifest[key]) != 64
                       or any(c not in '0123456789abcdef' for c in manifest[key])
                       for key in ('compiler', 'sysroot'))
                or (compiler is not None and manifest['compiler'] != compiler)
                or (sysroot is not None and manifest['sysroot'] != sysroot)):
            raise ValueError('retained module role inventory mismatch')
        if (manifest['sources'] != self._sources(changes) or
                {m: _roles(destination, m) for m in modules} != manifest['roles']):
            raise ValueError('retained module artifact or source substitution')
        if not changes:
            self.inventory = manifest['roles']
        return manifest['compiler'], manifest['sysroot']
