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
import shutil
import subprocess
import tomllib

from lean_artifacts import module_files
from lean_header import read_header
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


class Closure:
    def __init__(self, root, roots, directory):
        self.root = (Path(root) / 'lean').resolve()
        self.directory = None if directory is None else Path(directory).resolve()
        self.graph = {}
        self.order = []
        self.sources = {}
        active = set()

        def visit(module):
            if module in self.graph:
                return
            if module in active:
                raise ValueError('cyclic source imports: ' + module)
            active.add(module)
            source = self.root / (module.replace('.', '/') + '.lean')
            if source.is_symlink() or not source.is_file() or source.absolute() != source.resolve():
                raise ValueError('missing project module source: ' + module)
            content = source.read_bytes()
            self.sources[module] = sha256(content).hexdigest()
            header = read_header(content.decode())
            if not header.is_module:
                raise ValueError('module header required: ' + str(source))
            deps = []
            for imp in header.imports:
                if imp.module.startswith(('Zcash.', 'Tests.')) or imp.module in ('Zcash', 'Tests'):
                    if imp.module not in deps:
                        deps.append(imp.module)
                        visit(imp.module)
                elif imp.module.split('.')[0] not in ('Init', 'Lean', 'Std'):
                    raise ValueError('unapproved import root: ' + imp.module)
            active.remove(module)
            self.graph[module] = deps
            self.order.append(module)

        for root_module in roots:
            visit(root_module)
        # FeesProfile embeds the reviewed profile with include_str relative to
        # the Lean source. The pristine and mutated roots share a fresh parent.
        self.inputs = {}
        if 'Zcash.Runtime.FeesProfile' in self.graph:
            name = 'profiles/configured-regtest-nu7.json'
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
            shutil.copyfile(self.root / relative, target)
            self.compile(target, self.directory, self.env)
        self.inventory = self.capture(self.directory, self.order)
        self.check(self.directory, self.inventory)

    @staticmethod
    def relative(module):
        return module.replace('.', '/') + '.lean'

    @staticmethod
    def name(relative):
        return str(relative).removesuffix('.lean').replace('/', '.')

    def compile(self, source, directory, env):
        out = source.with_suffix('.olean')
        command = [str(self.lean), '-R', str(directory), '-o', str(out), str(source)]
        result = subprocess.run(command, cwd=self.root, env=env, capture_output=True, timeout=180)
        if result.returncode:
            raise ValueError('pristine closure compilation failed: ' + str(source) + '\n' +
                             result.stdout.decode() + result.stderr.decode())
        self.capture(directory, [self.name(source.relative_to(directory))])

    @staticmethod
    def capture(directory, modules):
        directory = Path(directory).resolve()
        result = {}
        for module in modules:
            base = Path(directory) / (module.replace('.', '/') + '.olean')
            roles = {}
            for role, path in module_files(base).items():
                if (path.is_symlink() or not path.is_file() or path.absolute() != path.resolve()
                        or path.stat().st_nlink != 1):
                    raise ValueError('missing module artifact ' + str(path))
                roles[role] = _file_hash(path)
            result[module] = roles
        return result

    def affected(self, changed, roots):
        changed = set(changed)
        needed = set()
        def visit(module):
            if module in needed:
                return
            needed.add(module)
            for dep in self.graph[module]:
                visit(dep)
        for module in roots:
            visit(module)
        affected = set(changed)
        for module in self.order:
            if any(dep in affected for dep in self.graph[module]):
                affected.add(module)
        if not changed <= needed:
            raise ValueError('mutation is not in selected root closure')
        return [module for module in self.order if module in needed and module in affected]

    def overlay(self, directory, modules):
        directory = Path(directory)
        shutil.copytree(self.directory, directory)
        if self.capture(directory, self.order) != self.inventory:
            raise ValueError('pristine module artifact substitution')
        for module in modules:
            for path in module_files(directory / (module.replace('.', '/') + '.olean')).values():
                path.unlink()
        expected = {module: roles for module, roles in self.inventory.items() if module not in modules}
        return {**self.env, 'LEAN_PATH': str(directory)}, expected

    def check(self, directory, expected, changes=None):
        directory = Path(directory).resolve()
        for name, digest in self.inputs.items():
            profile = directory.parent / name
            if (not profile.is_file() or profile.resolve() != profile or profile.stat().st_nlink != 1
                    or _file_hash(profile) != digest):
                raise ValueError('missing or substituted embedded profile')
        changes = changes or {}
        for module in self.order:
            source = Path(directory) / self.relative(module)
            wanted = sha256(changes[module].encode()).hexdigest() if module in changes else self.sources[module]
            if (source.is_symlink() or not source.is_file() or source.absolute() != source.resolve()
                    or _file_hash(source) != wanted):
                raise ValueError('module source substitution: ' + module)
        if self.capture(directory, expected) != expected:
            raise ValueError('module artifact substitution')
        for module in set(self.order) - expected.keys():
            for path in module_files(Path(directory) / (module.replace('.', '/') + '.olean')).values():
                if path.exists() or path.is_symlink():
                    raise ValueError('stale module artifact: ' + str(path))

    def discard(self, directory, module):
        for path in module_files(Path(directory) / (module.replace('.', '/') + '.olean')).values():
            path.unlink(missing_ok=True)

    def produced(self, directory, expected, module):
        if module in expected:
            raise ValueError('module was not invalidated: ' + module)
        expected.update(self.capture(directory, [module]))

    def retain(self, directory, destination, modules, expected):
        directory = Path(directory).resolve()
        destination = Path(destination)
        destination.mkdir()
        selected = {module: expected[module] for module in modules}
        if self.capture(directory, modules) != selected:
            raise ValueError('artifact substitution before retention')
        for module in modules:
            source = module_files(Path(directory) / (module.replace('.', '/') + '.olean'))
            target = module_files(destination / (module.replace('.', '/') + '.olean'))
            for role in source:
                target[role].parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source[role], target[role])
        manifest = {'compiler': self.compiler, 'sysroot': self.sysroot,
                    'inputs': self.inputs, 'build': self.build_record(modules), 'roles': selected, 'sources': {
            module: _file_hash(Path(directory) / self.relative(module))
            for module in modules}}
        (destination / 'inventory.json').write_text(json.dumps(manifest, sort_keys=True) + '\n')

    @staticmethod
    def build_record(modules):
        return {'modules': list(modules),
                'argv': ['<selected-lean>', '-R', '<artifact-root>', '-o',
                         '<artifact-root>/<module>.olean', '<artifact-root>/<module>.lean']}

    def verify_retained(self, destination, modules, changes=None, compiler=None, sysroot=None):
        destination = Path(destination)
        if destination.is_symlink() or not destination.is_dir():
            raise ValueError('missing retained module artifacts')
        destination = destination.resolve()
        manifest = load(destination / 'inventory.json')
        if (set(manifest) != {'compiler', 'sysroot', 'inputs', 'build', 'roles', 'sources'} or
                manifest['inputs'] != self.inputs or
                manifest['build'] != self.build_record(modules) or set(manifest['roles']) != set(modules)
                or any(not isinstance(manifest[key], str) or len(manifest[key]) != 64
                       or any(c not in '0123456789abcdef' for c in manifest[key])
                       for key in ('compiler', 'sysroot'))
                or (compiler is not None and manifest['compiler'] != compiler)
                or (sysroot is not None and manifest['sysroot'] != sysroot)):
            raise ValueError('retained module role inventory mismatch')
        changes = changes or {}
        sources = {module: (sha256(changes[module].encode()).hexdigest() if module in changes else
                            _file_hash(self.root / self.relative(module))) for module in modules}
        if manifest['sources'] != sources or self.capture(destination, modules) != manifest['roles']:
            raise ValueError('retained module artifact or source substitution')
        paths = {'inventory.json'}
        for module in modules:
            for path in module_files(Path(module.replace('.', '/') + '.olean')).values():
                paths.add(path.as_posix())
        actual = {p.relative_to(destination).as_posix() for p in destination.rglob('*') if p.is_file()}
        if actual != paths or any(p.is_symlink() for p in destination.rglob('*')):
            raise ValueError('retained module artifact inventory mismatch')
        return manifest['compiler'], manifest['sysroot']
