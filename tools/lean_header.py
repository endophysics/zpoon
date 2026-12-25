"""Read the maintained subset of Lean 4.37.1's Module.header, never the command body.

Project module paths use ordinary identifier components. Reject escaping or
partial paths rather than silently dropping an edge. Positions index Python text.
"""
from dataclasses import dataclass
from pathlib import Path
import re

if __package__:
    from .lean_artifacts import CORE_MODULES, PACKAGE_MODULES, PROJECT_MODULES, RETIRED_MODULES, package_source_root, source_workspace
else:
    from lean_artifacts import CORE_MODULES, PACKAGE_MODULES, PROJECT_MODULES, RETIRED_MODULES, package_source_root, source_workspace


@dataclass(frozen=True)
class Import:
    module: str
    exported: bool
    meta: bool
    import_all: bool
    start: int
    end: int


@dataclass(frozen=True)
class Header:
    is_module: bool
    imports: tuple[Import, ...]
    end: int
    prelude: bool


_WORD = re.compile(r"[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*")


def _space(text, pos):
    while pos < len(text):
        if text[pos] in ' \t\n\r':
            pos += 1
        elif text.startswith('--', pos):
            end = text.find('\n', pos)
            pos = len(text) if end < 0 else end + 1
        elif text.startswith('/-', pos) and not text.startswith(('/--', '/-!'), pos):
            depth = 1
            pos += 2
            while depth:
                if pos >= len(text):
                    raise ValueError('unterminated Lean header comment')
                if text.startswith('/-', pos):
                    depth += 1
                    pos += 2
                elif text.startswith('-/', pos):
                    depth -= 1
                    pos += 2
                else:
                    pos += 1
        else:
            break
    return pos


def read_header(text: str) -> Header:
    pos = 0

    def take(keyword):
        nonlocal pos
        start = _space(text, pos)
        word = _WORD.match(text, start)
        if not word or word[0] != keyword:
            return False
        pos = word.end()
        return True

    module = take('module')
    prelude = take('prelude')
    imports = []
    while True:
        end = pos
        start = _space(text, pos)
        public = take('public')
        meta = take('meta')
        if not take('import'):
            # Modifiers can also start commands such as public section.
            probe = _space(text, pos)
            while (word := _WORD.match(text, probe)) and word[0] in ('public', 'meta'):
                probe = _space(text, word.end())
            word = _WORD.match(text, probe)
            if (public or meta) and word and word[0] == 'import':
                raise ValueError('unsupported Lean import modifiers')
            return Header(module, tuple(imports), end, prelude)
        all_ = take('all')
        if (public or meta or all_) and not module:
            raise ValueError('modified Lean import without module')
        if all_ and public:
            raise ValueError('public import all is not supported by Lean')
        name = _WORD.match(text, _space(text, pos))
        if not name or (name.end() < len(text) and text[name.end()] not in ' \t\r\n' and
                        not text.startswith(('--', '/-'), name.end())):
            raise ValueError('unsupported Lean module name in header')
        pos = name.end()
        # Only one module per import. Do not truncate a same-line module list.
        after = _space(text, pos)
        extra = _WORD.match(text, after)
        if extra and '.' in extra[0] and '\n' not in text[pos:after]:
            raise ValueError(f'unsupported trailing module name: {extra[0]}')
        imports.append(Import(name[0], public or not module, meta, all_, start, pos))


class ModuleSources:
    """Resolve source edges from their designated owner, never from ambient Lake roots."""

    def __init__(self, package: Path, *, source_only: bool = False):
        self.package = package
        self.locked = source_workspace(package, source_only=source_only)

    def locate(self, module: str) -> Path | None:
        if not _WORD.fullmatch(module):
            raise ValueError('invalid Lean module name: ' + module)
        prefix = module.partition('.')[0]
        relative = Path(*module.split('.')).with_suffix('.lean')
        if prefix in PROJECT_MODULES:
            base = self.package / PROJECT_MODULES[prefix]
        elif prefix in CORE_MODULES:
            base = None
        elif self.locked and prefix in PACKAGE_MODULES:
            base = package_source_root(self.package, PACKAGE_MODULES[prefix])
        else:
            raise ValueError('unapproved import root: ' + module)

        for root in (self.package, self.package / 'vendor'):
            shadow = root / relative
            if root != base and (shadow.exists() or shadow.is_symlink()):
                raise ValueError('shadowing module source: ' + str(shadow))
        if base is None:
            return None
        path = base / relative
        if not path.is_file() or path.absolute() != path.resolve():
            raise ValueError('missing or indirect module source: ' + module)
        return path


def imports_from(header: Header, module: str):
    """Apply the no-test-import and one-way vendor/dependency boundaries."""
    prefix = module.partition('.')[0]
    for edge in header.imports:
        target = edge.module.partition('.')[0]
        if target == 'Tests' and prefix != 'Tests':
            raise ValueError(f'test dependency: {module} imports {edge.module}')
        if target in RETIRED_MODULES:
            raise ValueError(f'retired Lean source dependency: {module} imports {edge.module}')
        if ((prefix in PACKAGE_MODULES and target in PROJECT_MODULES) or
                (PROJECT_MODULES.get(prefix) == 'vendor' and target == 'Zcash')):
            raise ValueError(f'upward Lean source dependency: {module} imports {edge.module}')
        yield edge.module


def private_imports(package: Path, roots, *, source_only: bool = False) -> list[str]:
    """Declare the transitive private import edges needed by kernel audits."""
    sources = ModuleSources(package, source_only=source_only)
    seen = set()

    def visit(module):
        if module in seen:
            return
        path = sources.locate(module)
        if path is None:
            return
        seen.add(module)
        for dependency in imports_from(read_header(path.read_text(encoding='utf-8')), module):
            visit(dependency)

    for root in roots:
        visit(root)
    return [f'import all {module}' for module in sorted(seen)]
