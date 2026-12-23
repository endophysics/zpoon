"""Read the maintained subset of Lean 4.37.1's Module.header, never the command body.

Project module paths use ordinary identifier components. Reject escaping or
partial paths rather than silently dropping an edge. Positions index Python text.
"""
from dataclasses import dataclass
from pathlib import Path
import re

if __package__:
    from .lean_artifacts import dependency_selected
else:
    from lean_artifacts import dependency_selected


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


def private_imports(package: Path, roots) -> list[str]:
    """Only for kernel audits. Lean 'import all A' does not follow A's public
    imports with private access. Declare every project edge the audit needs so
    Lake also tracks changes to private proofs and implementations.
    """
    seen = set()
    dependency = {}
    if dependency_selected(package):
        if __package__:
            from .ethlib_dependency import modules
        else:
            from ethlib_dependency import modules
        dependency = modules(package)

    def visit(module):
        prefix = module.partition('.')[0]
        if prefix in ('Init', 'Lean', 'Std'):
            return
        if prefix not in ('Tests', 'Zcash', 'EthLib'):
            raise ValueError('unapproved import root: ' + module)
        if module in seen:
            return
        seen.add(module)
        if prefix == 'EthLib':
            if module not in dependency:
                raise ValueError('missing pinned dependency module: ' + module)
            path = dependency[module]
            if path != package.absolute() / 'ethlib' / (module.replace('.', '/') + '.lean'):
                raise ValueError('foreign dependency module: ' + module)
        else:
            path = package.joinpath(*module.split('.')).with_suffix('.lean')
        if path.is_symlink() or not path.is_file() or path.absolute() != path.resolve():
            raise ValueError('missing or indirect module source: ' + module)
        for edge in read_header(path.read_text(encoding="utf-8")).imports:
            visit(edge.module)

    for root in roots:
        visit(root)
    return [f'import all {module}' for module in sorted(seen)]
