"""Compose selected source owners into one local mutation unit.

Each original command body is isolated in a section; local imports are replaced
by earlier selected bodies, never by a cached pristine owner. External imports
retain their modifiers and receive a meta import for interpreted execution.
"""
import re

from lean_header import read_header


def _scopes(text):
    # Mask comments and strings before recognizing line-leading scope commands.
    out = list(text)
    i = 0
    depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                out[i:i+2] = '  '; depth += 1; i += 2
            elif text.startswith('-/', i):
                out[i:i+2] = '  '; depth -= 1; i += 2
            else:
                if text[i] != '\n': out[i] = ' '
                i += 1
        elif string:
            if text[i] == '\\':
                out[i] = ' '; i += 1
                if i < len(text): out[i] = ' '; i += 1
            elif text[i] == '"':
                out[i] = ' '; string = False; i += 1
            else:
                if text[i] != '\n': out[i] = ' '
                i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end < 0: end = len(text)
            out[i:end] = ' ' * (end-i); i = end
        elif text.startswith('/-', i):
            out[i:i+2] = '  '; depth = 1; i += 2
        elif text[i] == '"':
            out[i] = ' '; string = True; i += 1
        else:
            i += 1
    if depth or string:
        raise ValueError('unterminated comment or string in composition body')
    stack = []
    pattern = re.compile(r'^\s*(?:@\[expose\]\s+)?(?:(?:public|private|noncomputable)\s+)?(namespace|section|end)\b(?:[ \t]+([\w.]+))?', re.M)
    for match in pattern.finditer(''.join(out)):
        kind, name = match.groups()
        if kind != 'end':
            stack.append((kind, name))
        else:
            if not stack:
                raise ValueError('unmatched end in composition body')
            opened, expected = stack.pop()
            if name and name != expected:
                raise ValueError(f'mismatched scope end {name}: {expected}')
    if any(kind != 'section' for kind, _ in stack):
        raise ValueError('unclosed namespace in composition body')
    return len(stack)


def compose(parts, modules, owner, *, extra_imports=(), external_local=False):
    selected = {owner + name for name in modules if name != 'Probe'}
    imports = set(extra_imports)
    bodies = []
    available = set()
    for name in modules:
        text = parts[name]
        header = read_header(text)
        if not header.is_module:
            raise ValueError(f'{name}: module header required')
        if header.prelude:
            raise ValueError(f'{name}: prelude cannot be composed')
        ordinary = {item.module for item in header.imports if not item.meta}
        for item in header.imports:
            if item.module.startswith(owner):
                if item.module in selected:
                    if item.module not in available:
                        raise ValueError(f'{name}: local dependency not yet composed: {item.module}')
                    if item.import_all or (item.meta and item.module not in ordinary):
                        raise ValueError(f'{name}: unsupported local phase or import all: {item.module}')
                    continue
                if not external_local:
                    raise ValueError(f'{name}: local dependency not selected: {item.module}')
            imports.add(('public ' if item.exported else '') + ('meta ' if item.meta else '') +
                        'import ' + ('all ' if item.import_all else '') + item.module)
            if not item.meta and not item.import_all:
                imports.add('meta import ' + item.module)
        body = text[header.end:]
        bodies.extend(['section', body, *(['end'] * _scopes(body)), 'end'])
        available.add(owner + name)
    return '\n'.join(['module', *sorted(imports), *bodies, ''])


def add_import(text, module, *, meta=False):
    header = read_header(text)
    if not header.is_module:
        raise ValueError('generated unit is not a module')
    return text[:len('module')] + '\n' + ('meta ' if meta else '') + 'import ' + module + text[len('module'):]
