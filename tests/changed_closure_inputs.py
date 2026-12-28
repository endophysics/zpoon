"""Exercise native input invalidation and re-sealed omissions on the small real fixture."""
import argparse
from copy import deepcopy
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import changed_closure_fixture as fixture
import changed_closure as closure
import closure_manifest as manifest
import review_transport as transport


def native_header(work, base):
    # Lake does not know that the same flag text now includes different bytes.
    # Give the two clean oracles the same program and change just the header.
    root = work / 'header'
    fixture.initialize(root)
    lake = root / 'lean/lakefile.toml'
    lake.write_text('moreLeancArgs = ["-include", "table.h"]\n' + lake.read_text())
    header = root / 'lean/table.h'
    result = []
    for value in (19, 23):
        header.write_text('#include <lean/lean.h>\n'
                          f'#define lean_unsigned_to_nat(n) lean_unsigned_to_nat((n) == 9u ? {value}u : (n))\n')
        source = fixture.source(root)
        request = closure.Request(work / f'candidate-{value}', source, base=base, retained=True)
        try:
            closure.update(root, request, fixture.LIBRARY, fixture.WORKERS, targets=fixture.TARGETS,
                           providers=fixture.PROVIDERS, isolated_fixture=True)
        except ValueError as error:
            refusal = str(error)
            fixture.require(not isinstance(error, closure.UnresolvedClosure) and
                            'compiler option (package): moreLeancArgs' in refusal,
                            'unsafe Lake fallback or unrelated refusal: ' + refusal)
        else:
            raise AssertionError('undeclared compiler header was eligible for reuse')
        clean = work / f'clean-{value}'
        shutil.copytree(root, clean, ignore=shutil.ignore_patterns('.lake'))
        argv = ['lake', *closure.BUILD_FLAGS, 'build', 'second']
        build = subprocess.run(argv, cwd=clean / 'lean', capture_output=True, timeout=90, check=True)
        binary = clean / 'lean/.lake/build/bin/second'
        observed = fixture.observe(clean, ['second'], [value], clean / 'runtime')['second']
        architecture = subprocess.check_output(['file', '-b', str(binary)], text=True).strip()
        result.append(dict(source=source, header=header.read_text(), lakefile=transport.digest(lake),
                           refusal=refusal, cleanBuild=dict(argv=argv, cwd=str(clean / 'lean'), exit=build.returncode,
                           stdout=build.stdout.decode(), stderr=build.stderr.decode()),
                           architecture=architecture, execution=observed))
    first, last = result
    fixture.require(first['lakefile'] == last['lakefile'] and first['source'] != last['source'] and
                    first['execution']['binary'] != last['execution']['binary'], 'header control did not separate')
    return result


def omissions(work, base):
    path, pin = base
    _, _, _, store = manifest.read(path, pin, require_retained=True)
    cases = {}
    for label in ('lean-source', 'registered-source', 'generated-C-family', 'generated-C', 'generated-object',
                  'provider-object', 'object-trace', 'provider-input'):
        record = manifest.read_manifest(path, pin)
        native = record['build']['native']
        if label in ('lean-source', 'registered-source'):
            table = record['retained']
            remove = [p for p in table if p.endswith('.lean' if label == 'lean-source' else '/provider.c')]
        elif label == 'provider-input':
            table = native['inputs']
            remove = list(table)
        elif label == 'provider-object':
            table = native['products']
            remove = ['workspace/' + native['registration']['output']]
        else:
            table = native['products']
            suffix = {'generated-C-family': '', 'generated-C': '.c',
                      'generated-object': '.c.o.export', 'object-trace': '.trace'}[label]
            remove = [p for p in table if '/ir/' in p and p.endswith(suffix)]
        fixture.require(remove, 'no material to omit: ' + label)
        for name in remove:
            if isinstance(table, list):
                table.remove(name)
            else:
                del table[name]
        if label == 'provider-input':
            native['key'] = closure.digest(dict(context=record['context']['build'], target='native',
                registration=native['registration'], audit_inputs=record['audit']['worker:Zcash.Native']['files'],
                native_inputs=table))
        changed = store.path / (label + '.json')
        fixture.write(changed, record)
        seal = transport.digest(changed)
        fixture.require(seal != pin, 'unchanged malformed manifest')
        result = dict(removed=remove, seal=seal)
        for mode in ('verify', 'pack'):
            try:
                if mode == 'verify':
                    manifest.read(changed, seal, require_retained=True)
                else:
                    manifest.pack(changed, seal, work / (label + '.tar.xz'))
            except ValueError as error:
                message = str(error)
                expected = {'lean-source': 'missing retained source inputs: workspace/lean/Zcash/',
                            'registered-source': 'missing retained source inputs: workspace/lean/provider.c',
                            'provider-object': 'missing registered native provider product: native',
                            'provider-input': 'incomplete or undeclared native provider inputs: native'}
                fixture.require(expected.get(label, 'incomplete or undeclared linked products: native') in message,
                                'wrong rejection boundary: ' + message)
                result[mode] = message
            else:
                raise AssertionError(mode + ' accepted ' + label)
        cases[label] = result
    return cases


def coupled(directory, work, base):
    """Change both the declaration of what is needed and the inferred inventory."""
    warm = directory / 'warm/closure' / manifest.MANIFEST
    original = manifest.read_manifest(warm, transport.load(directory / 'cases.json')['warm']['closure'])
    prior = manifest.read_manifest(*base)
    store = manifest.Objects(work, base=manifest.Objects(base[0].parent))
    failures = {}

    def refuse(label, record, reason):
        for key, row in record['audit'].items():
            roots = fixture.LIBRARY if key == 'library' else [key.split(':', 1)[1]]
            row['key'] = closure.digest(dict(context=record['context']['audit'], roots=roots, files=row['files']))
        for name, row in record['build'].items():
            module = record['selection']['targets'][name]
            files = record['audit']['worker:' + module]['files']
            row['key'] = closure.digest(dict(context=record['context']['build'], target=name,
                registration=row['registration'], audit_inputs=files, native_inputs=row['inputs']))
        for scope in ('audit', 'build'):
            for key, state in manifest.selection(prior[scope], record[scope]).items():
                record['metrics']['selection'][scope][key]['status'] = state
        path = work / (label + '.json')
        fixture.write(path, record)
        seal = transport.digest(path)
        try:
            manifest.read(path, seal, base=base[0], base_seal=base[1], require_retained=True)
        except ValueError as exc:
            fixture.require(reason in str(exc), f'{label} failed for wrong reason: {exc}')
            failures[label] = {'seal': seal, 'refusal': str(exc)}
        else:
            raise AssertionError('coupled downgrade was accepted: ' + label)

    record = deepcopy(original)
    library = record['audit']['library']
    group = deepcopy(store.get(library['object']))
    module = deepcopy(store.get(group['modules']['Zcash.Proof']))
    del module['module']['is_module']
    group['modules']['Zcash.Proof'] = store.put(module)
    library['object'] = store.put(group)
    for path in manifest.module_paths('Zcash.Proof', True)[1]:
        if not path.endswith('.olean'):
            del library['files'][path]
            record['retained'].remove(path)
    refuse('module-downgrade', record, 'source and compiled module mode differ: Zcash.Proof')

    record = deepcopy(original)
    native = record['build']['native']
    source, obj = manifest.provider_paths(native['registration'])
    native['registration'] = None
    del native['inputs'][source], native['products'][obj]
    record['retained'].remove(source)
    refuse('erased-provider', record, 'provider or target contradicts registered Lake executable: native')

    for field, boundary in [('configuration', 'incomplete compiler configuration'), ('tools', 'compiler inventory')]:
        record = deepcopy(original)
        for context in record['context'].values():
            context[field] = {}
        refuse('erased-' + field, record, boundary)
    return failures


def run(directory, output):
    pin = transport.load(directory / 'cases.json')['base']['compact']
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp).resolve()
        shutil.copytree(directory / 'base/compact', work / 'base')
        base = (work / 'base' / manifest.MANIFEST, pin)
        result = dict(base=pin, coupled=coupled(directory, work, base), omissions=omissions(work, base),
                      header=native_header(work, base))
        fixture.write(output, result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixture', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    run(args.fixture.resolve(), args.output.resolve())
