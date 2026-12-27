"""Bind the actual elaborated Sapling GroupHash proofs to scoped Lake artifacts."""
from pathlib import Path
import sys

import vectors as v

ROOT = Path(__file__).resolve().parents[2]
PREFIX = 'Zcash.Primitives.Jubjub.GroupHash'
MODULES = [PREFIX, PREFIX + '.SignatureBases', PREFIX + '.Generators',
           'Zcash.Primitives.RedJubjub.Protocol', 'Zcash.Pools.Sapling.Statement.ProtocolBases',
           'Zcash.Validation.Historical.RedJubjub.Protocol']
ORDINARY = {'propext', 'Classical.choice', 'Quot.sound'}
PROJECTION = ('axioms', 'home_module', 'compiler', 'kind', 'integrity_violations',
              'exported', 'visibility', 'proof_term_hash')

def first_party(name):
    return name.startswith(('Zcash.', '_private.Zcash.'))

def proof_edges(row):
    return sorted({n for n in row.get('proof_dependencies', []) if first_party(n)})

def project(row):
    return {k: row[k] for k in PROJECTION if k in row} | {
        'semantic_dependencies': row['dependencies']['owned'], 'proof_dependencies': proof_edges(row)}


def focused_export(root):
    import integrity

    export = integrity.export_environment(root, MODULES)
    v.require(not export['integrity_violations'], 'scoped exporter found integrity violations')
    declarations = {r['name_text']: r for r in export['declarations']}
    selected = {n for n, r in declarations.items() if r['home_module'] in MODULES}
    closure = set(selected)
    pending = list(closure)
    for name in pending:
        row = declarations[name]
        v.require(set(row['axioms']) <= ORDINARY and not row['integrity_violations'],
                  'new trust in elaborated closure: ' + name)
        for dependency in (*row['dependencies']['owned'], *proof_edges(row)):
            if dependency not in closure:
                closure.add(dependency)
                pending.append(dependency)
    owned = sorted(r['module'] for r in export['modules'] if r['module'].startswith('Zcash.'))
    integrity.verify_artifact_groups(root, owned)
    from sdk import digest
    from lean_artifacts import module_files
    artifacts = {}
    for name in owned:
        path = root / 'lean/.lake/build/lib/lean' / Path(name.replace('.', '/')).with_suffix('.olean')
        artifacts[name] = {k: digest(p) for k, p in (module_files(path) | {'.trace': path.with_suffix('.trace')}).items()}
    return {'toolchain': export['toolchain'], 'modules': export['modules'], 'roots': MODULES,
            'artifacts': artifacts,
            'roots_selected': {n: declarations[n] for n in sorted(selected)},
            'closure': {n: project(declarations[n]) for n in sorted(closure)}}


if __name__ == '__main__':
    sys.stdout.buffer.write(v.wire(focused_export(ROOT)))
