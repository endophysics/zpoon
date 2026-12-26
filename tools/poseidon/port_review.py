#!/usr/bin/env python3
"""Reconsume fresh NU8 port receipts, not an execution of Lean or the SDK."""

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT/'tools'), str(ROOT/'tools/ironwood')]

from ironwood.audit import ORDINARY, inventory
from lean_artifacts import PACKAGE_MODULES, PROJECT_MODULES, checked_lean_toolchain, module_files, require_package
from poseidon import controls, evidence
from public_consumer import dependency_directory, scan_target
from review_transport import digest, load, require

CORE = ('Zcash.Primitives.Poseidon', 'Zcash.Pools.Orchard.Nullifier', 'Zcash.Pools.Orchard.Statement.Ironwood.Poseidon',
        'Zcash.Chain.Historical.Ironwood.Poseidon', 'Tests.PoseidonProbe')
CLAIMS = {
    'poseidon-schedule': 'Zcash.Primitives.Poseidon.hash_schedule',
    'poseidon-field-bytes': 'Zcash.Primitives.Poseidon.hashBytes_readback',
    'concrete-nullifier-bytes': 'Zcash.Pools.Orchard.Nullifier.deriveBytes_readback',
    'concrete-nullifier-statement': 'Zcash.Pools.Orchard.Nullifier.derive_eq',
    'poseidon-compatible': 'Zcash.Pools.Orchard.Statement.Ironwood.poseidonCompatible',
    'concrete-nullifier-action': 'Zcash.Pools.Orchard.Statement.Ironwood.concreteNullifier',
    'accepted-concrete-nullifier': 'Zcash.Validation.Historical.Ironwood.FormalUse.poseidonAlternatives',
    'installed-concrete-nullifier': 'Zcash.Chain.Historical.Lifecycle.composePoseidon',
}
HEX = re.compile(r'[a-f0-9]{64}')
CLIENTS = {'focused_client': 'examples/public/FocusedClient.lean', 'poseidon_client': 'examples/public/PoseidonClient.lean',
           'HistoricalPoseidon': 'examples/downstream/HistoricalPoseidon.lean'}
PORTS = {
    'lean/lakefile.toml', 'lean/lake-manifest.json', 'lean/lean-toolchain', 'toolchains.lock.toml',
    'requirements/model.json', 'requirements/current-contract.json', 'tools/ironwood/locks/sources.json',
    'tools/ironwood/locks/first-party-axioms.json', 'tools/poseidon/native/Cargo.toml',
    'tools/poseidon/native/Cargo.lock', 'tools/poseidon/native/src/main.rs',
}


def info(path):
    return {'sha256': digest(path), 'bytes': path.stat().st_size}


def artifact(row):
    return (set(row) == {'sha256', 'bytes'} and HEX.fullmatch(row['sha256']) and
            type(row['bytes']) is int and row['bytes'] > 0)


def audits(receipts):
    endpoints, summary = {}, {}
    for name in ('Poseidon', 'PoseidonBridge'):
        log = receipts/'audit'/f'{name}.log'
        require(log.is_file(), f'missing private audit prerequisite: {name}')
        actual, sources = inventory(log.read_text(encoding='utf-8'), ROOT, name, None)
        require(actual == load(ROOT/'tools/ironwood/locks'/f'{name}.json') and
                sources == load(receipts/'audit'/f'{name}.sources.json'), 'foreign private audit source or build: ' + name)
        deps = {axiom for _, _, _, axioms in actual['endpoints'] for axiom in axioms if axiom not in ORDINARY}
        require((name == 'Poseidon') == (not deps), 'arithmetic/imported certificate separation')
        if name == 'Poseidon':
            require(not any(m.startswith(('Zcash.Primitives.Ironwood', 'Ironwood.Snark', 'Ironwood.Circuits.Action'))
                            for m in sources), 'isolated arithmetic import closure')
        summary[name] = {'endpoints': len(actual['endpoints']), 'nativeRoots': sorted(deps),
                         'privateRows': actual['runtime']['count'], 'lowerings': len(actual['lowerings'])}
        endpoints.update({n: set(axioms)-ORDINARY for n, _, _, axioms in actual['endpoints']})
    authored = load(ROOT/'requirements/model.json')
    local = next(r for r in authored['rules'] if r['id'] == 'rule:orchard:action-statement-semantics')
    selected = {c['id'].removeprefix('claim:orchard:'): c['declaration'] for c in local['claims'] if
                c['id'].removeprefix('claim:orchard:') in CLAIMS}
    require(selected == CLAIMS and set(selected.values()) <= endpoints.keys(), 'scoped authored contract endpoint set')
    certificate = load(ROOT/'tools/ironwood/locks/first-party-axioms.json')
    require(all(endpoints[n] == set(certificate.get(n, [])) for n in selected.values()),
            'unselected certificate trust for contract endpoint')
    return summary


def runs(receipts, original):
    expected = load(original/'sdk-arithmetic.json')
    arithmetic = receipts/'arithmetic'
    for variant in ('lean-interpreted', 'lean-compiled', 'native'):
        require(load(arithmetic/(variant+'.json')) == expected, f'{variant}: exact ordered positive/negative case inventory')
    for variant in ('lean-rounds', 'lean-rounds-compiled'):
        require(load(arithmetic/(variant+'.json')) == load(original/'lean-rounds.json'), f'{variant}: exact round cuts')
    require(load(arithmetic/'native-parameters.json') == load(original/'sdk-parameters.json'), 'native parameter profile')
    inputs = load(original/'arithmetic-input.json')
    require(load(arithmetic/'input.json') == inputs, 'wrong dependent native input')
    changed = receipts/'controls'
    record = load(changed/'controls.json')
    contexts, _, openings = evidence.source_material(original)
    observed = load(original/'sdk-openings.json')
    require(record['source'] == controls.source_controls(original, contexts, openings, observed),
            'indexed lifecycle source challenges')
    positives = {row['case']: row['value'] for row in expected}
    profiles = controls.profile_controls(load(changed/'altered-arithmetic.json'), positives, load(original/'controls.json'))
    require(record['implementation'] == profiles | {'swapped-key-input': {
        'result': 'behavioral mismatch', 'original': positives['key-first'], 'swapped': positives['swapped']}},
        'changed profile roster or unchanged reference case')
    bridge = (ROOT/'lean/Zcash/Pools/Orchard/Statement/Ironwood/Poseidon.lean').read_text(encoding='utf-8')
    closed, unagreed = controls.compatibility_clients(bridge)
    without, caller = unagreed.rsplit('\nexample ', 1)
    repaired = without + '\nexample ' + caller.replace('(other : Primitives) :',
                 f'(other : Primitives) (agree : {controls.PROFILE}) :').replace(
                 ':= poseidonCompatible other', ':= poseidonCompatible other agree')
    good = ('unchanged-arithmetic', 'unchanged-bridge', 'closed-client', 'explicit-agreement-client')
    for name, source in [('closed-client', closed), ('poseidonCompatible', unagreed), ('explicit-agreement-client', repaired)]:
        require((changed/(name+'.lean')).read_text(encoding='utf-8') == source, 'foreign compiler control: ' + name)
    for name in good:
        require(not any(row['severity'] == 'error' for row in load(changed/(name+'.diagnostics.json'))),
                'missing successful compiler control: ' + name)
    diagnostics = load(changed/'poseidonCompatible.diagnostics.json')
    line = len(unagreed.splitlines())
    require(record['proofs'] == {key: {'result': 'elaborated'} for key in
            ('arithmetic', 'bridge', 'closed-client', 'explicit-agreement-client')} | {
            'reintroduced-agreement-premise': {'result': 'proof rejection', 'theorem': 'poseidonCompatible', 'line': line}},
            'incomplete compiler control positives or selected refusal')
    require(len(diagnostics) == 1 and diagnostics[0]['severity'] == 'error' and diagnostics[0]['kind'] == '[anonymous]' and
            diagnostics[0]['pos'] == {'line': line, 'column': unagreed.splitlines()[-1].index('poseidonCompatible other')},
            'missing-premise compiler rejection did not reach the caller')
    return {'caseCount': len(expected), 'roundCuts': len(load(original/'lean-rounds.json')), 'implementationControls': len(profiles)+1,
            'compilerPositives': len(good), 'compilerNegatives': 1, 'sourceControls': len(record['source'])}


def consumers(receipts, source_selection):
    rows = load(receipts/'clients.json')
    require(len(rows) == len(CLIENTS) and {row['target'] for row in rows} == CLIENTS.keys(), 'exact external client roster')
    library = ROOT/'lean'
    response = {}
    for row in rows:
        name, module = row['target'], row['client']
        path = ROOT/CLIENTS[name]
        require(path.stem == module and row['revision'] == source_selection['consumerRevision'], 'foreign external Git client')
        dependency_directory(row['manifest'], git_url='file:///producer/checkout', revision=row['revision'])
        require(row['package_inputs'] == {n: digest(library/n) for n in ('lakefile.toml', 'lean-toolchain', 'lake-manifest.json')},
                'foreign external package configuration')
        checked_lean_toolchain(ROOT, row['toolchain_version'])
        graph = scan_target(path, library, name)
        for node in graph.values():
            del node['source']
        require(row['sources'] == graph, 'external consumer exact source graph')
        expected = [(importer, edge) for importer, node in sorted(graph.items()) for edge in node['imports']]
        bindings = row['bindings']
        require(len(bindings) == len(expected), 'external client complete resolved import inventory')
        seen = {}
        for (importer, edge), binding in zip(expected, bindings, strict=True):
            require(binding['importer'] == importer and all(binding[k] == v for k,v in edge.items()), 'foreign import binding')
            dependency = edge['module']; prefix = dependency.partition('.')[0]
            owner = 'package' if prefix in PROJECT_MODULES else PACKAGE_MODULES.get(prefix, 'toolchain')
            regions = binding['regions']
            require(binding['artifact_root'] == owner and HEX.fullmatch(binding['artifact_sha256']) and
                    all(HEX.fullmatch(v) for v in regions.values()), 'foreign import artifact')
            if dependency in graph:
                own_regions = set(module_files(Path('Module.olean'))) - {'.olean'} if graph[dependency]['module_header'] else set()
                require(regions.keys() == own_regions, 'missing private import companions: ' + dependency)
            observed = binding['artifact_sha256'], regions
            require(seen.setdefault(dependency, observed) == observed, 'inconsistent artifact/companions: ' + dependency)
        if name == 'poseidon_client':
            require(row['interpreted']['output'] == row['linked']['output'] ==
                    'ok: Orchard Poseidon, base-field wrap, and canonical byte rejection\n' and
                    artifact(row['actor']) and row['architecture'] == 'Mach-O 64-bit executable arm64',
                    'external interpreted and linked arithmetic observations or architecture')
        elif name == 'HistoricalPoseidon':
            require(HEX.fullmatch(row['olean_sha256']) and not graph[module]['module_header'], 'external historical proof body')
        else:
            require(HEX.fullmatch(row['executable_sha256']) and row['linked']['elapsed_ms'] >= 0 and graph[module]['module_header'],
                    'external module-system client')
        response[name] = {'sourceModules': len(graph), 'resolvedEdges': len(bindings), 'artifactGroups': len(seen)}
    return response


def check(receipts, original):
    selection = load(ROOT/'selection.json')
    require(set(selection['sourceInputs']) == PORTS and
            all(info(ROOT/k) == v for k,v in selection['sourceInputs'].items()), 'foreign scoped source/contract pins')
    require(load(ROOT/'requirements/current-contract.json')['digest'] == selection['baselineContract'], 'foreign baseline contract')
    require_package(ROOT/'lean')
    provenance = load(receipts/'provenance.json')
    checked_lean_toolchain(ROOT, provenance['compiler'])
    p = load(original/'manifest.json')
    excluded = load(receipts/'excluded-executables.json')
    require(excluded == load(receipts/'membership.json')['exclusions'] and
            {x['name'] for x in excluded} == {'probe', 'native', 'external'} and len(excluded) == 3,
            'missing or inconsistent excluded executable inventory')
    actors = {x['name']: x for x in excluded}
    require(all(row['architecture'] == 'Mach-O 64-bit executable arm64' and artifact(row['identity']) for row in excluded),
            'relabeled producer architecture or missing executable hash')
    require(provenance['lineage'] == {
            'originalExecution': p['source']['executionRevision'], 'originalReader': p['source']['revision'],
            'nativeRuntime': p['source']['executionRevision'], 'portRuntime': selection['checkpoint'],
            'portProof': selection['proofRevision'], 'portControls': selection['catalogRevision'],
            'externalClient': selection['consumerRevision']} and
            len({p['source']['executionRevision'], p['source']['revision'], selection['checkpoint'],
                 selection['proofRevision'], selection['catalogRevision']}) == 5,
            'foreign build or collapsed proof/runtime lineage')
    require(actors['native']['identity'] == p['executablesExcluded']['sdkObserver'], 'wrong retained SDK executable')
    # A fresh execution can use byte-identical linked arithmetic code.
    for key in ('Cargo.toml', 'Cargo.lock', 'src/main.rs'):
        path = Path('tools/poseidon/native')/key
        require(info(ROOT/path) == info(original/'source'/path), 'native source dependency changed: ' + key)
    groups = provenance['freshArtifacts']
    require(set(groups) == set(CORE), 'complete fresh-module artifact evidence')
    for m, group in groups.items():
        path = 'lean/' + m.replace('.', '/') + '.lean'
        require(group['source'] == info(ROOT/path) and artifact(group['trace']) and
                group['artifacts'].keys() == {'.olean'} and all(artifact(p) for p in group['artifacts'].values()),
                'foreign source, trace or private artifacts: ' + m)
    require(all(artifact(provenance[k]) for k in ('externalClientRawReport', 'externalLaunchLog',
                                                  'nativeLaunchLog', 'artifactValidationLog')),
            'missing raw producer-log lineage')
    client_report = load(receipts/'clients.json')
    arithmetic_client = next(row for row in client_report if row['target'] == 'poseidon_client')
    require(arithmetic_client['actor'] == actors['external']['identity'], 'foreign external client executable')
    return {'source': selection['catalogRevision'], 'lineage': provenance['lineage'], 'privateAudit': audits(receipts),
            'arithmeticAndControls': runs(receipts, original), 'externalClients': consumers(receipts, selection),
            'scope': 'fresh port and external captures; original native actor with fresh arithmetic input replay; private logs/code are reconsumed, not rebuilt'}


if __name__ == '__main__':
    print(json.dumps(check(*(Path(p).resolve(strict=True) for p in sys.argv[1:])), sort_keys=True))
