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
from poseidon import capture, controls, evidence
from poseidon.capture import info
from public_consumer import dependency_directory, scan_target
from review_transport import digest, load, require

# This is the frozen pre-port NU8 baseline, not a selection of the integrated contract.
BASELINE = 'fa97e859d4383cb6e1e4a7f68f99288509a9c383'
BASELINE_BYTES = '3a7f460de0a88988a22fd80be29b5bcd25ac3500170b378292cf27c8647a20a1'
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


def launches(arithmetic, original, provenance, actors):
    ledger = arithmetic/'launches.json'
    data = load(ledger)
    inputs = info(original/'arithmetic-input.json')
    require(info(arithmetic/capture.INPUT) == inputs, 'wrong dependent native input')
    require(data['schema'] == 'zpoon.poseidon.launches.v1' and data['compiler'] == provenance['compiler'] and
            data['captureSource'] == info(ROOT/'tools/poseidon/capture.py'), 'foreign capture or compiler')
    require(data['actors'] == {name: {'identity': actors[name]['identity'], 'architecture': actors[name]['architecture']}
                               for name in ('native', 'probe', 'lean')}, 'launch actor differs from excluded executable')
    for path in (capture.PROBE, capture.MUTATION):
        require(info(ROOT/path) == info(original/'source'/path), 'foreign arithmetic producer source: ' + path)
    require(data['sources'] == capture.producer_sources(ROOT), 'incomplete arithmetic producer source closure')
    require(data['runs'].keys() == capture.LANES.keys(), 'missing or unknown arithmetic launch')
    for name, (actor, args, stdin) in capture.LANES.items():
        stderr = arithmetic/(name+'.stderr')
        require(not stderr.stat().st_size and type(data['runs'][name]['exit']) is int and data['runs'][name] == {
            'actor': actor, 'argv': args, 'viaLakeEnv': actor == 'lean', 'exit': 0,
            'stdin': inputs if stdin else None, 'argumentInput': inputs if '$INPUT' in args else None,
            'stdout': info(arithmetic/(name+'.json')), 'stderr': info(stderr)},
            'wrong actor, invocation, input, status or output: ' + name)
    require(info(ledger) == provenance['actorLaunchLog'], 'launch ledger not bound to provenance')
    return {'actors': sorted(data['actors']), 'invocations': sorted(data['runs']), 'producerSources': len(data['sources'])}


def compiler_controls(changed, arithmetic, proofs):
    bridge = (ROOT/'lean/Zcash/Pools/Orchard/Statement/Ironwood/Poseidon.lean').read_text(encoding='utf-8')
    results = {}
    for name, source in controls.proof_sources(arithmetic, bridge).items():
        case = changed/(name+'.lean')
        diagnostics = changed/(name+'.diagnostics.json')
        require(case.read_text(encoding='utf-8') == source, 'foreign compiler control: ' + name)
        execution = load(changed/(name+'.execution.json'))
        status, stderr = execution['exit'], execution['stderr']
        require(type(status) is int and stderr == '', 'invalid compiler status or stderr: ' + name)
        outcome = controls.compiler_outcome(source, load(diagnostics), status, stderr, name == 'poseidonCompatible')
        require(execution == controls.compiler_receipt(case, diagnostics, status, stderr, outcome),
                'unbound compiler receipt: ' + name)
        results[name] = outcome
    require(proofs == results, 'incomplete compiler control positives or selected refusal')
    return len(results)-1


def runs(receipts, original, provenance, actors):
    expected = load(original/'sdk-arithmetic.json')
    arithmetic = receipts/'arithmetic'
    for variant in ('lean-interpreted', 'lean-compiled', 'native'):
        require(load(arithmetic/(variant+'.json')) == expected, f'{variant}: exact ordered positive/negative case inventory')
    for variant in ('lean-rounds', 'lean-rounds-compiled'):
        require(load(arithmetic/(variant+'.json')) == load(original/'lean-rounds.json'), f'{variant}: exact round cuts')
    require(load(arithmetic/'native-parameters.json') == load(original/'sdk-parameters.json'), 'native parameter profile')
    executions = launches(arithmetic, original, provenance, actors)
    changed = receipts/'controls'
    record = load(changed/'controls.json')
    contexts, _, openings = evidence.source_material(original)
    observed = load(original/'sdk-openings.json')
    require(record['source'] == controls.source_controls(original, contexts, openings, observed),
            'indexed lifecycle source challenges')
    positives = {row['case']: row['value'] for row in expected}
    altered = changed/'altered-arithmetic.json'
    profiles = controls.profile_controls(load(altered), positives, load(original/'controls.json'))
    require(load(changed/'MutationValues.execution.json') == {
            'argv': ['lake', 'env', 'lean', '--run', capture.MUTATION], 'sourceSha256': digest(ROOT/capture.MUTATION),
            'exit': 0, 'stderr': '', 'outputSha256': digest(altered)}, 'unbound altered profile execution')
    pristine = (ROOT/'lean/Zcash/Primitives/Poseidon.lean').read_text(encoding='utf-8')
    case = changed/'Swapped.lean'
    require(case.is_file() and case.read_text(encoding='utf-8') == controls.swapped_source(pristine),
            'missing or incorrect swapped implementation')
    execution = load(changed/'Swapped.execution.json')
    swapped = int(execution['stdout'])
    require(execution == {'argv': ['lake', 'env', 'lean', '--root=$CONTROLS', '--run', '$CONTROLS/Swapped.lean'],
                          'sourceSha256': digest(case), 'exit': 0, 'stderr': '', 'stdout': f'{swapped}\n'} and
            evidence.ref.encode(swapped) == positives['swapped'] != positives['key-first'],
            'unbound swapped implementation or wrong execution result')
    require(record['implementation'] == profiles | {'swapped-key-input': {
        'result': 'behavioral mismatch', 'original': positives['key-first'], 'swapped': positives['swapped']}},
        'changed profile roster or unchanged reference case')
    good = compiler_controls(changed, pristine, record['proofs'])
    return {'caseCount': len(expected), 'roundCuts': len(load(original/'lean-rounds.json')), 'implementationControls': len(profiles)+1,
            'compilerPositives': good, 'compilerNegatives': 1, 'sourceControls': len(record['source']), 'launches': executions}


def consumers(rows, source_selection, groups, external):
    require(len(rows) == len(CLIENTS) and {row['target'] for row in rows} == CLIENTS.keys(), 'exact external client roster')
    library = ROOT/'lean'
    response, shared = {}, {}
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
        seen = set()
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
            require(shared.setdefault(dependency, observed) == observed, 'inconsistent artifact/companions: ' + dependency)
            seen.add(dependency)
        if name == 'poseidon_client':
            require(row['actor'] == external['identity'] and row['executable_sha256'] == row['actor']['sha256'] and
                    row['architecture'] == external['architecture'], 'foreign external client executable')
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
    for module in CORE:
        if module != 'Tests.PoseidonProbe':
            require(module in shared and shared[module][0] == groups[module]['artifacts']['.olean']['sha256'],
                    'external import does not match the port build: ' + module)
    return response


def check(receipts, original):
    selection = load(ROOT/'selection.json')
    require(set(selection['sourceInputs']) == PORTS and
            all(info(ROOT/k) == v for k,v in selection['sourceInputs'].items()), 'foreign scoped source/contract pins')
    require(selection['baselineRevision'] == BASELINE and
            selection['sourceInputs']['requirements/current-contract.json']['sha256'] == BASELINE_BYTES,
            'corrupt accepted baseline contract bytes')
    require(load(ROOT/'requirements/current-contract.json')['digest'] == selection['baselineContract'], 'foreign baseline contract')
    require_package(ROOT/'lean')
    provenance = load(receipts/'provenance.json')
    checked_lean_toolchain(ROOT, provenance['compiler'])
    p = load(original/'manifest.json')
    excluded = load(receipts/'excluded-executables.json')
    require(excluded == load(receipts/'membership.json')['exclusions'] and
            {x['name'] for x in excluded} == {'probe', 'native', 'lean', 'external'} and len(excluded) == 4,
            'missing or inconsistent excluded executable inventory')
    actors = {x['name']: x for x in excluded}
    require(all(row['architecture'] == 'Mach-O 64-bit executable arm64' and artifact(row['identity']) for row in excluded),
            'relabeled producer architecture or missing executable hash')
    require(provenance['lineage'] == {
            'originalExecution': p['source']['executionRevision'], 'originalReader': p['source']['revision'],
            'nativeRuntime': p['source']['executionRevision'], 'portRuntime': selection['checkpoint'],
            'portProof': selection['proofRevision'], 'portControls': selection['captureRevision'],
            'launchRecorder': selection['captureRevision'], 'externalClient': selection['consumerRevision']} and
            len({p['source']['executionRevision'], p['source']['revision'], selection['checkpoint'],
                 selection['proofRevision'], selection['catalogRevision'], selection['captureRevision']}) == 6,
            'foreign build or collapsed proof/runtime lineage')
    require(actors['native']['identity'] == p['executablesExcluded']['sdkObserver'], 'wrong retained SDK executable')
    require(actors['probe']['identity'] == p['executablesExcluded']['arithmeticProbe'], 'wrong linked port probe')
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
        require(group['artifacts'] == p['moduleArtifactsExcluded'][m], 'port build disagrees with original P artifact: ' + m)
    require(all(artifact(provenance[k]) for k in ('externalClientRawReport', 'externalLaunchLog',
                                                  'actorLaunchLog', 'artifactValidationLog')),
            'missing raw producer-log lineage')
    return {'source': selection['catalogRevision'], 'lineage': provenance['lineage'], 'privateAudit': audits(receipts),
            'arithmeticAndControls': runs(receipts, original, provenance, actors),
            'externalClients': consumers(load(receipts/'clients.json'), selection, groups, actors['external']),
            'scope': 'fresh port and external captures; original native actor with fresh arithmetic input replay; private logs/code are reconsumed, not rebuilt'}


if __name__ == '__main__':
    print(json.dumps(check(*(Path(p).resolve(strict=True) for p in sys.argv[1:])), sort_keys=True))
