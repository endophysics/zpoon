"""Elaborated declarations and kernel-use audit for the opt-in ZIP 219 API."""
from pathlib import Path
import tomllib

import integrity
import v7_integrity as kernel
from v7_handoff import require

ROOT = Path(__file__).resolve().parents[1]
OWNER = 'Zcash.Experimental.NU8.Zip219'
PROBE = 'Zcash.Runtime.Zip219Probe'
PRINCIPAL = tuple(OWNER + '.' + name for name in (
    'validProfile_iff', 'resolve_iff', 'boundary', 'unscheduled', 'Context.unsupported', 'inactive',
    'decidePolicy_iff', 'Permitted.effect', 'decode5_iff', 'decode6_iff', 'source_absent_balance',
    'source5_physical_presence', 'source6_physical_presence', 'source5_assembled_fields',
    'source6_assembled_fields', 'source5_assembled_flow', 'source6_assembled_flow',
    'block_v5_source', 'block_v6_source', 'decode7_iff', 'coinbase7_iff', 'unsupported_variant',
    'absent_original_maps', 'selected_balance_source', 'extractFacts_iff', 'inspectOne_iff',
    'inspectAll_iff', 'run_coverage', 'run_iff', 'transition_iff', 'Transition.nonIncreasing', 'run_nonIncrease',
)) + ('Zcash.Transaction.V7.Shielded.selectSapling_iff',)
CALLS = {OWNER + '.' + name for name in (
    'run', 'resolve', 'validProfile', 'inspectAll', 'inspectOne', 'extractFacts', 'decode5', 'decode6',
    'decode7', 'coinbase7', 'decidePolicy', 'Row.accepted', 'Facts.flow', 'transition', 'balanceLoop')}
CALLS.update(('Zcash.Transaction.V7.Shielded.select', 'Zcash.Transaction.V7.Shielded.Sapling.decode',
              'Zcash.Transaction.V7.Envelope.decodeExact', 'Zcash.Accounting.PoolEffects.Flow.ofBalance',
              'Zcash.Validation.Historical.checkedSignedAdd'))


def validate(report, binding):
    require(report['binding'] == binding, 'foreign ZIP 219 audit')
    permitted = tomllib.loads((ROOT / 'toolchains.lock.toml').read_text())['lean']['checking']['permitted_axioms']
    require(report['allowedAxioms'] == sorted(permitted), 'wrong axiom policy')
    rows = report['declarations']
    require(set(PRINCIPAL) <= rows.keys(), 'missing ZIP 219 theorem')
    for name, row in rows.items():
        data = row['kernel']
        require(data['name'] == name and data['directTypeDependencies'] == row['dependencies']['type'] and
                data['axioms'] == row['axioms'] and set(data['axioms']) <= set(permitted),
                f'{name}: kernel declaration disagrees with public proof')
    main = report['probeKernel']
    require(main['name'] == 'main' and set(main['axioms']) <= set(permitted), 'wrong probe root')
    missing = CALLS.difference(main['kernelDependencies'])
    require(not missing, f'probe skips deployed ZIP 219 dependencies: {sorted(missing)}')
    require(not report['violations'], f"ZIP 219 audit failed: {report['violations']}")


def audit(binding):
    lake = binding['toolchain']['command']
    surface = integrity.export_environment(ROOT, [kernel.FACADE], lake=lake)
    stable = integrity.export_environment(ROOT, kernel.STABLE, lake=lake)
    declarations = integrity._export_declarations(surface)
    names = sorted(name for name, row in declarations.items()
                   if (kernel.matches(OWNER, row['home_module']) or name in PRINCIPAL)
                   and row['kind'] == 'thm' and row['visibility'] == 'public')
    reports = kernel.kernel_reports(names, kernel.FACADE)
    rows = {name: {**{k: declarations[name][k] for k in ('type', 'premises', 'dependencies', 'axioms')},
                   'kernel': reports[name]} for name in names}
    specs = {name: row['body'] for name, row in declarations.items()
             if kernel.matches(OWNER, row['home_module']) and row['kind'] == 'defn'
             and row['visibility'] == 'public' and row['home_module'].endswith(('Spec', '.Facts'))}
    main = kernel.kernel_reports(['main'], PROBE)['main']
    violations = kernel.paths(stable, kernel.STABLE, (OWNER, kernel.FACADE, PROBE))
    violations += kernel.paths(surface, (OWNER,), ('Zcash.Runtime', 'Zcash.Chain.Historical',
                                                   'Zcash.Validation.Historical.MixedBlockValidationExec'))
    violations += kernel.paths(surface, (OWNER + '.BatchSpec',), tuple(
        OWNER + '.' + unit + suffix for unit in ('Legacy', 'Modern', 'Balance', 'Rule', 'Batch')
        for suffix in ('Exec', 'Proofs')))
    allowed = tomllib.loads((ROOT / 'toolchains.lock.toml').read_text())['lean']['checking']['permitted_axioms']
    report = {'binding': binding, 'declarations': rows, 'sourceDefinitions': specs, 'probeKernel': main,
              'allowedAxioms': sorted(allowed), 'violations': violations}
    validate(report, binding)
    return report
