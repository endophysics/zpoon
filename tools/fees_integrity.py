"""Check both the elaborated public accounting surface and the deployed entry point."""
from pathlib import Path
import tomllib

import integrity
import v7_integrity as kernel
from v7_handoff import require

ROOT = Path(__file__).resolve().parents[1]
OWNER = 'Zcash.Experimental.NU8.Fees'
COINBASE = 'Zcash.Transaction.V7.Coinbase'
PROBE = 'Zcash.Runtime.FeesProbe'
PRINCIPAL = {OWNER + '.' + n for n in (
    'declare7_iff', 'checkFee7_iff', 'bind7_iff', 'linked7_of_source', 'map_balance7', 'ordinary7',
    'checkBundleDirection7_iff', 'bind7_directions', 'submit_directions',
    'legacy_iff', 'LegacySource.cancel', 'legacy_resolution_bridge', 'reserve_iff',
    'ReserveSource.equations', 'ReserveSource.voluntary_bound', 'ReserveSource.no_reseed',
    'ReserveSource.zero_reduction', 'ReserveSource.payout_bounds', 'ReserveSource.inherited',
    'ReserveSource.additional_independent', 'ReserveSource.split_independent', 'oldClaim_iff',
    'economic_original', 'readDetail_iff', 'Ordered.coverage', 'Ordered.ordinary', 'coinbase_effect',
    'settle_iff', 'submit_iff', 'public_accounting', 'all_v7_cancel', 'compose',
    'transfer_conservation', 'failure_preserves')}
PRINCIPAL.update(COINBASE + '.' + n for n in ('decode_iff','Source.reconstruct','Source.replace_source'))
CALLS = {OWNER + '.' + n for n in (
    'submit', 'analyze', 'prepare', 'inspect', 'readDetail', 'economic', 'legacy', 'legacyBody',
    'declare7', 'checkFee7', 'checkRemoval7', 'bind7', 'entitlement', 'oldClaim', 'reserve',
    'checkBundleDirection7', 'Trace.fees', 'Trace.removals', 'settle', 'poolLoop')}
CALLS.update(('Zcash.Runtime.FeesProfile.load', 'Zcash.Runtime.FeesProfile.baseSha256',
              'IO.FS.readBinFile', 'Zcash.Runtime.Historical.Protocol.decodeConsensus'))
CALLS.update((COINBASE + '.decode', 'Zcash.Transaction.V7.Envelope.decodeExact',
              'Zcash.Transaction.V7.Shielded.decodeWithBudget', 'Zcash.Experimental.NU8.Zip219.resolve',
              'Zcash.Experimental.NU8.Zip219.inspectOne', 'Zcash.Accounting.Historical.checkedNsmTransition',
              'Zcash.Validation.Historical.checkedCoinbaseClaimAndDelta'))


def validate(report, binding):
    require(report['binding'] == binding, 'foreign accounting proof environment')
    allowed = tomllib.loads((ROOT / 'toolchains.lock.toml').read_text())['lean']['checking']['permitted_axioms']
    require(report['allowedAxioms'] == sorted(allowed), 'different axiom policy')
    require(not report['violations'], f"accounting integrity violations: {report['violations']}")
    rows = report['declarations']
    require(PRINCIPAL <= rows.keys(), f'missing principal proofs: {sorted(PRINCIPAL - rows.keys())}')
    for name, row in rows.items():
        data = row['kernel']
        require(data['name'] == name and data['directTypeDependencies'] == row['dependencies']['type'] and
                data['axioms'] == row['axioms'] and set(data['axioms']) <= set(allowed),
                f'{name}: kernel declaration disagrees with public proof')
    main = report['probeKernel']
    require(main['name'] == 'main' and set(main['axioms']) <= set(allowed), 'wrong accounting probe root')
    missing = CALLS.difference(main['kernelDependencies'])
    require(not missing, f'probe skips deployed accounting dependencies: {sorted(missing)}')


def audit(binding):
    lake = binding['toolchain']['command']
    surface = integrity.export_environment(ROOT, [kernel.FACADE], lake=lake)
    stable = integrity.export_environment(ROOT, kernel.STABLE, lake=lake)
    declarations = integrity._export_declarations(surface)
    owned = {n: r for n,r in declarations.items() if r['visibility'] == 'public' and
             any(kernel.matches(owner, r['home_module']) for owner in (OWNER, COINBASE))}
    names = sorted(n for n, r in owned.items() if r['kind'] == 'thm')
    proofs = kernel.kernel_reports(names, kernel.FACADE)
    rows = {name: {**{k: owned[name][k] for k in ('type', 'premises', 'dependencies', 'axioms')},
                   'kernel': proofs[name]} for name in names}
    specs = {n: r['body'] for n,r in owned.items() if r['kind'] == 'defn' and r['home_module'].endswith('Spec')}
    violations = kernel.paths(stable, kernel.STABLE, (OWNER, COINBASE, kernel.FACADE, PROBE))
    violations += kernel.paths(surface, (OWNER, COINBASE), ('Zcash.Runtime','Zcash.Chain.Historical',
                                                       'Zcash.Validation.Historical.MixedBlockValidationExec'))
    units = [OWNER + '.' + part for part in ('Modern','Legacy','Reserve','Batch')] + [COINBASE + '.']
    violations += kernel.paths(surface, tuple(k+'Spec' for k in units),
                               tuple(k+s for k in units for s in ('Exec','Proofs')))
    allowed = tomllib.loads((ROOT / 'toolchains.lock.toml').read_text())['lean']['checking']['permitted_axioms']
    report = {'binding':binding, 'declarations':rows, 'sourceDefinitions':specs,
              'probeKernel':kernel.kernel_reports(['main'], PROBE)['main'],
              'allowedAxioms':sorted(allowed), 'violations':violations}
    validate(report, binding)
    return report
