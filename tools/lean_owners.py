"""Physical owners of the Lean sources compiled by this package."""
import os
from pathlib import Path
import re

if __package__:
    from .lean_artifacts import PROJECT_MODULES
    from .review_transport import digest, load, regular, relative
    from .source_identity import metadata
else:
    from lean_artifacts import PROJECT_MODULES
    from review_transport import digest, load, regular, relative
    from source_identity import metadata


PORT_PREFIXES = tuple(prefix for prefix, root in PROJECT_MODULES.items() if root == "vendor")
PHYSICAL_PREFIXES = ("Zcash", *PORT_PREFIXES)
OWNED_PREFIXES = ("Zcash", "CompElliptic", "CompPoly")

VENDOR_LOCK = Path('tools/ironwood/locks/sources.json')
PALLAS_PORT = frozenset({
    'CompElliptic.CoordinateSystem', 'CompElliptic.CurveForms.ShortWeierstrass',
    'CompElliptic.CurveOrder', 'CompElliptic.Curves.Pasta', 'CompElliptic.Encodings.Common',
    'CompElliptic.Encodings.Pasta', 'CompElliptic.Fields.Pasta', 'CompElliptic.Fields.Residue',
    'CompElliptic.Fields.Sqrt', 'CompElliptic.ScalarMul', 'CompPoly.Fields.PrattCertificate',
    'CompElliptic.Curves.IsoPasta', 'CompElliptic.Hashing.PastaSSWU',
    'CompElliptic.Hashing.SimplifiedSWU', 'CompElliptic.Isogenies.ThreeIsogeny',
    'CompElliptic.Isogenies.Homomorphism', 'CompElliptic.Isogenies.VeluCertificates',
})
IRONWOOD_LEGACY = frozenset({
    'Zcash.Runtime.Historical.LocalOriginalGatesAction',
    'Zcash.Runtime.Historical.LocalOriginalFailuresAction',
    'Zcash.Runtime.Historical.LocalOriginalGatesActionCodec',
    'Zcash.Runtime.Historical.LocalOriginalGatesActionProof',
    'Zcash.Primitives.Ironwood', 'Zcash.Primitives.Ironwood.Verifier',
    'Zcash.Primitives.Ironwood.KeyDigestFast',
    'Zcash.Primitives.Ironwood.Invocation', 'Zcash.Primitives.Ironwood.Wire',
    'Zcash.Primitives.Ironwood.Transport', 'Zcash.Primitives.Ironwood.PostNu63',
    'Zcash.Primitives.Ironwood.Deployment', 'Zcash.Primitives.Ironwood.Deployment.Knowledge',
    'Zcash.Primitives.Ironwood.Deployment.Earlier', 'Zcash.Primitives.Ironwood.Deployment.EarlierCapture',
    'Zcash.Primitives.Ironwood.Selected',
    'Zcash.Validation.Historical.Ironwood', 'Zcash.Validation.Historical.Ironwood.Formal',
    'Zcash.Validation.Historical.Ironwood.Acceptance', 'Zcash.Validation.Historical.Ironwood.Observed',
    'Zcash.Validation.Historical.Ironwood.Replay',
    'Zcash.Validation.Historical.Ironwood.Local', 'Zcash.Validation.Historical.Ironwood.LocalDecision',
    'Zcash.Chain.Historical.Ironwood', 'Zcash.Chain.Historical.Ironwood.Installed',
    'Zcash.Chain.Historical.Ironwood.LocalAcceptance', 'Zcash.Chain.Historical.Ironwood.LocalInstalled',
    'Zcash.Pools.Orchard.Statement.Ironwood', 'Zcash.Pools.Orchard.Statement.Ironwood.Correspondence',
    'Zcash.Pools.Orchard.Statement.Ironwood.Primitives',
    'Zcash.Pools.Orchard.Statement.Ironwood.SinsemillaTransport',
    'Zcash.Pools.Orchard.Statement.Ironwood.Sinsemilla',
    'Zcash.Primitives.Poseidon', 'Zcash.Pools.Orchard.Nullifier',
    'Zcash.Pools.Orchard.Statement.Ironwood.Poseidon', 'Zcash.Chain.Historical.Ironwood.Poseidon',
    'Zcash.Runtime.Historical.RedJubjub.LocalPublication',
    'Zcash.Runtime.Historical.LocalPublication',
    'Zcash.Runtime.Historical.StatePublication', 'Zcash.Runtime.Historical.StateRecoveryPublication',
    'Zcash.Chain.Historical.Monetary.ActionLocal', 'Zcash.Runtime.Historical.MonetaryPublication',
    'Zcash.Runtime.Ironwood.Transport', 'Zcash.Runtime.Ironwood.Work', 'Zcash.Runtime.Ironwood.Main',
})
# These exact entrypoints import the legacy concrete decision to specialize a
# module-system worker. Format permission does not grant certificate axioms.
IRONWOOD_LEGACY_WORKERS = frozenset({
    'Zcash.Runtime.Historical.BranchMain', 'Zcash.Runtime.Historical.PedersenBranch',
    'Zcash.Runtime.Historical.RedJubjub.Main',
    'Zcash.Runtime.Historical.LocalAcceptanceIO',
    'Zcash.Runtime.NU8AcceptanceProbe', 'Zcash.Runtime.NU8SelectionMain',
    'Zcash.Validator.NU8',
})
IRONWOOD_META = 'Zcash.Meta.IronwoodAudit'
NU8_IRONWOOD_LEGACY = frozenset({
    'Zcash.Runtime.NU8AcceptanceSessionOriginal',
    'Zcash.Runtime.NU8SelectionSessionConcrete',
    'Zcash.Runtime.NU8SelectionSessionLocal',
    'Zcash.Runtime.NU8SelectionSessionQuota',
    'Zcash.Runtime.NU8SelectionSessionStartup',
    'Zcash.Runtime.NU8SessionMoney',
    'Zcash.Runtime.NU8SessionMoneyRecorded',
    'Zcash.Runtime.NU8SessionMoneySelected',
    'Zcash.Runtime.NU8SessionMoneySelectedOwner',
    'Zcash.Runtime.NU8SourceAction',
    'Zcash.Runtime.NU8SourceActionConsumption',
    'Zcash.Runtime.NU8SourceHistorical',
    'Zcash.Runtime.NU8SourceHistoricalAction',
    'Zcash.Runtime.NU8SourceHistoricalDelivery',
    'Zcash.Runtime.NU8SourceHistoricalFinish',
    'Zcash.Runtime.NU8SourceHistoricalStartup',
    'Zcash.Runtime.NU8SourceHistoricalStartupOriginal',
    'Zcash.Runtime.NU8SourceOpening',
    'Zcash.Runtime.NU8SourceSupplyConcrete',
    'Zcash.Validator.NU8.Proofs',
    'Zcash.Validator.NU8.Refused',
    'Zcash.Validator.NU8.Typed',
    'Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Formal',
    'Zcash.Experimental.NU8.Authorization.Shielded.Ironwood.Knowledge',
    'Zcash.Experimental.NU8.Acceptance.Lifecycle',
    'Zcash.Experimental.NU8.Monetary.ActionLocal',
    'Zcash.Experimental.NU8.Acceptance.LocalActionCheckFormal',
    'Zcash.Experimental.NU8.Acceptance.LateActionFormal',
    'Zcash.Runtime.NU8LocalActionLifecycle',
    'Zcash.Runtime.NU8MonetaryHistorical',
    'Zcash.Runtime.NU8MonetaryCharges',
    'Zcash.Runtime.NU8CapacityMoney',
    'Zcash.Runtime.NU8ReturnedSelection',
    'Zcash.Experimental.NU8.Acceptance.Ironwood',
})
LEGACY_PROOF_CLIENTS = {
    'NU8Validator': 'Zcash.Validator.NU8.Proofs',
    'NativeScriptCapacity': 'Zcash.Runtime.Historical.ScriptTraceCapacity',
    'LocalStatePublication': 'Zcash.Runtime.Historical.StateRecoveryPublication',
    'HistoricalPoseidon': 'Zcash.Chain.Historical.Ironwood.Poseidon',
    'MonetaryPublication': 'Zcash.Runtime.Historical.MonetaryPublication',
    'NU8MonetaryPublication': 'Zcash.Runtime.NU8CapacityMoney',
    'NU8Capacity': 'Zcash.Runtime.NU8ReturnedSelection',
    'V7Lifecycle': 'Zcash.Runtime.NU8LocalActionLifecycle',
}


def check_legacy_proof_client(name, header):
    if (header.is_module or header.prelude or
            [edge.module for edge in header.imports] != [LEGACY_PROOF_CLIENTS[name]] or
            any(edge.meta or edge.import_all for edge in header.imports)):
        raise ValueError(f'unexpected legacy proof client import: {name}')


# Only these consumer paths may use legacy imports for the local proof route.
# These are consumers, not owners of native evaluation certificates.
LEGACY_PUBLIC_CLIENTS = {
    'IronwoodClient': (
        'Lean.Data.Json', 'Zcash.Primitives.Pallas', 'Zcash.Primitives.Ironwood',
        'Zcash.Validation.Historical.Ironwood', 'Zcash.Validation.Historical.Ironwood.Replay',
        'Zcash.Validation.Historical.Ironwood.Local', 'Zcash.Chain.Historical.Ironwood',
    ),
    'IronwoodLocalAcceptanceClient': ('Zcash.Chain.Historical.Ironwood.LocalAcceptance',),
    'IronwoodLocalPublication': ('Zcash.Runtime.Historical.LocalPublication',),
    'OrchardHistoricalAuthorization': ('Zcash.Runtime.Historical.LocalPublication',),
}


def check_legacy_public_client(name, header, *, nu8=False):
    expected = frozenset(LEGACY_PUBLIC_CLIENTS[name])
    if nu8 and name == 'IronwoodClient':
        expected |= {'Zcash.Experimental.NU8.Acceptance.Ironwood'}
    imported = [edge.module for edge in header.imports]
    if (header.is_module or header.prelude or expected != set(imported) or len(imported) != len(expected)
            or any(edge.meta or edge.import_all for edge in header.imports)):
        raise ValueError(f'unexpected legacy public client imports: {name}')


def locked_vendor_files(root: Path, *, required: bool = False) -> dict[str, str]:
    """Verify the exact physical vendor tree, including non-Lean provenance files."""
    lock = root / VENDOR_LOCK
    vendor = root / 'lean/vendor'
    if (not required and not lock.exists() and not lock.is_symlink()
            and not any((vendor / top).exists() or (vendor / top).is_symlink()
                        for top in ('Clean', 'Ironwood'))):
        # Historical Pallas-only source packages and isolated controls.
        return {}
    regular(lock)
    selected = load(lock)
    if not isinstance(selected, dict) or not selected:
        raise ValueError(f'empty or invalid vendor source lock: {lock}')
    for name, sha in selected.items():
        path = relative(name)
        if (any(part.startswith('.') for part in path.parts)
                or not isinstance(sha, str) or not re.fullmatch(r'[0-9a-f]{64}', sha)
                or (path.suffix == '.lean' and (len(path.parts) < 2 or path.parts[0] not in PORT_PREFIXES))):
            raise ValueError(f'invalid vendor source lock entry: {name}')
    if vendor.resolve() != vendor.absolute():
        raise ValueError(f'indirect vendor source root: {vendor}')
    found = set()
    for location, directories, files in os.walk(vendor, followlinks=False):
        base = Path(location)
        directories[:] = [name for name in directories if not metadata(name)]
        for name in directories:
            if (base / name).is_symlink():
                raise ValueError(f'indirect vendor source directory: {base / name}')
        for name in files:
            if not metadata(name):
                found.add((base / name).relative_to(vendor).as_posix())
    if found != selected.keys():
        raise ValueError(f'vendor source membership mismatch: missing={sorted(selected.keys() - found)}, '
                         f'unexpected={sorted(found - selected.keys())}')
    for name, sha in selected.items():
        path = vendor / name
        regular(path)
        if digest(path) != sha:
            raise ValueError(f'vendor source does not match the reviewed lock: {name}')
    return selected


def vendor_modules(files: dict[str, str]) -> set[str]:
    return {'.'.join(Path(name).with_suffix('').parts) for name in files if name.endswith('.lean')}


def declaration_exclusions(files: dict[str, str]) -> list[str]:
    """Audit the deterministic Pallas port directly; verifier modules use focused audits."""
    return sorted(vendor_modules(files) - PALLAS_PORT)


def permitted_legacy_modules(package: Path, vendor: dict[str, str]) -> set[str]:
    legacy = set(declaration_exclusions(vendor))
    if vendor:
        legacy.update(IRONWOOD_LEGACY | IRONWOOD_LEGACY_WORKERS)
        legacy.add(IRONWOOD_META)
        legacy.update({'Tests.PoseidonProbe', 'Tests.IronwoodLocalRetained', 'Tests.OrchardHistoricalAuthorization'})
        if (package / 'Zcash/Experimental/NU8.lean').is_file():
            legacy.update(NU8_IRONWOOD_LEGACY)
            legacy.add('Tests.NU8V7Lifecycle')
    return legacy


def module_source(package: Path, module: str) -> Path:
    parts = module.split('.')
    owner = package / PROJECT_MODULES.get(parts[0], '')
    return owner.joinpath(*parts).with_suffix('.lean')
