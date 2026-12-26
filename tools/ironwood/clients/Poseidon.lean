import Zcash.Pools.Orchard.Nullifier
import Zcash.Meta.IronwoodAudit

run_cmd Zcash.Meta.IronwoodAudit.report #[
  ``Zcash.Primitives.Poseidon.hash_ironwood, ``Zcash.Primitives.Poseidon.hash_schedule,
  ``Zcash.Primitives.Poseidon.raw_val, ``Zcash.Primitives.Poseidon.permutation_schedule,
  ``Zcash.Primitives.Poseidon.hashBytes_readback, ``Zcash.Primitives.Poseidon.hashBytes_encode,
  ``Zcash.Pools.Orchard.Nullifier.baseAgreement, ``Zcash.Pools.Orchard.Nullifier.nullifierK,
  ``Zcash.Pools.Orchard.Nullifier.scalar_val, ``Zcash.Pools.Orchard.Nullifier.cancellation,
  ``Zcash.Pools.Orchard.Nullifier.derive_eq, ``Zcash.Pools.Orchard.Nullifier.deriveBytes_readback,
  ``Zcash.Pools.Orchard.Nullifier.deriveBytes_encode] #[``Zcash.Primitives.Poseidon.hashBytes,
  ``Zcash.Pools.Orchard.Nullifier.deriveBytes]
