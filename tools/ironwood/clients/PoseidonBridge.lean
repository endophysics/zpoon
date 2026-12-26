import Zcash.Chain.Historical.Ironwood.Poseidon
import Zcash.Meta.IronwoodAudit

open Zcash.Chain.Historical Zcash.Chain.Historical.Lifecycle
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement

variable {h : Branch.Interpreters} {parent : Branch.Path} {issued : Nat} {input : Branch.Input}
  {result : MixedBlockValidation.Accepted} {pool : Pool} {other : Primitives} {proof : RedPallas.Aggregate}
  {s : Site (Step parent issued input result) pool} {call : Call} {w : AuxiliaryInputs} {a : Assignment}

/-- The selected witness key and origin/failure result concern the same
accepted lifecycle; no private fields are attached to a validator request. -/
example (accepted : AcceptedLifecycle h (localModel (Nullifier.primitives other) proof) a s call w)
    (compression : CompressionAgreement h.sinsemilla (Nullifier.primitives other)) (positive : w.oldValue ≠ 0) :
    ∃ k, ParentCut h parent pool s.bundle.anchor k ∧
      ((∃ c, Earlier h parent pool k w c) ∨ OriginFailure h (Nullifier.primitives other) parent pool k w) ∧
      Insertion parent result pool s.txIndex s.index
        (encodeBase (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld)) := by
  obtain ⟨k, cut, origin⟩ := accepted.origin compression positive
  exact ⟨k, cut, origin, accepted.poseidonKey ▸ accepted.facts.insertion⟩

run_cmd Zcash.Meta.IronwoodAudit.report #[
  ``Zcash.Pools.Orchard.Statement.Ironwood.poseidonCompatible,
  ``Zcash.Pools.Orchard.Statement.Ironwood.concreteNullifier,
  ``Zcash.Validation.Historical.Ironwood.FormalUse.poseidonAlternatives,
  ``AcceptedLifecycle.poseidonKey, ``composePoseidon] #[]
