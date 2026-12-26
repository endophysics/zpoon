-- Legacy import: the historical Action verifier is not a module-system library.
import Zcash.Chain.Historical.Ironwood.Poseidon

open Zcash.Chain.Historical Zcash.Chain.Historical.Lifecycle
open Zcash.Validation.Historical Zcash.Validation.Historical.ActionAuthorization
open Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Pools.Orchard.Historical (Action)

/-- Read the original Action by ordinal, and preserve the commitment/path
failure alternative alongside the same concrete key and insertion. -/
example {h : Branch.Interpreters} {parent : Branch.Path} {issued : Nat} {input : Branch.Input}
    {result : MixedBlockValidation.Accepted} {pool : Pool} {other : Primitives} {proof : RedPallas.Aggregate}
    {s : Site (Step parent issued input result) pool} {call : Call} {w : AuxiliaryInputs} {a : Assignment}
    (accepted : AcceptedLifecycle h (localModel (Nullifier.primitives other) proof) a s call w)
    (compression : CompressionAgreement h.sinsemilla (Nullifier.primitives other)) (positive : w.oldValue ≠ 0) :
    ∃ (action : Action) (k : Nat), s.bundle.actions[s.index]? = some action ∧
      action.nullifier = encodeBase (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld) ∧
      ParentCut h parent pool s.bundle.anchor k ∧
      ((∃ c, Earlier h parent pool k w c) ∨ OriginFailure h (Nullifier.primitives other) parent pool k w) ∧
      Insertion parent result pool s.txIndex s.index
        (encodeBase (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld)) := by
  obtain ⟨k, cut, origin⟩ := accepted.origin compression positive
  exact ⟨s.action, k, s.atAction, accepted.poseidonKey, cut, origin,
    accepted.poseidonKey ▸ accepted.facts.insertion⟩
