import Zcash.Chain.Historical.Ironwood.Installed
import Zcash.Chain.Historical.Lifecycle.Adapters
import Zcash.Pools.Orchard.Statement.Ironwood.Poseidon

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement Zcash.Pools.Orchard.Statement.Ironwood
open ActionAuthorization

variable {decoder : PointDecoder} {hash : Blake2b256.Interpretation} {algorithms : Algorithms}
  {source : Occurrence} {plan : Plan} {other : Primitives} {f : Family (input source plan)}

/-- The selected verifier's own outcome, not a separately supplied preimage.
The original row and witness are read with the same index, even for equal-valued
instance rows. Without event exclusions the classified failure remains. -/
theorem FormalUse.poseidonAlternatives {prepared projection raw receipts}
    (ok : FormalUse Pallas.group decoder hash algorithms source prepared projection raw receipts plan)
    (linked : Matches ok.toSelectedUse.supported f) :
    (∃ ws, Extracted (input source plan) f (Nullifier.primitives other) ws ∧
      ∀ {i : Nat} {use : ActionUse}, plan.actions[i]? = some use →
        ∃ action w, source.component.actions[i]? = some action ∧ ws[i]? = some w ∧
          decodeBase action.nullifier = some (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld)) ∨ Failure f := by
  rcases ok.alternatives linked (poseidonCompatible other) with ⟨ws, extracted, each⟩ | failure
  · refine Or.inl ⟨ws, extracted, ?_⟩
    intro i use atUse
    obtain ⟨w, atRow, rel⟩ := each atUse
    obtain ⟨action, _, _, atAction, _, _, fromSource, _⟩ := ok.toSelectedUse.rowAt atUse
    have nf := fromSource.nullifier
    rw [rel.nullifierIntegrity, Nullifier.derive_eq] at nf
    exact ⟨action, w, atAction, atRow, nf⟩
  · exact Or.inr failure

end Zcash.Validation.Historical.Ironwood

namespace Zcash.Chain.Historical.Lifecycle

open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Primitives.Ironwood.Deployment
open Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement Zcash.Pools.Orchard.Statement.Ironwood
open ActionAuthorization
open NoteTreeValidation (InitialRootAgreement)

variable {h : Branch.Interpreters} {parent : Branch.Path} {issued : Nat} {input : Branch.Input}
  {result : MixedBlockValidation.Accepted} {pool : Pool}
  {other : Primitives} {proof : RedPallas.Aggregate}
  {s : Site (Step parent issued input result) pool} {call : Call} {w : AuxiliaryInputs}

/-- Canonical source word, not just a field congruence. -/
theorem AcceptedLifecycle.poseidonKey {a : Assignment}
    (life : AcceptedLifecycle h (localModel (Nullifier.primitives other) proof) a s call w) :
    s.action.nullifier = encodeBase (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld) := by
  have key := life.accounted.auth.key
  have integrity := life.accounted.relation.nullifierIntegrity
  change call.use.inputs.nullifier =
    (Nullifier.primitives other).deriveNullifier Pallas.group w.nk w.rhoOld w.psiOld w.cmOld at integrity
  rw [Nullifier.derive_eq] at integrity
  apply BitVec.eq_of_toNat_eq
  exact ((decodeBase_eq_some_iff _ _).mp (key.trans (congrArg some integrity))).trans
    (encodeBase_value _).symm

/-- Compose original accepted use with the existing lifecycle insertion at the
same pool, transaction and Action. The caller's assignment agrees at the site
with the actual producer's returned list; it may not change that list. Path
and opening exceptions are still reported by the existing lifecycle laws. -/
theorem composePoseidon
    (history : Branch.Certified h parent)
    (edge : Branch.Observed h.sha h.blake h.sinsemilla h.pedersen (Step parent issued input result))
    (initial : InitialRootAgreement h.sinsemilla)
    (auth : Authorized h (localModel (Nullifier.primitives other) proof) s call)
    (ok : FormalUse Pallas.group Pallas.decoder h.blake (RedPallas.algorithms proof)
      call.source result.prepared result.commitments.projection input.raw result.receipts call.plan)
    {f : Family (Ironwood.input call.source call.plan)}
    (linked : Matches ok.toSelectedUse.supported f) (events : Exclusions f) :
    ∃ ws, Extracted (Ironwood.input call.source call.plan) f (Nullifier.primitives other) ws ∧
      ∀ (a : Assignment), s.rows a = ws → ∀ {T : Type} (t : T),
        ResidualConditions Pallas.group (RedPallas.algorithms proof) call.source call.plan t ws →
        ∃ w, (s.rows a)[s.index]? = some w ∧
          AcceptedLifecycle h (localModel (Nullifier.primitives other) proof) a s call w ∧
          s.action.nullifier = encodeBase (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld) ∧
          Insertion parent result pool s.txIndex s.index
            (encodeBase (Nullifier.derive w.nk w.rhoOld w.psiOld w.cmOld)) := by
  obtain ⟨ws, extracted⟩ := linked.extract ok.formal (poseidonCompatible other) events
  refine ⟨ws, extracted, ?_⟩
  intro a same T t residual
  have returned := postNu63 auth ok.toSelectedUse.policy (Nullifier.baseAgreement other)
    extracted.ordered residual
  obtain ⟨w, life⟩ := compose history edge initial auth Pallas.laws (same.symm ▸ returned)
  exact ⟨w, life.accounted.atRow, life, life.poseidonKey, life.poseidonKey ▸ life.facts.insertion⟩

end Zcash.Chain.Historical.Lifecycle
