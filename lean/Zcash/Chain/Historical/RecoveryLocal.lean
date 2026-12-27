module

public import Zcash.Chain.Historical.RecoveryAead
public import Zcash.Chain.Historical.RecoveryCommitment
public import Zcash.Validation.Historical.RecoveryLocal

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

theorem commitment_aead_commute (p : Primitives) :
    commitmentPrimitives (aeadPrimitives p) = aeadPrimitives (commitmentPrimitives p) := rfl

theorem localPrimitives_commute (p : Primitives) :
    localPrimitives p = aeadPrimitives (commitmentPrimitives (keyPrimitives p)) := rfl

theorem owned_disjoint (op : Operation) : aeadAnswer op = none ∨ commitmentAnswer op = none := by
  cases op <;> first | exact .inl rfl | exact .inr rfl

theorem localAnswer_commute (op : Operation) :
    localAnswer op = (commitmentAnswer op).orElse fun _ => aeadAnswer op := by
  cases op <;> rfl

/-- The selected domain includes every previous residual, even if the answer
    is a mathematical failure. The arbitrary rest of `p` cannot affect it. -/
theorem localAnswer_eval (p : Primitives) (op : Operation) (site : op.residual = true) (valid : op.Valid) :
    localAnswer op = some (op.eval (localPrimitives p)) := by
  unfold localAnswer
  cases auth : aeadAnswer op with
  | some answer =>
    have eq := aeadAnswer_eval (commitmentPrimitives p) op auth
    exact congrArg some eq.symm
  | none =>
    cases owned : commitmentAnswer op with
    | none => cases op <;> contradiction
    | some answer => exact congrArg some (commitmentAnswer_eval (aeadPrimitives p) op valid owned).symm

theorem localCovers (p : Primitives) (calls : List Call) :
    Covers localAnswer (commitmentPrimitives (aeadPrimitives p)) calls := by
  intro c _ op site valid _ _
  rw [localAnswer_eval p op site valid]
  rfl

theorem local_exact (p : Primitives) {input : Input} {calls : List Call} {note : Note} :
    checkKeys input calls localAnswer = .ok note ↔ (plan input).ExactTrace (localPrimitives p) note calls :=
  Plan.replaySelected_iff (localCovers p calls)

theorem local_independent (p q : Primitives) {input : Input} {calls : List Call} {note : Note} :
    (plan input).ExactTrace (localPrimitives p) note calls ↔ (plan input).ExactTrace (localPrimitives q) note calls :=
  (local_exact p).symm.trans (local_exact q)

end Zcash.Pools.Orchard.Recovery

namespace Zcash.Validation.Historical.RecoveryLocal

open RecoveryKeys Zcash.Pools.Orchard.Recovery

/-- The combined specialization is universal in the interpretation of
    out-of-profile operations. No Ironwood decryption, Gd or commitment
    premise is left, including on the staged and retained constructors. -/
theorem ironwoodInstalled (p : IronwoodPrimitives) {sha hash before raw receivedAt result v r}
    (step : Step profile sha hash before raw receivedAt result)
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r]) :
    IronwoodResult (commitmentPrimitives (aeadPrimitives p)) profile sha hash before raw receivedAt result v r :=
  step.ironwood (p := commitmentPrimitives (aeadPrimitives p)) selected response fun t _ => localCovers p t.calls

end Zcash.Validation.Historical.RecoveryLocal
