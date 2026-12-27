module

public import Zcash.Chain.Historical.RecoveryAead
public import Zcash.Chain.Historical.RecoveryCommitment
public import Zcash.Pools.Orchard.Recovery.CommitmentRepresentation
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

open Zcash.Pools.Orchard.Statement Zcash.Primitives.Pallas in
/-- The raw checker does not require the verifier's field decoder. When the
    selected Action also has a typed authorization row, its original nullifier
    supplies the canonical rho for this installed note, without reduction. -/
theorem typedCommitmentAt (p : IronwoodPrimitives) {sha hash before raw receivedAt result v r i a}
    (step : Step profile sha hash before raw receivedAt result)
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r])
    (found : v.ironwood.actions[i]? = some a)
    {anchor flags restriction signature use}
    (source : ActionAuthorization.SourceAction anchor flags restriction a signature use) :
    ∃ t o n, r.ironwoodRecovery[i]? = some t ∧ result.completion.ironwoodRecovered[i]? = some o ∧
      IronwoodRecovery.Entry (localPrimitives p) raw result.prepared.block.rawSha256 v.branchId.toNat i a t o n ∧
      ∃ (rcm : Scalar) (gd pkd : Point) (psi : BaseField),
        diversifyBytes n.diversifier = some (encode gd) ∧ gd ≠ .identity ∧
        encode pkd = n.pkd ∧ pkd ≠ .identity ∧
        noteCommit rcm gd pkd (UInt64.ofNat n.value) use.inputs.nullifier psi = some (wire a.cmx) := by
  obtain ⟨_, t, o, n, trace, _, installed, entry, _⟩ :=
    (ironwoodInstalled p step selected response).1.actionAt found
  exact ⟨t, o, n, trace, installed, entry,
    Related.commitment_readback (p := aeadPrimitives p) (input := a.materialize raw)
      (note := n) (rho := use.inputs.nullifier) entry.recovered source.nullifier⟩

end Zcash.Validation.Historical.RecoveryLocal
