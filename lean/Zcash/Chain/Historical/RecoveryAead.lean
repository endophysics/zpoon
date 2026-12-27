module

public import Zcash.Chain.Historical.RecoverySelected
public import Zcash.Pools.Sapling.Recovery.AeadProofs
public import Zcash.Pools.Orchard.Recovery.AeadProofs

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

theorem aeadCovers (calls : List Call) : Covers aeadAnswer localPrimitives calls := by
  intro c _ op site _ _ _
  cases op <;> first | contradiction | rfl

theorem local_exact {input : Input} {calls : List Call} {note : Note} :
    checkKeys input calls aeadAnswer = .ok note ↔
      (plan input).ExactTrace (keyPrimitives localPrimitives) note calls :=
  Plan.replaySelected_iff (aeadCovers calls)

/-- The SDK comparison and the independent transcript-free producer recover
    the very same note, not just equal projected amounts. -/
theorem local_agreement {input : Input} {calls : List Call} {note : Note}
    (ok : checkKeys input calls aeadAnswer = .ok note) : recoverLocal input = .ok note := by
  have related := (checkSelected_sound (input := input) (note := note) (aeadCovers calls) ok).1
  have width : "Zcash_ExpandSeed".utf8ByteSize = 16 := by decide
  refine related_complete (p := localPrimitives) (input := input) (note := note) ?_
  simpa [Related, OutgoingClause, PlaintextClause, SeedClause, CommitmentClause, EphemeralClause,
    keyPrimitives, pedersenPrimitives, concretePrimitives, localPrimitives, width] using related

end Zcash.Pools.Sapling.Recovery

namespace Zcash.Pools.Orchard.Recovery

/-- The only remaining calls when decryption, hashes and keys are local. -/
def Commitments (p : Primitives) (calls : List Call) : Prop :=
  ∀ c ∈ calls, ∀ op : Operation, (match op with | .Gd .. | .Commit .. => True | _ => False) → op.Valid →
    c.role = op.role → c.input = op.input → op.eval p = some c.output

theorem aeadCovers {p : Primitives} {calls : List Call} (truth : Commitments p calls) :
    Covers aeadAnswer (aeadPrimitives p) calls := by
  intro c mem op site valid role input
  cases owned : aeadAnswer op with
  | some answer => exact aeadAnswer_eval p op owned
  | none =>
    cases op <;> first | contradiction | exact truth c mem _ trivial valid role input

end Zcash.Pools.Orchard.Recovery

namespace Zcash.Validation.Historical.RecoveryLocal

open RecoveryKeys Zcash.Pools

/-- Covers both the independent AEAD profile and the combined profile.
    No interpretation of any Sapling recovery operation is a hypothesis. -/
theorem saplingInstalled {sha hash before raw receivedAt result v r} {ironwood : Orchard.Recovery.Answers}
    (step : Step ⟨Sapling.Recovery.aeadAnswer, ironwood⟩ sha hash before raw receivedAt result)
    (selected : SaplingRecovery.selected result.commitments.projection = some v)
    (present : (SaplingAuthorization.componentOf v).outputs ≠ []) (response : SaplingRecovery.responses result.receipts = [r]) :
    SaplingResult Sapling.Recovery.localPrimitives ⟨Sapling.Recovery.aeadAnswer, ironwood⟩ sha hash before raw receivedAt result v r :=
  step.sapling (p := Sapling.Recovery.localPrimitives) selected present response fun t _ => Sapling.Recovery.aeadCovers t.calls

open Zcash.Pools.Orchard.Recovery in
theorem aeadInstalled {sha hash before raw receivedAt result v r} {p : IronwoodPrimitives}
    (step : Step ⟨Sapling.Recovery.aeadAnswer, aeadAnswer⟩ sha hash before raw receivedAt result)
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r])
    (residual : ∀ t ∈ r.ironwoodRecovery, Commitments p t.calls) :
    IronwoodResult (aeadPrimitives p) ⟨Sapling.Recovery.aeadAnswer, aeadAnswer⟩ sha hash before raw receivedAt result v r :=
  step.ironwood (p := aeadPrimitives p) selected response fun t h => aeadCovers (residual t h)

end Zcash.Validation.Historical.RecoveryLocal
