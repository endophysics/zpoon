module

public import Zcash.Chain.Historical.RecoverySelected
public import Zcash.Pools.Orchard.Recovery.CommitmentProofs

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- The standalone commitment selection has only two residual operations.
    In particular this premise cannot attest to a Gd or Commit result. -/
def Decryptions (decrypt : ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray)
    (calls : List Call) : Prop :=
  ∀ c ∈ calls, ∀ (op : Operation) key wire, (op = .Out key wire ∨ op = .Note key wire) → op.Valid →
    c.role = op.role → c.input = op.input → decrypt key (zeros 12) ByteArray.empty wire = some c.output

theorem commitmentCovers {p : Primitives} {calls : List Call} (truth : Decryptions p.aead calls) :
    Covers commitmentAnswer (commitmentPrimitives p) calls := by
  intro c mem op site valid role input
  cases owned : commitmentAnswer op with
  | some answer => exact commitmentAnswer_eval p op valid owned
  | none =>
    cases op <;> try contradiction
    case Out k w => exact truth c mem _ k w (.inl rfl) valid role input
    case Note k w => exact truth c mem _ k w (.inr rfl) valid role input

end Zcash.Pools.Orchard.Recovery

namespace Zcash.Validation.Historical.RecoveryLocal

open RecoveryKeys Zcash.Pools.Orchard.Recovery

/-- Commitment-only adoption over any ordinary, staged or retained selected
    occurrence. This module does not import the AEAD implementation. -/
theorem commitmentInstalled {sha hash before raw receivedAt result v r} {p : IronwoodPrimitives}
    (step : Step { ironwood := commitmentAnswer } sha hash before raw receivedAt result)
    (selected : IronwoodRecovery.selected result.commitments.projection = some v)
    (response : IronwoodRecovery.responses result.receipts = [r])
    (decryptions : ∀ t ∈ r.ironwoodRecovery, Decryptions p.aead t.calls) :
    IronwoodResult (commitmentPrimitives p) { ironwood := commitmentAnswer } sha hash before raw receivedAt result v r :=
  step.ironwood (p := commitmentPrimitives p) selected response fun t h => commitmentCovers (p := p) (decryptions t h)

end Zcash.Validation.Historical.RecoveryLocal
