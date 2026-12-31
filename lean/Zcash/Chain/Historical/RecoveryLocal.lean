module

public import Zcash.Chain.Historical.RecoveryAead
public import Zcash.Chain.Historical.RecoveryCommitment
public import Zcash.Pools.Orchard.Recovery.CommitmentRepresentation
public import Zcash.Pools.Orchard.Recovery.LocalProofs
public import Zcash.Validation.Historical.RecoveryLocal

@[expose] public section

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
