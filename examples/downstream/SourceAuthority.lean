module

public import Zcash.Chain.Historical.SourceAuthority

public section
namespace Downstream.SourceAuthority

open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Validation.Historical.ModernPresence

/-- The selected-mode receipt is from the actual interpreted parent. No
initial balance or amount is supplied by the consumer. -/
theorem publicDebit {primitives} {parent : Path} {input : Input}
    {result : MixedBlockValidation.Accepted} {mode sha hash}
    (history : FullSource primitives parent) (network : Zcash.Network.Network)
    (schedule : checkPublicNu61ReserveSchedule network parent.state.profile.consensus = true)
    (activation : parent.state.height + 1 = publicNu61Activation network)
    (source : MixedBlockValidation.SourceWith mode sha hash parent.state
      ⟨input.raw, 0, input.raw.size⟩ input.receivedAt result) :
    parent.state.deferredValueBalance = sourceDeferredDisbursement parent.state.profile.consensus
      (parent.state.height + 1) ∧ SourceDeferredPreDebit result.prepared := by
  have installed := history.publicNu61InstalledWith network schedule activation (input := input) source
  exact ⟨installed.reserve_eq_payout, installed.preDebit⟩

/-- Select the actual V5 and V6 occurrences from one newly checked edge. -/
theorem mixedPresence {sha hash sinsemilla pedersen base fresh tip} {edge : Edge} {i j : Nat}
    {v5 : Zcash.Transaction.V5.View} {v6 : Zcash.Transaction.V6.View}
    (run : Forward sha hash sinsemilla pedersen base fresh tip) (member : edge ∈ fresh)
    (first : edge.result.commitments.projection.view.transactions[i]? = some (.v5 v5))
    (second : edge.result.commitments.projection.view.transactions[j]? = some (.v6 v6)) :
    v5.cursor.bytes = edge.source.raw ∧ V5Inputs v5 ∧ V5Outputs v5 ∧
    v6.cursor.bytes = edge.source.raw ∧ V6Inputs v6 ∧ V6Outputs v6 := by
  have observed := (run.sourceAuthority.2 edge member).2
  obtain ⟨raw, inputs, outputs⟩ := observed.v5 first
  exact ⟨raw, inputs, outputs, observed.v6 second⟩

end Downstream.SourceAuthority
