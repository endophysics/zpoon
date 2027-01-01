module

public import Zcash.Chain.Historical.BranchLedgerProofs
public import Zcash.Chain.Historical.Ironwood.LocalRetained
public import Zcash.Chain.Historical.ReserveInstallation
public import Zcash.Validation.Historical.ModernPresence

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Upgrades.Historical
open Zcash.Validation.Historical.ModernPresence

/-- The selected original-transaction rule is indexed by the same occurrences
as the installed edge. Mixed versions do not select separate block eras. -/
structure EdgeModernPresence (edge : Edge) : Prop where
  era : sourceEraAt edge.before.profile.consensus (edge.before.height + 1) = some edge.result.prepared.era
  v5 : ∀ {index : Nat} {view : Zcash.Transaction.V5.View},
    edge.result.commitments.projection.view.transactions[index]? = some (.v5 view) →
    view.cursor.bytes = edge.source.raw ∧ V5Inputs view ∧ V5Outputs view
  v6 : ∀ {index : Nat} {view : Zcash.Transaction.V6.View},
    edge.result.commitments.projection.view.transactions[index]? = some (.v6 view) →
    view.cursor.bytes = edge.source.raw ∧ V6Inputs view ∧ V6Outputs view

/-- Local modes and comparator-backed modes use the same checked accounting
and contextual transaction admission. Their different receipt and primitive
truth requirements are not part of either authority selection. -/
theorem Edge.sourceAuthority {sha hash} {edge : Edge}
    (source : MixedBlockValidation.PreparedSource sha hash edge.before
      ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result.checked.scope)
    (ready : prepareBlock edge.before edge.result.commitments.projection.block edge.source.receivedAt =
      .ok edge.result.prepared)
    (completed : SourceCompletionRules edge.result.prepared edge.result.completion edge.after) :
    InstalledDeferred edge.before edge.result.prepared edge.after ∧ EdgeModernPresence edge := by
  refine ⟨mixed_installedDeferred source completed, source.admission.eraSelected, ?_, ?_⟩
  · intro index view selected
    obtain ⟨_, bytes, _, _, _, _, inputs, outputs⟩ := prepared_v5 source ready selected
    exact ⟨bytes, inputs, outputs⟩
  · intro index view selected
    obtain ⟨_, bytes, _, _, _, _, inputs, outputs⟩ := prepared_v6 source ready selected
    exact ⟨bytes, inputs, outputs⟩

/-- An observation of the actual checked retained result discharges the
preparation and installation premises. A detached parent or recomputed
post-state cannot be substituted here. -/
theorem Observed.sourceAuthority {sha hash sinsemilla pedersen edge}
    (observed : Observed sha hash sinsemilla pedersen edge) :
    InstalledDeferred edge.before edge.result.prepared edge.after ∧ EdgeModernPresence edge := by
  obtain ⟨⟨prepared, _, _, _, completed⟩, ready, _⟩ := observed.note.observation.source
  exact edge.sourceAuthority prepared ready completed

/-- The selected local receipt schedule discharges the same source and
installation claims for the result returned by its finisher. -/
theorem Edge.sourceAuthorityWith {mode sha hash} {edge : Edge}
    (source : MixedBlockValidation.SourceWith mode sha hash edge.before
      ⟨edge.source.raw, 0, edge.source.raw.size⟩ edge.source.receivedAt edge.result)
    (ready : prepareBlock edge.before edge.result.commitments.projection.block edge.source.receivedAt =
      .ok edge.result.prepared) :
    InstalledDeferred edge.before edge.result.prepared edge.after ∧ EdgeModernPresence edge :=
  edge.sourceAuthority source.1 ready source.2.2.2.2

/-- The selected finisher gives the exact filtered receipt mode, original
preparation and installation. No native observation of an omitted job is
required on a locally authorized replacement. -/
theorem LocalProofObserved.sourceAuthority {p check mode keys edge}
    (observed : LocalProofObserved p check mode keys edge) :
    InstalledDeferred edge.before edge.result.prepared edge.after ∧ EdgeModernPresence edge := by
  obtain ⟨out,same,done⟩ := observed
  have selected := done.source.selected
  have ready := done.source.prepareBlock
  rw [same] at selected ready
  exact edge.sourceAuthorityWith selected ready

/-- Fresh checked replacement edges use the same authorities as arrival-order
validation. The original source and actual parent are those of each rebuilt
edge, never read from the discarded suffix. -/
theorem Forward.sourceAuthority {sha hash sinsemilla pedersen base fresh tip}
    (forward : Forward sha hash sinsemilla pedersen base fresh tip) :
    tip.state.profile = base.state.profile ∧
      ∀ edge ∈ fresh, InstalledDeferred edge.before edge.result.prepared edge.after ∧ EdgeModernPresence edge := by
  induction forward with
  | here => simp
  | next _ observed ih =>
    have current := observed.sourceAuthority
    refine ⟨current.1.sameProfile.trans ih.1, ?_⟩
    intro edge member
    rcases List.mem_append.mp member with earlier | latest
    · exact ih.2 edge earlier
    · simp only [List.mem_singleton] at latest
      subst edge
      exact current

/-- On a retained edge that extends an independently interpreted public
prefix, the bound deployment schedule derives the predecessor reserve and
hence ZIP 271 agreement at the actual installed result. The public schedule
check examines the retained parent profile, not a supplied reserve value. -/
theorem FullSource.publicNu61Installed {primitives} {parent : Path} {input : Input}
    {result : MixedBlockValidation.Accepted} {sha hash}
    (history : FullSource primitives parent)
    (network : Zcash.Network.Network)
    (schedule : checkPublicNu61ReserveSchedule network parent.state.profile.consensus = true)
    (predecessor : parent.state.height + 1 = publicNu61Activation network)
    (source : MixedBlockValidation.PreparedSource sha hash parent.state
      ⟨input.raw, 0, input.raw.size⟩ input.receivedAt result.checked.scope)
    (completed : SourceCompletionRules result.prepared result.completion result.after) :
    PublicNu61Installed parent.state result.prepared result.after :=
  SourceAcceptedHistory.publicNu61Installed primitives network ((checkPublicNu61ReserveSchedule_iff _ _).mp schedule)
    history.accepted predecessor source.binding.1 (mixed_installedDeferred source completed)

/-- Apply the public corollary directly to the returned selected-mode result
on the retained parent. The source certificate supplies both the accounting
from preparation and the installed completion; no separate delta is passed. -/
theorem FullSource.publicNu61InstalledWith {primitives} {parent : Path} {input : Input}
    {result : MixedBlockValidation.Accepted} {mode sha hash}
    (history : FullSource primitives parent)
    (network : Zcash.Network.Network)
    (schedule : checkPublicNu61ReserveSchedule network parent.state.profile.consensus = true)
    (predecessor : parent.state.height + 1 = publicNu61Activation network)
    (source : MixedBlockValidation.SourceWith mode sha hash parent.state
      ⟨input.raw, 0, input.raw.size⟩ input.receivedAt result) :
    PublicNu61Installed parent.state result.prepared result.after :=
  history.publicNu61Installed network schedule predecessor (input := input) source.1 source.2.2.2.2

end Zcash.Chain.Historical.Branch
