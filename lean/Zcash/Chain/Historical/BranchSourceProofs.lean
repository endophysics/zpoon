module

public import Zcash.Chain.Historical.BranchProofs
public import Zcash.Validation.Historical.Contracts

@[expose] public section

namespace Zcash.Chain.Historical.Branch

open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Chain.Historical.PoolLedger

/-- The remaining source boundary for an actual replacement occurrence. The
provider contract is about native meanings for this exact prepared job vector;
receipt coverage and the projected state transition come from checked execution. -/
def SourceResidual (primitives : HistoricalPrimitives) (edge : Edge) : Prop :=
  FaithfulBlockProjection primitives edge.source.raw edge.result.commitments.projection.block ∧
  HistoricalProviderContract primitives edge.source.raw edge.before
    edge.result.commitments.projection.block edge.result.prepared edge.result.receipts

private theorem FullSource.pop {primitives tip parent edge}
    (source : FullSource primitives tip)
    (records : tip.records = edge :: parent.records)
    (before : edge.before = parent.state) : FullSource primitives parent := by
  cases source with
  | genesis => simp at records
  | @step previous issued input result prior transition =>
    have heads := List.cons.inj records
    have state := congrArg Edge.before heads.1
    have same : previous = parent := by
      cases previous
      cases parent
      simp_all
    simpa [same] using prior

/-- Cutting a sourced path preserves its original source certificate, including
the genesis certificate. No source certificate for the cut is assumed. -/
theorem FullSource.cut {primitives base edges tip}
    (suffix : Suffix base edges tip) (source : FullSource primitives tip) :
    FullSource primitives base := by
  induction suffix with
  | here => exact source
  | next _ ih =>
    exact ih (source.pop rfl rfl)

/-- Selecting a retained cut transports both independent certificates along
the precise suffix selected by the rewind handles. -/
theorem rewind_fullSource_cut {p : Interpreters} {generation tip keys base primitives}
    (history : Certified p tip) (source : FullSource primitives tip)
    (selected : rewind generation tip keys = .ok base) :
    Certified p base ∧ FullSource primitives base ∧
      ∃ old, Extension p base old tip ∧ old.length = keys.length := by
  obtain ⟨cutHistory, old, discarded, length⟩ := rewind_cut history selected
  exact ⟨cutHistory, source.cut discarded.suffix, old, discarded, length⟩

/-- Checked execution supplies the independent projected step and exact receipt
shapes. Only faithful byte projection and native meanings remain external. -/
theorem Observed.sourceTransition {sha hash sinsemilla pedersen edge primitives}
    (observed : Observed sha hash sinsemilla pedersen edge)
    (parent : AcceptedHistory edge.before) (residual : SourceResidual primitives edge) :
    SourceRawBlockTransition primitives edge.source.raw edge.before
      edge.result.commitments.projection.block edge.source.receivedAt edge.result.receipts edge.after := by
  have step := (observed.ledgerStep parent).1.accepted
  exact ⟨residual.1, edge.result.prepared, step,
    native_meanings_from_exact_shapes primitives edge.source.raw edge.before
      edge.result.commitments.projection.block edge.result.prepared edge.result.receipts
      step.exactReceiptShapes residual.2⟩

/-- Extend the cut certificate along actual observed replacement occurrences,
with the fixed-tree history retained separately at each step. -/
theorem Forward.fullSource {sha hash sinsemilla pedersen base edges tip primitives}
    (forward : Forward sha hash sinsemilla pedersen base edges tip)
    (history : BranchHistory sha hash sinsemilla pedersen base)
    (source : FullSource primitives base)
    (residual : ∀ edge ∈ edges, SourceResidual primitives edge) :
    FullSource primitives tip := by
  induction forward with
  | here => exact source
  | @next earlier parent issued input result path observed ih =>
    have prior : FullSource primitives parent := ih (by
      intro edge member
      exact residual edge (List.mem_append_left _ member))
    have parentHistory := path.history history
    have boundary := residual ⟨issued, input, parent.state, result⟩ (by simp)
    exact .step prior (observed.sourceTransition parentHistory.ledgerEpoch.1 boundary)

/-- The active spine records exactly the reverse of the new chronological
suffix followed by the unchanged retained spine. -/
theorem Forward.records {sha hash sinsemilla pedersen base edges tip}
    (forward : Forward sha hash sinsemilla pedersen base edges tip) :
    tip.records = edges.reverse ++ base.records := by
  induction forward with
  | here => simp
  | next _ _ ih => simp [List.reverse_append, ih]

/-- A successful switch composes the old source certificate through the same
retained cut as the lower-assurance fixed-interpreter history. Residuals are
required only for occurrences in the successful replacement suffix. -/
theorem switch_fullSource {p : Interpreters} {check : Checker Id} (sound : Refines p check)
    {c : Controller} {keys blocks primitives} (history : Certified p c.active)
    (source : FullSource primitives c.active)
    (success : (switchM check c keys blocks).failure = none)
    (residual : ∀ edge ∈ (switchM check c keys blocks).published.active.records.take blocks.length,
      SourceResidual primitives edge) :
    ∃ base old fresh,
      rewind c.generation c.active keys = .ok base ∧
      Certified p base ∧ FullSource primitives base ∧
      Extension p base old c.active ∧
      Extension p base fresh (switchM check c keys blocks).published.active ∧
      fresh.map Edge.source = blocks.map Candidate.source ∧
      Certified p (switchM check c keys blocks).published.active ∧
      FullSource primitives (switchM check c keys blocks).published.active ∧
      SourceAcceptedHistory primitives (switchM check c keys blocks).published.active.state ∧
      SourceMonetaryHistory (switchM check c keys blocks).published.active.state := by
  cases cut : rewind c.generation c.active keys with
  | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, pure] at success
  | ok base =>
    obtain ⟨baseHistory, baseSource, old, discarded, _⟩ := rewind_fullSource_cut history source cut
    cases built : rebuildM check ⟨base, c.generation⟩ 0 blocks with
    | error e => simp [switchM, Zcash.Chain.Retained.switchM, cut, bind, pure, built, settle, Zcash.Chain.Retained.settle] at success
    | ok result =>
      obtain ⟨fresh, replacement, sources, _⟩ := rebuild_history sound (base := base) .here built
      simp only [List.nil_append] at replacement
      have published : (switchM check c keys blocks).published.active = result.active := by
        simp only [switchM, Zcash.Chain.Retained.switchM, cut, bind, pure, built, settle, Zcash.Chain.Retained.settle]
        split <;> rfl
      have lengths : fresh.length = blocks.length := by
        simpa using congrArg List.length sources
      have freshRecords : result.active.records.take blocks.length = fresh.reverse := by
        rw [replacement.records, ← lengths]
        simp
      have finalSource := replacement.fullSource baseHistory baseSource (by
        intro edge member
        apply residual edge
        rw [published, freshRecords]
        simpa using member)
      have finalHistory := replacement.history baseHistory
      rw [published]
      exact ⟨base, old, fresh, rfl, baseHistory, baseSource, discarded, replacement, sources,
        finalHistory, finalSource, finalSource.accepted, finalHistory.ledgerEpoch.2.2.1⟩

/-- An empty successful replacement needs no new projection or native premise. -/
theorem switch_empty_fullSource {p : Interpreters} {check : Checker Id} (sound : Refines p check)
    {c : Controller} {keys primitives} (history : Certified p c.active)
    (source : FullSource primitives c.active)
    (success : (switchM check c keys []).failure = none) :
    FullSource primitives (switchM check c keys []).published.active ∧
    Certified p (switchM check c keys []).published.active := by
  obtain ⟨_, _, _, _, _, _, _, _, _, finalHistory, finalSource, _, _⟩ :=
    switch_fullSource sound history source success (by
      intro edge member
      simp at member)
  exact ⟨finalSource, finalHistory⟩

/-- Failure preserves the original certificate, independent of any speculative
prefix or replacement boundary obligations. -/
theorem switch_failed_fullSource {check : Checker Id} {c : Controller} {keys blocks primitives}
    (source : FullSource primitives c.active)
    (failed : (switchM check c keys blocks).failure ≠ none) :
    FullSource primitives (switchM check c keys blocks).published.active := by
  rw [atomic_failure failed]
  exact source

end Zcash.Chain.Historical.Branch
