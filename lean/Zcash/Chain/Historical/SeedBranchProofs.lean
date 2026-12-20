module

public import Zcash.Chain.Historical.SeedProofs
public import Zcash.Chain.Historical.BranchSourceProofs

@[expose] public section

namespace Zcash.Chain.Historical.Seed

open Zcash.Network.Historical Zcash.Validation.Historical Branch

variable {p : Interpreters} {base tip alt : Path} {old fresh : List Edge} {k : Nat}

/-- Read the actually stored preparations. Observations may be pure or staged;
no provider truth for unrelated native authorization jobs is needed. -/
theorem readback (history : Certified p tip) : ∃ g, Origin g ∧ Trace g (entries tip) tip.state := by
  induction history with
  | genesis init => exact ⟨_, ⟨_, _, initializeGenesis_success_origin _ _ _ _ init⟩, .nil _⟩
  | @step parent issued input result prior observed ih =>
    obtain ⟨g, origin, t⟩ := ih
    let edge : Edge := ⟨issued, input, parent.state, result⟩
    have step := (observed.ledgerStep prior.ledgerEpoch.1).1.accepted
    exact ⟨g, origin, by simpa [entries, edge, entry, Edge.after] using Trace.snoc (entry edge) t rfl step⟩

theorem extension (history : Certified p base) (forward : Extension p base old tip) :
    entries tip = entries base ++ old.map entry ∧ Trace base.state (old.map entry) tip.state := by
  refine ⟨by simp [entries, forward.records], ?_⟩
  induction forward with
  | here => exact .nil _
  | @next earlier parent issued input result path observed ih =>
    let edge : Edge := ⟨issued, input, parent.state, result⟩
    have step := (observed.ledgerStep (path.history history).ledgerEpoch.1).1.accepted
    simpa [edge, entry, Edge.after] using Trace.snoc (entry edge) ih rfl step

private theorem empty_trace {b s xs} (t : Trace b xs s) (empty : xs = []) : s = b := by
  cases t with
  | nil => rfl
  | snoc => simp at empty

private theorem parent_at_cut {b s xs} (t : Trace b xs s) :
    (xs.head?.map (·.before.tip)).getD s.tip = b.tip := by
  cases xs with
  | nil => simp [empty_trace t rfl]
  | cons e rest =>
    obtain ⟨mid, before, same, _⟩ := Trace.occurrence (xs := []) t
    simp [same, empty_trace before rfl]

/-- The state identified by the observation is an actual cut with its own
conservation equation. No injectivity of `tip` or of any digest is used. -/
theorem checkpoint_readback (history : Certified p tip) (within : k ≤ tip.state.height) :
    ∃ g middle, Origin g ∧ Trace g ((entries tip).take k) middle ∧ middle.height = k ∧
      Trace middle ((entries tip).drop k) tip.state ∧ (inspect tip k).checkpointTip = middle.tip ∧
      (inspect tip k).checkpointLoss = (losses ((entries tip).take k)).sum ∧
      trackedLedgerValue middle + middle.nsmValueBalance =
        scheduledTotal (sourceBlockSubsidy middle.profile.consensus) k +
          storedNsmSeedCredit middle.profile.consensus k - (inspect tip k).checkpointLoss := by
  obtain ⟨g, o, t⟩ := readback history
  rw [t.length, o.height, Nat.zero_add] at within
  obtain ⟨middle, left, height, right⟩ := t.cut o within
  refine ⟨g, middle, o, left, height, right, ?_, rfl, ?_⟩
  · simpa only [inspect, List.head?_drop] using parent_at_cut right
  · have law := left.conservation o
    rw [height] at law
    exact law

/-- The two current-state flags are exact even when the stronger checkpoint
check fails. Before activation they should not be read as forecast flags. -/
theorem current_bounds (history : Certified p tip) (k : Nat) :
    let r := inspect tip k
    r.lossTotal = (losses (entries tip)).sum ∧
    r.issued + r.stored = r.scheduled + r.credit - r.lossTotal ∧
    (r.storedBound = true ↔ r.issued + r.stored ≤ r.scheduled) ∧
    (r.logicalBound = true ↔ r.issued + r.logical ≤ r.scheduled) := by
  obtain ⟨g, o, t⟩ := readback history
  have law := t.conservation o
  refine ⟨rfl, law, ?_, ?_⟩ <;> simp only [inspect, decide_eq_true_eq] <;> omega

/-- A successful observed budget on a retained execution discharges the
existing supply theorem on its exact loss list. -/
theorem audit_supply {c : Controller} (history : Certified p c.active) (backed : (audit c k).2.backed = true) :
    (∃ g, Certificate g (entries c.active) c.active.state k) ∧
    SourceSeedToUnclaim c.active.state (losses (entries c.active)) ∧
    trackedLedgerValue c.active.state + c.active.state.nsmValueBalance ≤
      scheduledTotal (sourceBlockSubsidy c.active.state.profile.consensus) c.active.state.height := by
  obtain ⟨g, origin, t⟩ := readback history
  have cert := (inspect_backed (k := k) t origin).mp backed
  exact ⟨⟨g, cert⟩, cert.credit, cert.supply⟩

/-- Undo selects the prefix of this very trace. If it cuts through the
checkpoint, transport requires that the first discarded edge is already
subject to exact claim. An earlier fork must check its own budget. -/
theorem retain (history : Certified p base) (discard : Extension p base old tip)
    (backed : (inspect tip k).backed = true)
    (safe : k ≤ (entries base).length ∨
      sourceActiveAt base.state.profile.consensus.activations.nu6 (base.state.height + 1) = true) :
    (inspect base (min k (entries base).length)).backed = true := by
  obtain ⟨g, o, left⟩ := readback history
  obtain ⟨spine, right⟩ := extension history discard
  have whole := left.append right
  rw [← spine] at whole
  have cert := (inspect_backed whole o).mp backed
  rw [spine] at cert
  apply (inspect_backed left o).mpr
  by_cases contains : k ≤ (entries base).length
  · rw [Nat.min_eq_left contains]
    exact cert.retain left right contains
  · have earlier := Nat.le_of_not_ge contains
    rw [Nat.min_eq_right earlier]
    exact cert.relocate left right earlier (safe.resolve_left contains)

theorem rewind_backing {generation keys} (history : Certified p tip)
    (selected : rewind generation tip keys = .ok base) (backed : (inspect tip k).backed = true)
    (safe : k ≤ (entries base).length ∨
      sourceActiveAt base.state.profile.consensus.activations.nu6 (base.state.height + 1) = true) :
    Certified p base ∧ (inspect base (min k (entries base).length)).backed = true := by
  obtain ⟨prior, _, discarded, _⟩ := rewind_cut history selected
  exact ⟨prior, retain prior discarded backed safe⟩

theorem extend (history : Certified p base) (forward : Extension p base fresh alt)
    (backed : (inspect base k).backed = true) : (inspect alt k).backed = true := by
  obtain ⟨g, o, left⟩ := readback history
  obtain ⟨spine, right⟩ := extension history forward
  have cert := ((inspect_backed left o).mp backed).extend right
  rw [← spine] at cert
  exact (inspect_backed cert.trace o).mpr cert

/-- The published branch always has its own checked trace. The successful
switch is not conditional on backing. Transfer and the supply bound are
available only on a justified common cut, or by fresh checking at the tip. -/
theorem switch_audit {check : Checker Id} (sound : Refines p check) {c : Controller} {keys blocks}
    (history : Certified p c.active) (success : (switchM check c keys blocks).failure = none) :
    let next := (switchM check c keys blocks).published
    Certified p next.active ∧ c.generation < next.generation ∧
    ∃ base old fresh, Certified p base ∧ Extension p base old c.active ∧ Extension p base fresh next.active ∧
      fresh.map Edge.source = blocks.map Candidate.source ∧
      entries next.active = entries base ++ fresh.map entry ∧
      (∀ k, (audit c k).2.backed = true → (k ≤ (entries base).length ∨
        sourceActiveAt base.state.profile.consensus.activations.nu6 (base.state.height + 1) = true) →
        (audit next (min k (entries base).length)).2.backed = true) ∧
      (∀ k, (audit next k).2.backed = true →
        (∃ g, Certificate g (entries next.active) next.active.state k) ∧
        SourceSeedToUnclaim next.active.state (losses (entries next.active)) ∧
        trackedLedgerValue next.active.state + next.active.state.nsmValueBalance ≤
          scheduledTotal (sourceBlockSubsidy next.active.state.profile.consensus) next.active.state.height) := by
  obtain ⟨published, newer, base, old, fresh, prior, discard, forward, sources⟩ := switch_success sound history success
  exact ⟨published, newer, base, old, fresh, prior, discard, forward, sources, (extension prior forward).1,
    fun _ h safe => extend prior forward (retain prior discard h safe), fun _ h => audit_supply published h⟩

theorem failed_switch {check : Checker Id} {c : Controller} {keys blocks}
    (failed : (switchM check c keys blocks).failure ≠ none) (k : Nat) :
    let next := (switchM check c keys blocks).published
    next.active = c.active ∧ (audit next k).2 = (audit c k).2 ∧ c.generation < next.generation := by
  have preserved := atomic_failure failed
  exact ⟨preserved, congrArg (fun path => inspect path k) preserved, switch_fresh check c keys blocks⟩

/-- Arbitrary continuations include switch, prepare, resume and retirement,
regardless of the observer's answer. No extra state is attached to a proof. -/
theorem noninterference {α : Type} (c : Controller) (k : Nat) (next : Controller → α) :
    (audit c k).1 = c ∧ next (audit c k).1 = next c := ⟨rfl, rfl⟩

end Zcash.Chain.Historical.Seed
