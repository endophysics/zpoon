module

public import Zcash.Experimental.NU8.Acceptance.Domain
public import Zcash.Experimental.NU8.Acceptance.StateProofs
public import Zcash.Experimental.NU8.Zip219.RuleProofs
public import Zcash.Validation.Historical.HistorySpec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical Zcash.Header.Historical Zcash.Network.Historical
open Zcash.Validation.Historical.CheckedHistory Zcash.Upgrades.Historical

namespace Deployment

theorem enabled_iff (p a) : enabled p a = true ↔ Admissible p a := by
  simp only [enabled, Bool.and_eq_true, decide_eq_true_eq, Zip219.validProfile_iff,
    Admissible, and_assoc]

/-- Selection entails the independent DTO integer bounds, not merely the
semantic parameter checks. -/
theorem Admissible.wireRepresentable {p a} (valid : Admissible p a) :
    WireRepresentable p.consensus := by
  exact valid.2.1.2.2.2.2.2.2.2.2.2.2.2.2

theorem select_iff (p h a) : select p h = .ok (.modern a) ↔
    Admissible p a ∧ Within p h ∧ a ≤ h := by
  constructor
  · unfold select
    split
    · intro e; contradiction
    · rename_i start _
      split
      · intro e; contradiction
      · rename_i valid
        split
        · intro e; contradiction
        · rename_i within
          split
          · rename_i active
            intro e; cases e
            exact ⟨(enabled_iff ..).mp (by simpa using valid),Decidable.byContradiction within,active⟩
          · intro e; cases e
  · rintro ⟨allowed,range,activated⟩
    simp [select, allowed.2.1.1, (enabled_iff ..).mpr allowed, range, activated]

theorem selected_wireRepresentable {p h a} (selected : select p h = .ok (.modern a)) :
    WireRepresentable p.consensus :=
  ((select_iff ..).mp selected).1.wireRepresentable

theorem select_modern {p h a} (selected : select p h = .ok (.modern a)) :
    p.consensus.activations.nu8 = some a ∧ a ≤ h := by
  obtain ⟨valid,_,active⟩ := (select_iff ..).mp selected
  exact ⟨valid.2.1.1,active⟩

theorem select_before {p h a} (valid : Admissible p a) (within : Within p h) (prior : h < a) :
    select p h = .ok .historical := by
  simp [select, valid.2.1.1, (enabled_iff ..).mpr valid, within, Nat.not_le.mpr prior]

theorem Admissible.prerequisite {p a} (ok : Admissible p a) :
    ∃ seed params, p.consensus.activations.nu7 = some seed ∧ p.consensus.nu7 = some params ∧
      1 < seed ∧ seed < a := by
  obtain ⟨_,params,seed,lo,hi,_⟩ := ok.2.1
  cases hs : p.consensus.activations.nu7 <;> simp [hs] at seed lo hi
  cases hp : p.consensus.nu7 <;> simp [hp] at params
  exact ⟨_,_,rfl,rfl,lo,hi⟩

/-- The selected post-NU7 averaging window and the earlier median require
exactly the retained 102+11 headers, whether or not a difficulty exception
can short-circuit evaluation for a particular timestamp. -/
theorem Admissible.window {p a h} (ok : Admissible p a) (active : a ≤ h) :
    required p.consensus h = historicalHeaderCapacity := by
  obtain ⟨seed,params,hs,hp,_,lt⟩ := ok.prerequisite
  simp [required, averagingWindowAt, nu7ActiveAt, activeAt, hs, hp,
    show seed ≤ h by omega, historicalHeaderCapacity]

end Deployment

theorem Configured.admissible {s : State} (c : Configured s) :
    Deployment.Admissible s.profile (s.profile.consensus.activations.nu8.getD 0) :=
  (Deployment.enabled_iff ..).mp c

theorem ActivationCut.deployment {s} (cut : ActivationCut s) (c : Configured s) :
    Deployment.Admissible s.profile (s.height + 1) := by
  have h := c.admissible
  unfold ActivationCut at cut
  rw [cut] at h
  exact h

theorem ActivationCut.no_reseed {s} (cut : ActivationCut s) (c : Configured s) :
    s.reserve = s.nsmValueBalance := by
  obtain ⟨_,_,seed,_,lo,hi⟩ := (cut.deployment c).prerequisite
  exact reserve_after_seed s seed (by omega) (by omega)

/-- A present historical epoch follows from the selected parameters, not a
supplied history flag. Historical ledger provenance supplies its actual MMR. -/
theorem ActivationCut.historicalWindow {s} (cut : ActivationCut s) (c : Configured s) :
    ∃ old, sourceWindowAt s.profile.consensus s.height = some old := by
  have domain := cut.deployment c
  obtain ⟨seed,params,hs,hp,lo,hi⟩ := domain.prerequisite
  have base := domain.1.1
  simp only [validDeployment, Bool.and_eq_true] at base
  have rules : validNu7Parameters s.profile.consensus = true := base.1.2
  simp only [and_assoc] at base
  have valid : validActivations s.profile.consensus.activations = true := base.2.2.1
  unfold ActivationCut at cut
  have active : sourceEraAt s.profile.consensus s.height = some .nu7 := by
    simp only [sourceEraAt, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      sourceActiveAt, cut, hs, hp, rules, decide_eq_true_eq, Nat.not_succ_le_self,
      show seed ≤ s.height by omega]
  rw [sourceWindowAt, active]
  simp [window, historyFormat, historyActivation, hs, show 0 < seed by omega,
    show seed ≤ s.height by omega]

theorem Supported.select {q : Scope} (s : Supported q) :
    Deployment.select q.before.profile (q.before.height + 1) =
      .ok (.modern (q.before.profile.consensus.activations.nu8.getD 0)) :=
  (Deployment.select_iff ..).mpr ⟨s.1.admissible,s.2.2.2.1,s.2.2.1⟩

theorem Supported.no_reseed {q : Scope} (s : Supported q) :
    q.before.reserve = q.before.nsmValueBalance := by
  obtain ⟨_,_,seed,_,lo,hi⟩ := s.1.admissible.prerequisite
  have active := s.2.2.1
  exact reserve_after_seed _ seed (by omega) (by omega)

theorem successor_cutoff (s : State) (g : Nat) (x : Branch.Input) {stop : Nat}
    (boundary : s.profile.consensus.nu8Stop = some stop) (late : stop ≤ s.height + 1) :
    ¬ Supported (scope s g x) := by
  intro h
  have within := h.2.2.2.1.2
  simp [scope, boundary, Nat.not_lt.mpr late] at within

end Zcash.Experimental.NU8.Acceptance
