module

public import Zcash

@[expose] public section

namespace Downstream.Branch

open Zcash.Chain.Historical.Branch
open Zcash.Primitives.Historical

/-- The caller names retained edges, not post-states. Even an unavailable
cut retires the session's pending generation without publishing a prefix. -/
def replace (p : Interpreters) (c : Controller) (ids : List Nat) (blocks : List Candidate) : Outcome :=
  match selectHandles c.generation c.active.records ids with
  | .error e => ⟨retire c, some e, 0⟩
  | .ok keys => switchBranch p c keys blocks

theorem current_history {p ids blocks} {c : Controller} (history : Certified p c.active)
    (ok : (replace p c ids blocks).failure = none) :
    Certified p (replace p c ids blocks).published.active := by
  unfold replace at ok ⊢
  split at ok
  · contradiction
  · exact (switch_success (validate_refines p) (c := c) (blocks := blocks) history ok).1

/-- The selected common cut inherits the old certificate. Only newly
installed occurrences require projection and native-provider premises. -/
theorem replace_fullSource {p ids blocks primitives} {c : Controller}
    (history : Certified p c.active) (source : FullSource primitives c.active)
    (ok : (replace p c ids blocks).failure = none)
    (residual : ∀ edge ∈ (replace p c ids blocks).published.active.records.take blocks.length,
      SourceResidual primitives edge) :
    Certified p (replace p c ids blocks).published.active ∧
    FullSource primitives (replace p c ids blocks).published.active ∧
    Zcash.Chain.Historical.SourceAcceptedHistory primitives
      (replace p c ids blocks).published.active.state := by
  cases h : selectHandles c.generation c.active.records ids <;> simp only [replace, h] at ok residual ⊢
  · contradiction
  · obtain ⟨_, _, _, _, _, _, _, _, _, certified, full, accepted, _⟩ :=
      switch_fullSource (validate_refines p) history source ok residual
    exact ⟨certified, full, accepted⟩

/-- Detaching without replacement needs no new native or projection evidence. -/
theorem replace_empty_fullSource {p ids primitives} {c : Controller}
    (history : Certified p c.active) (source : FullSource primitives c.active)
    (ok : (replace p c ids []).failure = none) :
    FullSource primitives (replace p c ids []).published.active := by
  exact (replace_fullSource history source ok (by intro edge member; simp at member)).2.1

/-- An unavailable cut or failed replacement retains the original certificate. -/
theorem replace_failed_fullSource {p ids blocks primitives} {c : Controller}
    (source : FullSource primitives c.active)
    (failed : (replace p c ids blocks).failure ≠ none) :
    FullSource primitives (replace p c ids blocks).published.active := by
  cases h : selectHandles c.generation c.active.records ids <;> simp only [replace, h] at failed ⊢
  · exact source
  · exact switch_failed_fullSource source failed

end Downstream.Branch
