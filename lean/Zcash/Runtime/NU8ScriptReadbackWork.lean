module

public import Zcash.Experimental.NU8.Resources.Collection

@[expose] public section

namespace Zcash.Runtime.NU8ScriptReadbackWork

open Zcash.Experimental.NU8 Acceptance Authorization Resources
open Zcash.Pools.Transparent.Script Zcash.Validation.Historical

/-- The extra replay work counts only owned computations in the readback,
not native calls, VM instructions, or elapsed time. The executed callback
work (including any speculation) remains in the scheduler's event meter. -/
def selected (profile : ScriptLocal.Profile) : VM.Event → Nat
  | .attempt _ => 0
  | .hash .. => profile.hash.isSome.toNat
  | .verify .. => profile.verify.isSome.toNat

/-- Instrument the one short-circuit pass on a record without changing its
checker. Unowned and attempt events cost no primitive recomputation. -/
def checked (profile : ScriptLocal.Profile) : List VM.Event → Bool × Nat
  | [] => (true,0)
  | e :: es =>
    let n := selected profile e
    if Legacy.scriptEventCheck profile e then
      let rest := checked profile es
      (rest.1,n + rest.2)
    else (false,n)

private theorem selected_le (profile : ScriptLocal.Profile) (e : VM.Event) : selected profile e ≤ 1 := by
  cases e with
  | attempt => exact Nat.zero_le _
  | hash => cases h : profile.hash.isSome <;> simp [selected,h]
  | verify => cases h : profile.verify.isSome <;> simp [selected,h]

theorem checked_exact (profile : ScriptLocal.Profile) (events : List VM.Event) :
    (checked profile events).1 = events.all (Legacy.scriptEventCheck profile) ∧
      (checked profile events).2 ≤ events.length := by
  induction events with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons e es ih =>
    have here := selected_le profile e
    cases h : Legacy.scriptEventCheck profile e <;> simp only [checked,h,List.all_cons,List.length_cons,
      Bool.false_eq_true,↓reduceIte,Bool.false_and,Bool.true_and]
    · exact ⟨trivial,Nat.le_trans here (Nat.succ_le_succ (Nat.zero_le _))⟩
    · exact ⟨ih.1,by omega⟩

private theorem sum_bound (profile : ScriptLocal.Profile) (events : α → List VM.Event) (rows : List α) :
    (rows.map (fun r => (checked profile (events r)).2)).sum ≤ (rows.map (fun r => (events r).length)).sum := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (checked_exact profile (events r)).2 ih

/-- Maximum additional primitive evaluations admitted by the selected gate on
this transcript. A disabled owner or earlier refusal can reduce the actual
work. No additional transcript bytes are budgeted. -/
def allowance (profile : ScriptLocal.Profile) (a : Answers) : Nat :=
  (a.scripts.legacy.records.map (fun r => (checked profile r.events).2)).sum +
  (a.old.records.map (fun r => (checked profile r.events).2)).sum

/-- Use the existing source-bound limits of both VM families to reserve this
additional local pass. This does not inflate the native exchange counts. -/
theorem source_bound {p a} (aligned : Attempt.Aligned p a) (profile : ScriptLocal.Profile) :
    allowance profile a ≤ Attempt.collectionBudget true p .legacyEvents +
      Attempt.collectionBudget true p .oldEvents := by
  have legacy := Attempt.collected_bound aligned true .legacyEvents
  have old := Attempt.collected_bound aligned true .oldEvents
  change (a.scripts.legacy.records.map (·.events.length)).sum ≤ _ at legacy
  change (a.old.records.map (·.events.length)).sum ≤ _ at old
  exact Nat.add_le_add (Nat.le_trans (sum_bound profile Legacy.Record.events _) legacy)
    (Nat.le_trans (sum_bound profile OldScript.Record.events _) old)

end Zcash.Runtime.NU8ScriptReadbackWork
