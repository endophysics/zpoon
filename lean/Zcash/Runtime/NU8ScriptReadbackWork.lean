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

private def checkedRows (profile : ScriptLocal.Profile) (events : α → List VM.Event) :
    List α → Bool × Nat
  | [] => (true,0)
  | r :: rs =>
    let here := checked profile (events r)
    if here.1 then
      let tail := checkedRows profile events rs
      (tail.1,here.2 + tail.2)
    else here

private theorem checkedRows_exact (profile : ScriptLocal.Profile) (events : α → List VM.Event)
    (rows : List α) :
    (checkedRows profile events rows).1 = rows.all (fun r => (events r).all (Legacy.scriptEventCheck profile)) ∧
    (checkedRows profile events rows).2 ≤ (rows.map (fun r => (checked profile (events r)).2)).sum := by
  induction rows with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons r rs ih =>
    rw [List.all_cons, ← (checked_exact profile (events r)).1]
    simp only [checkedRows,List.map_cons,List.sum_cons]
    split <;> rename_i passed
    · simp [passed,ih.1,Nat.add_le_add_left ih.2]
    · have stopped := Bool.eq_false_iff.mpr passed
      simp [stopped,Nat.le_add_right]

/-- Maximum additional primitive evaluations admitted by the selected gate on
this transcript. A disabled owner or earlier refusal can reduce the actual
work. No additional transcript bytes are budgeted. -/
def allowance (profile : ScriptLocal.Profile) (a : Answers) : Nat :=
  (a.scripts.legacy.records.map (fun r => (checked profile r.events).2)).sum +
  (a.old.records.map (fun r => (checked profile r.events).2)).sum

private def checkedRecords (profile : ScriptLocal.Profile) (events : α → List VM.Event)
    (rows : List α) : Bool × Nat :=
  if !profile.enabled then (true,0) else checkedRows profile events rows

private theorem checkedRecords_exact (profile : ScriptLocal.Profile) (events : α → List VM.Event)
    (rows : List α) :
    (checkedRecords profile events rows).1 =
      (!profile.enabled || rows.all fun r => (events r).all (Legacy.scriptEventCheck profile)) ∧
    (checkedRecords profile events rows).2 ≤ (rows.map (fun r => (checked profile (events r)).2)).sum := by
  cases h : profile.enabled <;>
    simp [checkedRecords,h,(checkedRows_exact profile events rows).1,(checkedRows_exact profile events rows).2]

private def checkedBoth (profile : ScriptLocal.Profile) (a : Policy.Answers)
    (old : OldScript.Transcript) : Bool × Nat :=
  let v7 := checkedRecords profile Legacy.Record.events a.legacy.records
  if v7.1 then
    let history := checkedRecords profile OldScript.Record.events old.records
    (history.1,v7.2 + history.2)
  else v7

private theorem checkedBoth_exact (profile : ScriptLocal.Profile) (a : Answers) :
    (checkedBoth profile a.scripts a.old).1 = Transparent.scriptCheck profile a.scripts a.old ∧
    (checkedBoth profile a.scripts a.old).2 ≤ allowance profile a := by
  obtain ⟨v7, work⟩ := checkedRecords_exact profile Legacy.Record.events a.scripts.legacy.records
  obtain ⟨old, history⟩ := checkedRecords_exact profile OldScript.Record.events a.old.records
  unfold checkedBoth Transparent.scriptCheck Legacy.scriptCheck allowance
  dsimp only
  split
  · rename_i pass
    simp [← v7, ← old, pass, Nat.add_le_add work history]
  · rename_i stop
    simp [← v7, Bool.eq_false_iff.mpr stop, Nat.le_trans work (Nat.le_add_right ..)]

abbrev Result := Except Transparent.Failure Policy.PolicyChecked

private def record (checks : Bool × Nat) (ok bad : Result) : Result × Nat :=
  (if checks.1 then ok else bad, checks.2)

/-- Meter the selected check visits after the ordinary result, including the
first bad event. The disabled default traverses neither transcript; a PQ
or charging refusal reaches only the V7 checks. -/
@[no_expose] def measured (profile : ScriptLocal.Profile) (a : Policy.Answers)
    (old : OldScript.Transcript) : Result → Result × Nat
  | .error (.consensusScript j i e) =>
    record (checkedBoth profile a old) (.error (.consensusScript j i e)) (.error (.providerOld .association))
  | .error e =>
    if Transparent.readbackLegacy e then
      record (checkedRecords profile Legacy.Record.events a.legacy.records) (.error e)
        (.error (.providerPolicy (.authorization "association")))
    else (.error e,0)
  | .ok r =>
    record (checkedBoth profile a old) (.ok r) (.error (.providerPolicy (.authorization "association")))

theorem measured_exact (profile : ScriptLocal.Profile) (a : Answers) (result : Result) :
    (measured profile a.scripts a.old result).1 = Transparent.guardResult profile a.scripts a.old result ∧
    (measured profile a.scripts a.old result).2 ≤ allowance profile a := by
  obtain ⟨v7, work⟩ := checkedRecords_exact profile Legacy.Record.events a.scripts.legacy.records
  change _ = Legacy.scriptCheck profile a.scripts.legacy.records at v7
  obtain ⟨both, bound⟩ := checkedBoth_exact profile a
  unfold measured
  split
  · simp [Transparent.guardResult,record,both,bound]
  · rename_i e _
    rw [Transparent.guardResult] <;> try assumption
    cases Transparent.readbackLegacy e
    · simp
    · have visits : (checkedRecords profile Legacy.Record.events a.scripts.legacy.records).2 ≤ allowance profile a :=
        Nat.le_trans work (Nat.le_add_right ..)
      cases checked : Legacy.scriptCheck profile a.scripts.legacy.records <;>
        simp [record,v7,checked,visits]
  · simp [Transparent.guardResult,record,both,bound]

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

theorem measured_bound {p a} (aligned : Attempt.Aligned p a) (profile : ScriptLocal.Profile)
    (result : Result) :
    (measured profile a.scripts a.old result).2 ≤ Attempt.collectionBudget true p .legacyEvents +
      Attempt.collectionBudget true p .oldEvents :=
  Nat.le_trans (measured_exact profile a result).2 (source_bound aligned profile)

end Zcash.Runtime.NU8ScriptReadbackWork
