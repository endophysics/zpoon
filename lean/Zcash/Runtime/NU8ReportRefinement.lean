module

public import Zcash.Runtime.NU8Report
public import Zcash.Runtime.ReportRefinement
import all Zcash.Runtime.ReportRefinement
import all Zcash.Runtime.NU8Report
import all Zcash.Runtime.Report
import all Init.System.IO
import all Init.System.ST
import all Lean.Data.Json.Basic
import Std.Data.TreeMap.Raw.Lemmas
import Init.Data.List.TakeDrop
import Init.Omega

@[expose] public section
namespace Zcash.Runtime.ReportRefinement
open Lean Report

/-- Optional diagnostic elision preserves the value of every present
mandatory field, including the owner, original-source coordinates and
charges. The new omission field is separate from all mandatory names. -/
private theorem attemptSummary_field {row : Json} {name reason : String} {v : Json}
    (mandatory : name ∈ summaryKeys) (present : row.getObjVal? name = .ok v) :
    (attemptSummary row reason).getObjVal? name = .ok v := by
  let includeField (key : String) := (row.getObjVal? key).toOption.map (key, ·)
  let fields := ("diagnosticsOmitted", toJson reason) :: summaryKeys.filterMap includeField
  have different : ("diagnosticsOmitted" :: summaryKeys).Pairwise
      (fun a b => ¬ compare a b = .eq) := by decide
  have dist : fields.Pairwise (fun a b => ¬ compare a.1 b.1 = .eq) := by
    change (("diagnosticsOmitted", toJson reason) :: summaryKeys.filterMap includeField).Pairwise _
    rw [List.pairwise_cons] at different ⊢
    refine ⟨?_, ?_⟩
    · intro entry h
      obtain ⟨key, mem, chosen⟩ := List.mem_filterMap.mp h
      unfold includeField at chosen
      cases hv : (row.getObjVal? key).toOption <;> simp [hv] at chosen
      subst entry
      exact different.1 key mem
    · apply different.2.filterMap includeField
      intro a b neq av ha bv hb
      unfold includeField at ha hb
      cases hva : (row.getObjVal? a).toOption <;> simp [hva] at ha
      cases hvb : (row.getObjVal? b).toOption <;> simp [hvb] at hb
      subst av bv
      exact neq
  have found : (name,v) ∈ fields :=
    List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨name, mandatory, by
      simp [includeField, present, Except.toOption]⟩)
  have get := Std.TreeMap.Raw.getElem?_ofList_of_mem (cmp := compare) (k' := name)
    (by simp) dist found
  unfold attemptSummary Json.mkObj
  change (Json.obj (Std.TreeMap.Raw.ofList fields)).getObjVal? name = .ok v
  simp only [Json.getObjVal?]
  change (match (Std.TreeMap.Raw.ofList fields compare)[name]? with
    | some found => Except.ok found
    | none => Except.error s!"property not found: {name}") = Except.ok v
  rw [get]

private theorem recorded_budget {before : AttemptStats} {budget size : Nat} {width : Option Nat}
    (current : before.retainedBytes ≤ budget) (fit : width.getD 0 ≤ budget - before.retainedBytes) :
    (recorded before width size).retainedBytes ≤ budget := by
  simp only [recorded]
  omega

private theorem recorded_counts (before : AttemptStats) (width : Option Nat) (written : Nat) :
    let next := recorded before width written
    next.bytes = before.bytes + written ∧
      next.retained + next.dropped = before.retained + before.dropped + 1 ∧
      next.retainedBytes = before.retainedBytes + width.getD 0 := by
  cases width <;> simp [recorded] <;> omega

private theorem recordFailed_prefix (before : AttemptStats) (summary : Json) :
    let after := recordFailed before summary
    after.bytes = before.bytes ∧ after.retainedBytes = before.retainedBytes ∧
      after.retained = before.retained ∧ after.dropped = before.dropped + 1 ∧
      after.lastFailed = some (attemptSummary summary "spool") := by
  simp [recordFailed]

end Zcash.Runtime.ReportRefinement
