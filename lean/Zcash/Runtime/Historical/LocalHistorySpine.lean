module

public import Zcash.Runtime.Historical.WorkerReplayProofs
public import Zcash.Chain.Historical.SelectionProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical

abbrev Source := State → Input → State → Prop

abbrev Route (source : Source) := Itinerary (fun before (x : Candidate) after => source before x.source after)

/-- The state transition is determined by the deployment, actual parent,
original bytes and received time, independently of issuance and receipts. -/
def Functional (source : Source) : Prop :=
  ∀ {before input a b}, source before input a → source before input b → a = b

private theorem route_append {source : Source} {before middle after first second}
    (left : Route source before first middle) (right : Route source middle second after) :
    Route source before (first ++ second) after := by
  induction left with
  | here => exact right
  | next step _ ih => exact .next step (ih right)

theorem Route.originals {source : Source} {before after xs ys}
    (route : Route source before xs after) (same : xs.map Candidate.source = ys.map Candidate.source) :
    Route source before ys after := by
  induction route generalizing ys with
  | here =>
    cases ys with
    | nil => exact .here
    | cons => simp at same
  | next step _ ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj (by simpa only [List.map_cons] using same)
      exact .next (head ▸ step) (ih tail)

theorem Route.withCandidates {source : Source} {before after xs} {envelope : Candidate → Prop}
    (route : Route source before xs after) (admits : ∀ x ∈ xs, envelope x) :
    Itinerary (fun before input after => source before input.source after ∧ envelope input) before xs after := by
  induction route with
  | here => exact .here
  | @next before x after xs final step _ ih =>
    have first : source before x.source after ∧ envelope x := ⟨step,admits x (List.mem_cons_self ..)⟩
    exact .next first (ih fun y mem => admits y (List.mem_cons_of_mem _ mem))

theorem records_of_suffix {root edges tip} (spine : Suffix root edges tip) :
    tip.records = edges.reverse ++ root.records := by
  induction spine with
  | here => rfl
  | next _ ih => simp only [List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append, ← ih]

theorem Route.deterministic {source : Source} (functional : Functional source) {before a b xs}
    (left : Route source before xs a) (right : Route source before xs b) : a = b := by
  induction left generalizing b with
  | here => cases right; rfl
  | next step _ ih =>
    cases right with
    | next other rest => exact ih ((functional other step) ▸ rest)

private theorem suffix_split {root edges tip} (spine : Suffix root edges tip) (n : Nat)
    (within : n ≤ edges.length) :
    ∃ common, Suffix root (edges.take n) common ∧ Suffix common (edges.drop n) tip := by
  induction spine with
  | here => exact ⟨root, by simpa using Suffix.here (base := root), by simpa using Suffix.here (base := root)⟩
  | @next earlier parent issued input result priorSpine ih =>
    by_cases prior : n ≤ earlier.length
    · obtain ⟨common, left, right⟩ := ih prior
      refine ⟨common, by simpa only [List.take_append_of_le_length prior] using left, ?_⟩
      rw [List.drop_append_of_le_length prior]
      exact Suffix.next (issued := issued) (source := input) (result := result) right
    · have endOfList : n = (earlier ++ [(⟨issued,input,parent.state,result⟩ : Edge)]).length := by
        simp only [List.length_append, List.length_singleton] at within ⊢
        omega
      rw [endOfList, List.take_length, List.drop_length]
      exact ⟨_, .next priorSpine, .here⟩

theorem route_of_suffix {source : Source} {base fresh tip blocks} (spine : Suffix base fresh tip)
    (accepted : ∀ e ∈ fresh, source e.before e.source e.after)
    (order : fresh.map Edge.source = blocks.map Candidate.source) : Route source base.state blocks tip.state := by
  have build (base fresh tip) (spine : Suffix base fresh tip)
      (accepted : ∀ e ∈ fresh, source e.before e.source e.after) :
      Route source base.state (fresh.map (fun e => ⟨e.source, e.result.receipts⟩)) tip.state := by
    induction spine with
    | here => exact .here
    | @next earlier parent issued input result _ ih =>
      rw [List.map_append]
      exact route_append (ih fun e h => accepted e (List.mem_append_left _ h))
        (.next (accepted ⟨issued,input,parent.state,result⟩ (by simp)) .here)
  have canonical := build base fresh tip spine accepted
  exact canonical.originals (by simpa only [List.map_map, Function.comp_def] using order)

/-- All recorded edges are tied to the same exact root and their independent
source transition. The records specify header work and the original source,
not a successful replay from another mutable worker. -/
structure SourceSpine (source : Source) (root : State) (tip : Path) : Prop where
  records : Suffix ⟨root, []⟩ tip.records.reverse tip
  accepted : ∀ edge ∈ tip.records, source edge.before edge.source edge.after

theorem SourceSpine.extend {source root base fresh tip} (history : SourceSpine source root base)
    (spine : Suffix base fresh tip) (accepted : ∀ e ∈ fresh, source e.before e.source e.after) :
    SourceSpine source root tip := by
  induction spine with
  | here => exact history
  | @next earlier parent issued input result _ ih =>
    obtain ⟨prior, valid⟩ := ih (fun e mem => accepted e (List.mem_append_left _ mem))
    refine ⟨?_, ?_⟩
    · simpa only [List.reverse_cons] using Suffix.next (issued := issued) (source := input) (result := result) prior
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact accepted _ (by simp)
      · exact valid e mem

private theorem SourceSpine.atCut {source root tip} (spine : SourceSpine source root tip) (n : Nat)
    (within : n ≤ tip.records.length) :
    ∃ common, Suffix ⟨root, []⟩ (tip.records.reverse.take n) common ∧
      Suffix common (tip.records.reverse.drop n) tip :=
  suffix_split spine.records n (by simpa only [List.length_reverse] using within)

/-- Chronology derives the checked common ancestor on the actual incumbent.
Determinism identifies its state with the selected contender's ancestor even
when their issuance numbers and stored receipt vectors differ. -/
theorem SourceSpine.replacement {source root book} (functional : Functional source)
    (incumbent : SourceSpine source root book.current.active) {tip : Tip}
    (contender : SourceSpine source root tip.path) :
    ∃ base, rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      SourceSpine source root base ∧ base.records.length = cut book.current.active tip.path ∧
      Route source base.state (replacement book tip) tip.path.state := by
  let n := cut book.current.active tip.path
  have bounds := cut_bounds book.current.active tip.path
  obtain ⟨left, priorSpine, removed⟩ := incumbent.atCut n bounds.1
  obtain ⟨right, other, tail⟩ := contender.atCut n bounds.2
  have prefixInput : (book.current.active.records.reverse.take n).map Edge.source =
      (tip.path.records.reverse.take n).map Edge.source := by
    simpa only [List.map_take, originals] using cut_prefix book.current.active tip.path
  let encode : Edge → Candidate := fun edge => ⟨edge.source, edge.result.receipts⟩
  have prefixRoute := route_of_suffix (blocks := (book.current.active.records.reverse.take n).map encode) priorSpine
    (fun e mem => incumbent.accepted e (List.mem_reverse.mp (List.mem_of_mem_take mem)))
    (by simp [encode, Function.comp_def])
  have otherRoute := route_of_suffix (blocks := (book.current.active.records.reverse.take n).map encode) other
    (fun e mem => contender.accepted e (List.mem_reverse.mp (List.mem_of_mem_take mem)))
    (by simpa [encode, Function.comp_def] using prefixInput.symm)
  have same := Route.deterministic (source := source) functional prefixRoute otherRoute
  have undo := removed.restore_all book.current.generation
  have sameUndo : (book.current.active.records.reverse.drop n).reverse =
      book.current.active.records.take (book.current.active.records.length - n) := by
    rw [List.reverse_drop, List.reverse_reverse, List.length_reverse]
  rw [sameUndo] at undo
  have records := records_of_suffix priorSpine
  simp only [List.append_nil] at records
  have leftLength : left.records.length = n := by
    rw [records, List.length_reverse, List.length_take, List.length_reverse, Nat.min_eq_left bounds.1]
  refine ⟨left, undo, ⟨?_, ?_⟩, leftLength, ?_⟩
  · rwa [records, List.reverse_reverse]
  · intro edge mem
    have trimmed : edge ∈ book.current.active.records.reverse.take n := List.mem_reverse.mp (records ▸ mem)
    exact incumbent.accepted edge (List.mem_reverse.mp (List.mem_of_mem_take trimmed))
  · rw [same]
    exact route_of_suffix tail (fun e mem => contender.accepted e (List.mem_reverse.mp (List.mem_of_mem_drop mem)))
      (by simp [Zcash.Chain.Historical.Selection.replacement, n, Function.comp_def])

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
