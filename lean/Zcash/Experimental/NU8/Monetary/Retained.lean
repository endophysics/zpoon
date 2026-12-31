module

public import Zcash.Experimental.NU8.Monetary.History
public import Zcash.Experimental.NU8.Acceptance.LivePath

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory InitialWitness)
open Acceptance.SaplingLifecycle (SuffixOccurrence)
open Acceptance
open Parallel.SpendBatch (TranscriptBad)

/-- Readback indexed by the exact worker ticket, including its source-skip
observation. This is obtained from the reached pipeline, not by accepting a
second state proposed by the caller. -/
def ReturnedSource (m : Acceptance.Meaning) {q : Scope} (ready : Ready q) : Prop :=
  ∃ build c w r a trees mmr, Transition m q ready.after build c w r a trees mmr ∧
    ready.skippedOutputs = skippedOutputValue c.prepared.proposal.rows

/-- Equality of these rows also matches the runtime readback. A same-tip
hash without identical scope, child and measured skip is insufficient. -/
def sourceRow (e : SuffixOccurrence) : Scope × Acceptance.State × Int :=
  (e.request,e.child,skippedOutputValue e.rows)

def retainedRow (e : RetainedCore.Edge) : Scope × Acceptance.State × Int :=
  (Acceptance.scope e.before.view e.issued e.source,e.checked.after,e.checked.skippedOutputs)

def retainedSkipped (records : List RetainedCore.Edge) : Int :=
  (records.map (·.checked.skippedOutputs)).sum

/-- The state and source indices, as well as the ghost inventory, refer to
one retained path. Copies with unrelated openings are not admissible. -/
structure RetainedOpenings (m : Acceptance.Meaning) (p : Zcash.Pools.Orchard.Statement.Primitives)
    (past : Branch.Path) (initial : Inventory) (choice : OpeningChoices p)
    (authority : Historical.Monetary.Occurrence → InitialWitness)
    (path : RetainedCore.Path) (recent : List SuffixOccurrence) (live : Inventory) where
  selected : InventoryHistory m past initial choice authority recent path.state.view live
  records : recent.map sourceRow = path.records.map retainedRow

theorem RetainedOpenings.skipped {m p past initial choice authority path recent live}
    (h : RetainedOpenings m p past initial choice authority path recent live) :
    modernSkipped recent = retainedSkipped path.records := by
  have amount := congrArg (fun rows : List (Scope × Acceptance.State × Int) =>
    (rows.map (·.2.2)).sum) h.records
  simpa only [modernSkipped,retainedSkipped,List.map_map,Function.comp_def,sourceRow,retainedRow] using amount

/-- An empty modern suffix starts with the original historical predecessor,
not a newly seeded ghost inventory. -/
def RetainedOpenings.origin {m p past initial choice authority}
    (start : HistoricalOpenings m past initial choice authority)
    (fidelity : Acceptance.Fidelity m (Acceptance.embed past.state)) :
    RetainedOpenings m p past initial choice authority ⟨.historical past.state,[]⟩ [] initial :=
  ⟨.origin start fidelity,rfl⟩

/-- This witness condition concerns positive occurrences at an eligible
anchor, not their sums or installed balances. The fixed family determines
the output inventory, even if a link requires a private cryptographic proof. -/
def LinkEvidence {m p past initial authority recent out} {q : Scope} {choice : OpeningChoices p}
    (_prior : InventoryHistory m past initial choice authority recent q.before out)
    (after : Acceptance.State) : Prop :=
  ∀ {build c w r a trees mmr}, Transition m q after build c w r a trees mmr →
    SourceLinks m past recent choice authority (SuffixOccurrence.ofTransition q c w r after)

/-- The sealed return and its ordered resolution extend the same inventory
as the original before-image. -/
theorem RetainedOpenings.openReady {m p past initial choice authority path recent live issued source}
    (prior : RetainedOpenings m p past initial choice authority path recent live)
    (ok : Ready (Acceptance.scope path.state.view issued source))
    (seen : ReturnedSource m ok)
    (openings : LinkEvidence (q := Acceptance.scope path.state.view issued source) prior.selected ok.after) :
    ∃ recent' live', Nonempty (RetainedOpenings m p past initial choice authority
      ⟨.modern ok.after, ⟨issued,source,path.state,ok⟩ :: path.records⟩ recent' live') := by
  obtain ⟨build,c,w,r,a,trees,mmr,transition,skip⟩ := seen
  exact ⟨_,_,⟨⟨prior.selected.extend transition (openings transition),
    by simp only [List.map_cons,prior.records,sourceRow,retainedRow,SuffixOccurrence.ofTransition,
      RetainedCore.Phase.view,skip]⟩⟩⟩

/-- A successful undo actually matches the retained edge before-image and
drops its source witness. The inventory is the original ancestor, not a
second independent opening of the earlier state. -/
theorem RetainedOpenings.rewind {m p past initial choice authority path recent live session generation handles base}
    (h : RetainedOpenings m p past initial choice authority path recent live)
    (cut : RetainedCore.rewind session generation path handles = .ok base) :
    ∃ restored, Nonempty (RetainedOpenings m p past initial choice authority base
      (recent.drop handles.length) restored) := by
  induction handles generalizing path recent live with
  | nil =>
    simp only [RetainedCore.rewind, Zcash.Chain.Retained.rewind, Except.ok.injEq] at cut
    subst base
    exact ⟨_,⟨h⟩⟩
  | cons key more ih =>
    rcases path with ⟨phase,records⟩
    cases records with
    | nil => simp [RetainedCore.rewind, Zcash.Chain.Retained.rewind, RetainedCore.undo] at cut
    | cons edge stack =>
      let path : RetainedCore.Path := ⟨phase,edge :: stack⟩
      change RetainedOpenings m p past initial choice authority path recent live at h
      by_cases good : RetainedCore.applicable ⟨path,generation,session⟩ edge key = true
      · have rest : RetainedCore.rewind session generation ⟨edge.before,stack⟩ more = .ok base := by
          simpa [RetainedCore.rewind,Zcash.Chain.Retained.rewind,RetainedCore.undo,path,good] using cut
        rcases h with ⟨spine,order⟩
        generalize stateEq : path.state.view = state at spine
        cases spine with
        | origin _ _ => simp [path] at order
        | next earlier step linked =>
          simp only [path, List.map_cons, List.cons.injEq] at order
          have parent := congrArg (fun row : Scope × Acceptance.State × Int => row.1.before) order.1
          change _ = edge.before.view at parent
          have prior : RetainedOpenings m p past initial choice authority ⟨edge.before,stack⟩ _ _ :=
            ⟨parent ▸ earlier,order.2⟩
          simpa only [List.length_cons,List.drop_succ_cons] using ih prior rest
      · simp [RetainedCore.rewind,Zcash.Chain.Retained.rewind,RetainedCore.undo,path,good] at cut

end Zcash.Experimental.NU8.Monetary
