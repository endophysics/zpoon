module

public import Zcash.Experimental.NU8.Monetary.History
public import Zcash.Experimental.NU8.Acceptance.LivePath

@[expose] public section

namespace Zcash.Experimental.NU8.Monetary

open Zcash.Chain Zcash.Chain.Historical
open Zcash.Chain.Historical.Monetary (Inventory InitialWitness OpeningLookup)
open Acceptance.SaplingLifecycle (SuffixOccurrence)
open Acceptance
open Parallel.SpendBatch (TranscriptBad)

/-- Readback indexed by the exact worker ticket, including its source-skip
observation. This is obtained from the reached pipeline, not by accepting a
second state proposed by the caller. -/
def ReturnedSource (m : Acceptance.Meaning) {q : Scope} (ready : Ready q) : Prop :=
  ∃ build c w r a trees mmr, Transition m q ready.after build c w r a trees mmr ∧
    ready.skippedOutputs = skippedOutputValue c.prepared.proposal.rows

/-- A proof-erased companion to a worker return. Its trace indices do not
erase behind an existential before they are joined to the selected proof
openings. Worker adapters assemble it from the entered stages. -/
structure ReachedSource (m : Acceptance.Meaning) {q : Scope} (ready : Ready q) where
  build : Authorization.PQ.Build
  candidate : Economics.Candidate
  work : Work
  answers : Answers
  authorization : Authorized
  trees : TreesAt
  mmr : MMR
  step : Transition m q ready.after build candidate work answers authorization trees mmr
  skipped : ready.skippedOutputs = skippedOutputValue candidate.prepared.proposal.rows

def ReachedSource.occurrence {m q} {ready : Ready q} (reached : ReachedSource m ready) : SuffixOccurrence :=
  .ofTransition q reached.candidate reached.work reached.answers ready.after

theorem ReachedSource.returned {m q} {ready : Ready q} (reached : ReachedSource m ready) :
    ReturnedSource m ready :=
  ⟨_,_,_,_,_,_,_,reached.step,reached.skipped⟩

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
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash}
    (path : RetainedCore.Path) (recent : List SuffixOccurrence) (live : Inventory) where
  selected : InventoryHistory m past initial choice authority (historic := historic) recent path.state.view live
  records : recent.map sourceRow = path.records.map retainedRow

theorem RetainedOpenings.skipped {m p past initial choice authority historic path recent live}
    (h : RetainedOpenings m p past initial choice authority (historic := historic) path recent live) :
    modernSkipped recent = retainedSkipped path.records := by
  have amount := congrArg (fun rows : List (Scope × Acceptance.State × Int) =>
    (rows.map (·.2.2)).sum) h.records
  simpa only [modernSkipped,retainedSkipped,List.map_map,Function.comp_def,sourceRow,retainedRow] using amount

/-- An empty modern suffix starts with the original historical predecessor,
not a newly seeded ghost inventory. -/
def RetainedOpenings.origin {m p past initial choice authority}
    (start : HistoricalOpenings m past initial choice authority)
    (fidelity : Acceptance.Fidelity m (Acceptance.embed past.state)) :
    RetainedOpenings m p past initial choice authority (historic := start.creators.openingAt)
      ⟨.historical past.state,[]⟩ [] initial :=
  ⟨.origin start fidelity,rfl⟩

/-- Private note/authority agreement at the eligible parent anchor. The
earlier creator need not be assumed live, nor even a member of the
inventory: the selected spine resolves membership, and freshness proves
unspentness. -/
def PositiveLinks {p : Zcash.Pools.Orchard.Statement.Primitives} (m : Acceptance.Meaning)
    (past : Branch.Path) (recent : List SuffixOccurrence) (choice : OpeningChoices p)
    (authority : Historical.Monetary.Occurrence → InitialWitness)
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} (e : SuffixOccurrence) : Prop :=
  ∀ x ∈ (choice.batch e).spends, 0 < x.value → ∃ n,
    SpendLink m past recent choice choice.boundary historic authority e x n

/-- Extraction and creator links refer to the transition that actually
returned this ticket, rather than all proofs of a transition to its state. -/
def OpenedReturn {p : Zcash.Pools.Orchard.Statement.Primitives} (m : Acceptance.Meaning)
    (past : Branch.Path) (recent : List SuffixOccurrence) (choice : OpeningChoices p)
    (authority : Historical.Monetary.Occurrence → InitialWitness)
    {historic : OpeningLookup p Zcash.Primitives.Blake2b256.Model.hash} {q : Scope} (ready : Ready q) : Prop :=
  ∃ build c w r a trees mmr, ∃ step : Transition m q ready.after build c w r a trees mmr,
    ready.skippedOutputs = skippedOutputValue c.prepared.proposal.rows ∧
    (∃ family, choice.Realized (SuffixOccurrence.ofTransition q c w r ready.after) family) ∧
    PositiveLinks m past recent choice authority (historic := historic) (SuffixOccurrence.ofTransition q c w r ready.after)

/-- The sealed return and its ordered resolution extend the same inventory
as the original before-image. -/
theorem RetainedOpenings.openReady {m p past initial choice authority historic path recent live issued source}
    (prior : RetainedOpenings m p past initial choice authority (historic := historic) path recent live)
    (ok : Ready (Acceptance.scope path.state.view issued source))
    (seen : OpenedReturn m past recent choice authority (historic := historic) ok) :
    ∃ fresh, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic)
      ⟨.modern ok.after, ⟨issued,source,path.state,ok⟩ :: path.records⟩ (fresh :: recent) (live.advance (choice.batch fresh))) := by
  obtain ⟨build,c,w,r,a,trees,mmr,transition,skip,openings,links⟩ := seen
  exact ⟨_,⟨⟨prior.selected.extend transition ⟨openings, links⟩,
    by simp only [List.map_cons,prior.records,sourceRow,retainedRow,SuffixOccurrence.ofTransition,
      RetainedCore.Phase.view,skip]⟩⟩⟩

/-- A successful undo actually matches the retained edge before-image and
drops its source witness. The inventory is the original ancestor, not a
second independent opening of the earlier state. -/
theorem RetainedOpenings.rewind {m p past initial choice authority historic path recent live session generation handles base}
    (h : RetainedOpenings m p past initial choice authority (historic := historic) path recent live)
    (cut : RetainedCore.rewind session generation path handles = .ok base) :
    ∃ restored, Nonempty (RetainedOpenings m p past initial choice authority (historic := historic) base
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
      change RetainedOpenings m p past initial choice authority (historic := historic) path recent live at h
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
          have prior : RetainedOpenings m p past initial choice authority (historic := historic) ⟨edge.before,stack⟩ _ _ :=
            ⟨parent ▸ earlier,order.2⟩
          simpa only [List.length_cons,List.drop_succ_cons] using ih prior rest
      · simp [RetainedCore.rewind,Zcash.Chain.Retained.rewind,RetainedCore.undo,path,good] at cut

end Zcash.Experimental.NU8.Monetary
