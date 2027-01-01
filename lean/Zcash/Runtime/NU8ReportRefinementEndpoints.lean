module

public import Zcash.Runtime.NU8ReportRefinement
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.ReportRefinement
import Zcash.Runtime.NU8MonetaryReadback
import Zcash.Experimental.NU8.Selection.Atomic
import all Init.System.IO
import all Init.System.ST

namespace Zcash.Runtime.ReportRefinement
open Lean Report Zcash.Experimental.NU8.Acceptance
open Zcash.Experimental.NU8.Selection (owner detach)

private theorem acceptance_reply (basis : String) (r : NU8Prefix.Replay)
    (past : Zcash.Chain.Historical.Branch.Path) (result : NU8Acceptance.Result)
    (invocation frameBytes : Nat) (batch : Option NU8BatchOwner.Handle) (attempts : Option Attempts) :
    NU8Acceptance.reply basis r past result invocation frameBytes batch attempts =
      deliver (NU8Acceptance.outcomeFrameData invocation result) frameBytes
        (NU8Acceptance.replyDocument basis r past result batch attempts) := rfl

/-- The selected controller supplies the wire owner, progress and both
observations. The pre-command controller is not an input to these fields. -/
private theorem acceptance_snapshot (basis : String) (r : NU8Prefix.Replay)
    (past : Zcash.Chain.Historical.Branch.Path) (result : NU8Acceptance.Result)
    (rows diagnostics : Document) (invocation : Nat) :
    let c := result.outcome.published
    let o := NU8Acceptance.outcomeFrameData invocation result
    let fields := NU8Acceptance.replyFields basis r past result rows diagnostics
    o.invocation = invocation ∧ o.owner = [c.session,c.generation] ∧
      o.progress = result.outcome.progress ∧ o.committed = result.committed ∧
      fields.lookup "session" = some (value c.session) ∧
      fields.lookup "generation" = some (value c.generation) ∧
      fields.lookup "progress" = some (value o.progress) ∧
      fields.lookup "status" = some (value o.status) ∧
      fields.lookup "observed" = some (NU8Prefix.observe r c.active.state) ∧
      fields.lookup "monetary" =
        some (NU8MonetaryReadback.report past past c.active.state c.active.records) ∧
      fields.lookup "attempts" = some rows ∧ fields.lookup "diagnostics" = some diagnostics := by
  cases hPhase : result.outcome.published.active.state <;>
    cases hFailure : result.outcome.failure <;>
    simp only [NU8Acceptance.outcomeFrameData, NU8Acceptance.replyFields, hPhase, hFailure,
      Option.elim, Function.comp_apply] <;>
      exact ⟨True.intro,True.intro,True.intro,True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem selection_report (r : NU8Prefix.Replay) (s : NU8Selection.Session)
    (response : NU8Selection.Response) (invocation frameBytes : Nat) (attempts : Option Attempts) :
    NU8Selection.report r s response invocation frameBytes attempts =
      deliver (NU8Selection.outcomeFrameData invocation s response) frameBytes
        (NU8Selection.reportDocument r s response attempts) := rfl

/-- The selected book supplies the exact state and revision. The frame
and logical report carry the same publication operation, when present. -/
private theorem selection_snapshot (r : NU8Prefix.Replay) (s : NU8Selection.Session)
    (response : NU8Selection.Response) (rows diagnostics : Document) (invocation : Nat)
    (full : response.full = true) :
    let active := s.book.current.active
    let o := NU8Selection.outcomeFrameData invocation s response
    let fields := NU8Selection.reportFields r s response rows diagnostics
    o.invocation = invocation ∧ o.progress = response.progress ∧
      o.committed = response.publication.committed ∧
      fields.lookup "operation" = o.operation.map value ∧
      fields.lookup "owner" = some (value o.owner) ∧
      fields.lookup "progress" = some (value o.progress) ∧
      fields.lookup "status" = some (value o.status) ∧
      fields.lookup "state" = some (NU8Prefix.observe r active.image.phase) ∧
      fields.lookup "monetary" = some (NU8MonetaryReadback.image r.controller.active active.image) ∧
      fields.lookup "attempts" = some rows ∧ fields.lookup "diagnostics" = some diagnostics := by
  simp only [NU8Selection.outcomeFrameData, NU8Selection.reportFields, full, ite_true]
  refine ⟨True.intro,True.intro,True.intro,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases response.publication <;> rfl

/-- The worker's exact, owner-checked detach command takes the same
`detachResponse` branch as the publication-boundary proof below. -/
private theorem selection_detach_command
    {r : NU8Prefix.Replay} {s : NU8Selection.Session} {line : String}
    {old providers attempts exchange tree memo action} {j : Json} {obj} {rank : Nat} {full : Bool}
    (parsed : Json.parse line = .ok j) (canonical : j.compress = line)
    (objectRead : j.getObj? = .ok obj) (size : obj.size = 4)
    (current : (j.getObjVal? "owner" >>= NU8Selection.readOwner) = .ok (owner s.book))
    (name : j.getObjValAs? String "op" = .ok "detach") (observed : j.getObjValAs? Bool "observe" = .ok full)
    (target : j.getObjValAs? Nat "rank" = .ok rank) :
    NU8Selection.operate r s line old providers attempts exchange tree memo action =
      pure (NU8Selection.detachResponse s rank full) := by
  simp [NU8Selection.operate, parsed, canonical, objectRead, size, current, name, observed, target]

/-- A successful explicit undo publishes the returned ancestor book even
though the legacy status is `checked`. A refusal retains the former book
and its owner without claiming any commit. -/
private theorem selection_detach_snapshot (before : NU8Selection.Session)
    (rank invocation : Nat) (full : Bool) :
    let selected := NU8Selection.detachResponse before rank full
    let o := NU8Selection.outcomeFrameData invocation selected.1 selected.2
    o.operation = some "detach" ∧ o.progress = 0 ∧
    match detach before.book rank with
    | .ok next =>
      let key := owner next
      selected.1.book = next ∧ selected.2.status = .checked ∧
      o.owner = [key.session,key.generation,key.revision] ∧ o.committed = true
    | .error status =>
      let key := owner before.book
      selected.1 = before ∧ selected.2.status = status ∧
      o.owner = [key.session,key.generation,key.revision] ∧ o.committed = false := by
  cases h : detach before.book rank <;>
    simp [NU8Selection.detachResponse, h, NU8Selection.outcomeFrameData,
      NU8Selection.PublicationEffect.operation, NU8Selection.PublicationEffect.committed]

/-- The retained ancestor theorem determines the acknowledgement's exact
session, fresh undo generation, and unchanged journal revision. -/
private theorem selection_detach_ancestor_owner {v root next} (before : NU8Selection.Session)
    (rank invocation : Nat) (full : Bool)
    (history : Zcash.Experimental.NU8.Selection.Valid v root
      before.book.current.session before.book.current.active)
    (succeeded : detach before.book rank = .ok next) :
    let selected := NU8Selection.detachResponse before rank full
    let o := NU8Selection.outcomeFrameData invocation selected.1 selected.2
    o.owner = [before.book.current.session,before.book.current.generation + 1,before.book.journal.revision] ∧
      o.operation = some "detach" ∧ o.committed = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,session,generation,journal,_⟩ :=
    Zcash.Experimental.NU8.Selection.Atomic.detach_success history succeeded
  simp [NU8Selection.detachResponse, succeeded, NU8Selection.outcomeFrameData,
    NU8Selection.PublicationEffect.operation, NU8Selection.PublicationEffect.committed,
    owner, session, generation, journal]

/-- The publish command's result uses the book returned by its rechecked
replacement, not merely the requested ticket or the incumbent owner. -/
private theorem selection_publish_snapshot (before : NU8Selection.Session)
    (rank invocation : Nat) (full : Bool) (result : Zcash.Experimental.NU8.Selection.Result) :
    let selected := NU8Selection.publishResponse before rank full result
    let o := NU8Selection.outcomeFrameData invocation selected.1 selected.2
    let key := owner result.book
    selected.1.book = result.book ∧ o.owner = [key.session,key.generation,key.revision] ∧
      o.operation = some "publish" ∧ (o.committed = true ↔ result.status = .published) := by
  simp [NU8Selection.publishResponse, NU8Selection.outcomeFrameData,
    NU8Selection.PublicationEffect.operation, NU8Selection.PublicationEffect.committed]

private theorem selection_issued (r : NU8Prefix.Replay) (s : NU8Selection.Session)
    (response : NU8Selection.Response) (rows diagnostics : Document) (full : response.full = true) :
    (NU8Selection.reportFields r s response rows diagnostics).lookup "issued" = some (array fun send =>
      rowsIO (fun f => send (value [f.request.rank,f.session,f.generation,f.request.block.source.receivedAt]))
        s.book.current.active.frames.reverse) := by
  have actual : (NU8Selection.reportFields r s response rows diagnostics).lookup "issued" =
      some (array fun send => chronological s.book.current.active.frames fun f =>
        send (value [f.request.rank,f.session,f.generation,f.request.block.source.receivedAt])) := by
    simp only [NU8Selection.reportFields, full, ite_true]
    rfl
  rw [actual]
  congr 2
  funext send
  apply chronological_eq

/-- The action used in both worker loops: once the concrete operation has
selected an owner and result, the primitive ref update runs before `reply`
or `report`. No report exception runs an action assigning another owner. -/
private theorem installed_before_output {choose : IO α} {install report : α → IO Unit}
    {s t u : World} {selected : α}
    (chosen : choose s = .ok selected t) (installed : install selected t = .ok () u) :
    publishThenReport (do let selected ← choose; install selected; pure selected) report s =
      match report selected u with
      | .ok _ w => .ok selected w
      | .error e w => .error e w := by
  simp only [publishThenReport, bindIO_apply, chosen, installed, pureIO_apply]
  cases report selected u <;> rfl

/-- The actual acceptance invocation keeps the operation's chosen result
in the owner ref before handing its observation to stdout. -/
private theorem acceptance_install {p : NU8Acceptance.Providers} {c : Retained.Controller}
    {action exchange r past basis pending command invocation frameBytes execution}
    {attempts : Attempts} {owner : IO.Ref (Retained.Controller × Option Retained.Pending)}
    {result : NU8Acceptance.Result} {s t u : World}
    (chosen : NU8Acceptance.operate (NU8Acceptance.observedCheck p action c.session exchange attempts execution)
      c pending p.batch command s = .ok result t)
    (installed : (owner.set (result.outcome.published,result.pending) : IO Unit) t = .ok () u) :
    let emit (next : NU8Acceptance.Result) : IO Unit :=
      let plan := if execution.isSome && c.generation != next.outcome.published.generation then
        NU8Acceptance.acceptancePlan c command next.outcome.progress else none
      NU8Acceptance.reply basis r past next invocation frameBytes p.batch (some attempts) (plan := plan)
    publishThenReport (do
      let next ← NU8Acceptance.operate (NU8Acceptance.observedCheck p action c.session exchange attempts execution)
        c pending p.batch command
      owner.set (next.outcome.published,next.pending)
      pure next) emit s =
    match emit result u with
    | .ok _ w => .ok result w
    | .error e w => .error e w :=
  installed_before_output chosen installed

/-- The actual selection invocation stores the book supplied by `operate`,
including `publishM`'s selected book in its publication branch, before
any framing. Loss of stdout cannot execute a second selection. -/
private theorem selection_install {r state source old providers exchange tree memo action invocation frameBytes}
    {attempts : Attempts} {owner : IO.Ref NU8Selection.Session} {result : NU8Selection.Session × NU8Selection.Response}
    {s t u : World}
    (chosen : NU8Selection.operate r state source old providers attempts exchange tree memo action s = .ok result t)
    (installed : (owner.set result.1 : IO Unit) t = .ok () u) :
    publishThenReport (do
      let next ← NU8Selection.operate r state source old providers attempts exchange tree memo action
      owner.set next.1
      pure next) (fun (next,response) => NU8Selection.report r next response invocation frameBytes (some attempts)) s =
    match NU8Selection.report r result.1 result.2 invocation frameBytes (some attempts) none u with
    | .ok _ w => .ok result w
    | .error e w => .error e w :=
  installed_before_output chosen installed

end Zcash.Runtime.ReportRefinement
