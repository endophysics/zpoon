module

public import Zcash.Runtime.NU8ReportRefinement
public import Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8Selection
import all Zcash.Runtime.NU8ReportRefinement
import Zcash.Runtime.NU8MonetaryReadback
import all Init.System.IO
import all Init.System.ST

namespace Zcash.Runtime.NU8ReportRefinement
open NU8Report Zcash.Experimental.NU8.Acceptance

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

/-- A full observation uses the selected book's exact typed state, recent
monetary image, and owner (including its revision). Its commit bit denotes
publication, not observation, checking or a mere change of controller data. -/
private theorem selection_snapshot (r : NU8Prefix.Replay) (s : NU8Selection.Session)
    (response : NU8Selection.Response) (rows diagnostics : Document) (invocation : Nat)
    (full : response.full = true) :
    let active := s.book.current.active
    let o := NU8Selection.outcomeFrameData invocation s response
    let fields := NU8Selection.reportFields r s response rows diagnostics
    o.invocation = invocation ∧ o.progress = response.progress ∧
      (o.committed = true ↔ response.status = .published) ∧
      fields.lookup "owner" = some (value o.owner) ∧
      fields.lookup "progress" = some (value o.progress) ∧
      fields.lookup "status" = some (value o.status) ∧
      fields.lookup "state" = some (NU8Prefix.observe r active.image.phase) ∧
      fields.lookup "monetary" = some (NU8MonetaryReadback.image r.controller.active active.image) ∧
      fields.lookup "attempts" = some rows ∧ fields.lookup "diagnostics" = some diagnostics := by
  simp only [NU8Selection.outcomeFrameData, NU8Selection.reportFields, full, ite_true,
    decide_eq_true_eq]
  exact ⟨True.intro,True.intro,True.intro,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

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
    {action exchange r past basis pending command invocation frameBytes}
    {attempts : Attempts} {owner : IO.Ref (Retained.Controller × Option Retained.Pending)}
    {result : NU8Acceptance.Result} {s t u : World}
    (chosen : NU8Acceptance.operate (NU8Acceptance.observedCheck p action c.session exchange attempts)
      c pending p.batch command s = .ok result t)
    (installed : (owner.set (result.outcome.published,result.pending) : IO Unit) t = .ok () u) :
    publishThenReport (do
      let next ← NU8Acceptance.operate (NU8Acceptance.observedCheck p action c.session exchange attempts)
        c pending p.batch command
      owner.set (next.outcome.published,next.pending)
      pure next) (fun next => NU8Acceptance.reply basis r past next invocation frameBytes p.batch (some attempts)) s =
    match NU8Acceptance.reply basis r past result invocation frameBytes p.batch (some attempts) u with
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
    match NU8Selection.report r result.1 result.2 invocation frameBytes (some attempts) u with
    | .ok _ w => .ok result w
    | .error e w => .error e w :=
  installed_before_output chosen installed

end Zcash.Runtime.NU8ReportRefinement
