import Zcash.Validator.Historical.SelectionSteps
import Zcash.Validator.Historical.Lifecycle

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open WorkerReplay WorkerPublication

local macro "historical%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
local macro "unfoldHistorical " n:ident : tactic => do
  let id := Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical 0) ++
    `Zcash.Validator.Historical ++ n.getId.eraseMacroScopes)
  `(tactic| unfold $id:ident)
local macro "sessionPrivate%" n:ident : term =>
  return Lean.mkIdent ((Lean.Name.num `_private.Zcash.Validator.Historical.FacadeSession 0) ++
    `Zcash.Validator.Historical.Proofs ++ n.getId.eraseMacroScopes)
local notation "handleKey" => (historical% Handle.key)

/-- Reception reaches the mandatory decision row after checking framing and
proposing a fresh notice. If storage denies that row, the public result is
operational: no notice is registered and no submission is issued. -/
theorem receive_spool_denied {memory sdk root h i s parent path input}
    (current : LiveAt memory sdk root h i s) (parentAt : RetainedAt h i parent path)
    (framed : Framed input) (clock : input.receivedAt < 2 ^ 64)
    (fresh : i.fresh parent.rank input)
    (host : DecisionDenial memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision i parent.rank input))
    (finalize : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      out = .error (.operational .spool "mandatory spool") ∧
      DecisionWithheldAt i j (.receive ⟨parent.rank,input⟩ wireRefusal) ∧
      j.nomination = i.nomination) := by
  obtain ⟨live,cell,coordinates,session,controller⟩ := current.storage
  obtain ⟨size,view,decoded⟩ := framed
  have below := current.registry.bounded _ (findTip_member parentAt.hit)
  let cmd : SelectionProbe.Command := .receive ⟨parent.rank,input⟩ wireRefusal
  let next : SelectionProbe.Session := {i.run with book := (sessionPrivate% receiveBook) i parent.rank input}
  let step := receiveDecision i parent.rank input
  let answer := fun (_ : RawLive) selected step (saved : Bool) (_ : Delivery) =>
    if saved then (historical% receiveResult) h parent input selected step
    else .error (.operational .spool "mandatory spool")
  unfold receive
  refine (withLive_entry cell session ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock available
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) available
  have same : ((handleKey h).ptrEq ((historical% Retained.key) parent) : IO Bool) u = .ok true v := by
    rw [parentAt.key]; exact lifted key
  apply bind_at same
  simp only [↓reduceIte,Nat.not_lt_of_ge size,Nat.not_le_of_lt clock]
  unfoldHistorical checked
  have execute spool failed ctx t : TypedSelection.execute i.provider ctx spool failed i.run cmd t =
      .ok step t := (sessionPrivate% receiveExec) fresh below decoded ctx spool failed t
  have required (ctx : AttemptContext) (_ : ctx.operation = some cmd.name) :
      ∃ row, selectionEvidence i.book.current (some i.run) ctx.operation
        (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = some row := by
    have revised : (step.next.map (·.book.revision)).getD 0 = i.run.book.revision + 1 := rfl
    simp [selectionEvidence,revised,bne]
  have old : SelectedAt i live := ⟨coordinates,session,controller⟩
  refine (performDecision_at (answer := answer) (next := next) old
    (memory.available_of transfer available) (SelectedLock.compared cell old lock key transfer) (saved := false)
    host finalize rfl execute required).weaken ?_
  rintro ⟨after,out⟩ _ ⟨held,j,delivery,run,done,returned⟩
  have footprint := done.withheld run (show i.generation ≤ i.generation + 1 by omega) rfl
  exact ⟨held,fun _ stored _ => ⟨j,done.live current stored (current.registry.ofRetains footprint.kept),
    returned,footprint,done.nomination⟩⟩

/-- Policy selects a greatest-work winner before the mandatory plan row is
attempted. Denying the row issues no ticket, clears the previous ticket,
and does not change the comparison domain. -/
theorem nominate_ready_spool_denied {memory sdk root h i s}
    (current : LiveAt memory sdk root h i s) (policy : SelectionReady i)
    (host : DecisionDenial memory s h i .plan (nominationDecision i))
    (finalize : Finalize memory s h i .plan) :
    At (nominate h) s (fun out t => ∃ j winner, LiveAt memory sdk root h j t ∧
      out = .error (.operational .spool "mandatory spool") ∧ DecisionWithheldAt i j .plan ∧
      j.nomination = i.invocation ∧ Selection.nominate i.book = .ok winner ∧
      Selection.Greatest i.book.tips i.book.limits i.book.current.active winner) := by
  obtain ⟨eligible,known,permitted⟩ := policy.contender
  obtain ⟨winner,chosen⟩ := LocalHistory.nominate_of_eligible policy.incumbent
    ⟨eligible, Selection.eligible_iff.mpr ⟨known,permitted⟩⟩
  have greatest := Selection.greatest_of_eligible_work
    (fun tip member => (current.registry.tips tip (List.mem_filter.mp member).1).work current.registry.work)
    (Selection.nomination chosen).1
  refine (nominate_spool_denied current host finalize).weaken ?_
  rintro out t ⟨j,live,returned,withheld,nomination⟩
  exact ⟨j,winner,live,returned,withheld,nomination,chosen,greatest⟩

/-- Unlike a generation-bound submission or ticket, an old retained parent
still refers to the same original occurrence after a withheld decision. -/
theorem DecisionWithheldAt.retainedParent {h i j command parent path}
    (withheld : DecisionWithheldAt i j command) (parentAt : RetainedAt h i parent path) :
    RetainedAt h j parent path :=
  (sessionPrivate% RetainedAt.mk) parentAt.key
    (by simpa only [Selection.findTip,withheld.kept.tips] using parentAt.hit)
    parentAt.child parentAt.source (by rw [withheld.kept.notices]; exact parentAt.parent)

theorem DecisionWithheldAt.fresh {i j command rank input}
    (withheld : DecisionWithheldAt i j command) (before : i.fresh rank input) : j.fresh rank input := by
  simpa only [Index.fresh,withheld.kept.notices] using before

/-- The caller can retry the same fresh bytes with the same retained parent.
A healthy second receive uses the original incumbent and retained registry;
the denied command neither admitted the candidate nor reserved its notice. -/
theorem receive_retry_after_decision_denial {memory sdk root h i j s parent path input}
    (current : LiveAt memory sdk root h j s)
    (withheld : DecisionWithheldAt i j (.receive ⟨parent.rank,input⟩ wireRefusal))
    (parentAt : RetainedAt h i parent path) (framed : Framed input)
    (clock : input.receivedAt < 2 ^ 64) (fresh : i.fresh parent.rank input)
    (host : DecisionStorage memory s h j (.receive ⟨parent.rank,input⟩ wireRefusal)
      (receiveDecision j parent.rank input))
    (finalize : Finalize memory s h j (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ submitted k,
      out = .ok submitted ∧ submitted.source = input ∧ submitted.parent = parent.rank ∧
      LiveAt memory sdk root h k t ∧ ReceivedAt h k submitted path ∧
      k.book.current.active = i.book.current.active ∧ k.book.tips = i.book.tips) := by
  refine (receive_framed current (withheld.retainedParent parentAt) framed clock (withheld.fresh fresh)
    host finalize).weaken ?_
  rintro out t ⟨submitted,k,returned,source,parent,_,live,received,_,tips,incumbent⟩
  exact ⟨submitted,k,returned,source,parent,live,received,
    (congrArg (·.active) incumbent).trans withheld.kept.active,tips.trans withheld.kept.tips⟩

/-- No old submission re-enters validation after the decision retires its
issuing generation. -/
theorem DecisionWithheldAt.validate_stale {memory sdk root h i j s command x path}
    (withheld : DecisionWithheldAt i j command) (current : LiveAt memory sdk root h j s)
    (prior : ReceivedAt h i x path) (budget : Nat := 1) :
    At (validate h x budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) :=
  Zcash.Validator.Historical.Proofs.validate_stale current
    (prior.notFresh_ofGeneration (by rw [withheld.generation]; omega)) budget

/-- A withheld decision clears the saved ticket, so any installation request
returns stale without entering worker replay. -/
theorem DecisionWithheldAt.install_stale {memory sdk root h i j s command ticket}
    (withheld : DecisionWithheldAt i j command) (current : LiveAt memory sdk root h j s)
    (budget : Option Nat := none) :
    At (install h ticket budget) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h j t) :=
  install_stale_without_nomination current withheld.saved ticket budget

end Zcash.Validator.Historical.Proofs
