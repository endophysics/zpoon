import Zcash.Validator.Historical.Outcomes
import Zcash.Validator.Historical.Lifecycle

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open Zcash.Validation.Historical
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
    `Zcash.Validator.Historical.Proofs ++ n.getId)
local notation "handleCell" => (historical% Handle.cell)
local notation "handleKey" => (historical% Handle.key)

/-- Early guards run before an invocation identifier is allocated. -/
theorem receive_oversize {memory sdk root h i s parent path} {input : Input}
    (live : LiveAt memory sdk root h i s) (retained : RetainedAt h i parent path)
    (large : Zcash.Types.maxBlockBytes < input.raw.size) :
    At (receive h parent input) s (fun out t => out = .error (.malformed .caller "block bytes") ∧
      LiveAt memory sdk root h i t) := by
  obtain ⟨l,cell,coord,selected,controller⟩ := live.storage
  unfold receive
  refine (withLive_at cell selected ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have same : ((handleKey h).ptrEq ((historical% Retained.key) parent) : IO Bool) u = .ok true v := by
    rw [retained.key]; exact lifted key
  apply bind_at same
  simp only [↓reduceIte,large]
  exact At.pure ⟨⟨memory.held_of transfer locked,.keep⟩,fun _ stored _ => ⟨rfl,
    (sessionPrivate% LiveAt.mk) ⟨l,stored,coord,selected,controller⟩ live.selection live.registry⟩⟩

theorem receive_foreign {memory sdk root h i s parent} (live : LiveAt memory sdk root h i s)
    (foreign : ForeignRetained memory h parent) (input : Input) :
    At (receive h parent input) s (fun out t => out = .error .stale ∧ LiveAt memory sdk root h i t) := by
  obtain ⟨l,cell,coord,selected,controller⟩ := live.storage
  unfold receive
  refine (withLive_at cell selected ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u locked ready
  obtain ⟨v,key,transfer⟩ := foreign u ready
  apply bind_at (lifted key)
  exact At.pure ⟨⟨memory.held_of transfer locked,.keep⟩,fun _ stored _ => ⟨rfl,
    (sessionPrivate% LiveAt.mk) ⟨l,stored,coord,selected,controller⟩ live.selection live.registry⟩⟩

/-- Read-only at the selection layer, not a pure identity on the reporting
actor. The saved nomination, refusal log, generation and revision all survive. -/
structure ReportOnly (i j : Index) (cmd : SelectionProbe.Command) : Prop where
  run : j.run = i.run
  rank : j.rank = i.rank
  provider : j.provider = i.provider
  nomination : j.nomination = i.nomination
  report : ∃ delivery, ReportedAt i j cmd false 0 delivery

private theorem reportOnly_at {entry} {memory : Memory} {h : Handle} {i : Index} {l : RawLive}
    {cmd : SelectionProbe.Command} {result : SelectionProbe.Session → SelectionProbe.Transition → Except Error α}
    {status rank cause s} (old : SelectedAt i l)
    (lock : SelectedLock memory entry h i cmd l s) (ready : memory.available s)
    (notPlanning : cmd.name ≠ "workPlan")
    (execute : ∀ context spool failed t, TypedSelection.execute i.provider context spool failed i.run cmd t =
      .ok ⟨some i.run,status,rank,0,false,cause⟩ t)
    (flag : FlagRead memory entry h i cmd) (finish : Finalize memory entry h i cmd) :
    At ((historical% checked) l i.run cmd result) s (fun pair u => WriteAt memory (handleCell h).mutex l pair.1 u ∧
      ∃ j, SelectedAt j pair.1 ∧ ReportOnly i j cmd ∧
        pair.2 = result i.run ⟨some i.run,status,rank,0,false,cause⟩) := by
  let step : SelectionProbe.Transition := ⟨some i.run,status,rank,0,false,cause⟩
  have provider : i.provider = l.provider := congrArg Index.provider old.1
  have inv : i.invocation = l.invocation := congrArg Index.invocation old.1
  unfoldHistorical checked
  let meaning := fun (pair : RawLive × Except Error α) =>
    ∃ j, SelectedAt j pair.1 ∧ ReportOnly i j cmd ∧ pair.2 = result i.run step
  refine perform_at (m := (handleCell h).mutex) (post := meaning) ready old.2.1 old.2.2
    (command := cmd) (answer := fun _ selected answer saved _ => if saved then result selected answer
      else .error (.operational .spool "mandatory spool")) ?_
  intro spool failed ctx t started
  have physical : Started s i.provider i.invocation [i.generation,i.revision] cmd spool failed ctx t := by
    simpa only [provider,inv] using started
  obtain ⟨_,_,_,_,_,_,eq⟩ := physical.allocated
  have op : ctx.operation = some cmd.name := congrArg AttemptContext.operation eq
  have noRow : selectionEvidence i.book.current (some i.run) ctx.operation
      (historicalOutcome ctx.invocation ctx.owner ctx.operation) step = none := by
    have notOpen : cmd.name ≠ "workOpen" := by cases cmd <;> simp [SelectionProbe.Command.name]
    simp [selectionEvidence, op, step, notOpen, notPlanning]
  obtain ⟨u,clear⟩ := flag s spool failed ctx t lock.commandLock physical
  have ran := seal_unchanged (i := i) (execute ctx spool failed t) noRow clear
  obtain ⟨output,service⟩ := finish s spool failed ctx t lock physical (step,true) u ran
  have coords := finishCoordinates (command := cmd) (context := ctx) (output := output)
    (acknowledgedSelection (live := l) (show step.next = some i.run from rfl))
  have report := finishReported old coords op (congrArg AttemptContext.invocation eq)
  refine ⟨(step,true),u,?_,output,service,i.run,rfl,_,coords,
    ⟨rfl,(congrArg Index.rank old.1).symm,provider.symm,?_,_,report⟩,rfl⟩
  · simpa only [provider] using ran
  · have same := (congrArg Index.nomination old.1).symm
    cases cmd <;> first | exact same | exact False.elim (notPlanning rfl)

private theorem ReportOnly.live {memory sdk root h i s j l cmd u}
    (same : ReportOnly i j cmd) (before : LiveAt memory sdk root h i s)
    (stored : memory.cell (handleCell h) (some l) u) (selected : SelectedAt j l) :
    LiveAt memory sdk root h j u := by
  have kept : Retains i j := by
    refine ⟨same.provider,?_,?_,?_,?_,same.rank⟩ <;> simp only [Index.book,same.run]
  exact (sessionPrivate% LiveAt.mk) ⟨l,stored,selected⟩ (same.provider.symm ▸ before.selection)
    (before.registry.ofRetains kept)

/-- These two decisions share a read-only book but not a result or cause. -/
inductive ExistingReceipt (i : Index) (parent : Retained) (input : Input) :
    Selection.Status → Option Nat → Option Failure → Prop
  | wire {cause} (bad : Zcash.Block.Supported.decodeExact (BranchProbe.LocalSource.cursor input) = .error cause) :
    ExistingReceipt i parent input (wireRefusal cause) none (some (.wire cause))
  | repeated {view rank} (valid : Zcash.Block.Supported.decodeExact (BranchProbe.LocalSource.cursor input) = .ok view)
    (prior : Selection.first i.book ⟨parent.rank,input⟩ = some rank) :
    ExistingReceipt i parent input .duplicate (some rank) none

def ExistingResponse (h : Handle) (j : Index) (parent : Retained) (input : Input)
    (status : Selection.Status) (rank : Option Nat) (cause : Option Failure) (out : Except Error Submission) : Prop :=
  match rank with
  | none => out = .error (refusal status cause)
  | some n => ∃ x, out = .ok x ∧ SubmissionFresh h j x ∧ x.parent = parent.rank ∧ x.source = input ∧ x.rank = n

/-- A decoder failure cannot register a notice. A repeated notice returns a
submission at the original ordinal, even if a retained tip already occupies it. -/
theorem receive_existing {memory sdk root h i s parent path status rank cause} {input : Input}
    (live : LiveAt memory sdk root h i s) (retained : RetainedAt h i parent path)
    (size : input.raw.size ≤ Zcash.Types.maxBlockBytes) (clock : input.receivedAt < 2 ^ 64)
    (existing : ExistingReceipt i parent input status rank cause)
    (flag : FlagRead memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal))
    (finish : Finalize memory s h i (.receive ⟨parent.rank,input⟩ wireRefusal)) :
    At (receive h parent input) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      ReportOnly i j (.receive ⟨parent.rank,input⟩ wireRefusal) ∧
      ExistingResponse h j parent input status rank cause out) := by
  obtain ⟨l,cell,old⟩ := live.storage
  have bound := live.registry.bounded _ (findTip_member retained.hit)
  let cmd : SelectionProbe.Command := .receive ⟨parent.rank,input⟩ wireRefusal
  have execute : ∀ context spool failed t, TypedSelection.execute i.provider context spool failed i.run cmd t =
      .ok ⟨some i.run,status,rank,0,false,cause⟩ t := by
    intro ctx spool failed t
    cases existing with
    | wire bad =>
      change Zcash.Block.Supported.decodeExact ⟨input.raw,0,input.raw.size⟩ = _ at bad
      simp [cmd,TypedSelection.execute,SelectionProbe.perform,Selection.receiveExact,Nat.not_lt_of_ge bound,
        bad]
      rfl
    | @repeated view n valid prior =>
      change Zcash.Block.Supported.decodeExact ⟨input.raw,0,input.raw.size⟩ = _ at valid
      have read : Selection.receiveExact i.book ⟨parent.rank,input⟩ = .ok (i.book,n) := by
        simp [Selection.receiveExact,Nat.not_lt_of_ge bound,valid,Selection.register,prior,pure,Except.pure]
      simp [cmd,TypedSelection.execute,SelectionProbe.perform,read,pureIO]
  unfold receive
  refine (withLive_entry cell old.2.1 ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have same : ((handleKey h).ptrEq ((historical% Retained.key) parent) : IO Bool) u = .ok true v := by
    rw [retained.key]; exact lifted key
  apply bind_at same
  simp only [↓reduceIte,Nat.not_lt_of_ge size,Nat.not_le_of_lt clock]
  refine (reportOnly_at (cmd := cmd) (result := (historical% receiveResult) h parent input) old
    (SelectedLock.compared cell old lock key transfer) (memory.available_of transfer ready)
    (by change "workReceive" ≠ "workPlan"; decide) execute flag finish).weaken ?_
  rintro ⟨after,out⟩ _ ⟨held,j,selected,record,ret⟩
  refine ⟨held,fun _ stored _ => ⟨j,record.live live stored selected,record,?_⟩⟩
  change out = _ at ret
  change ExistingResponse _ _ _ _ _ _ _ out
  rw [ret]
  cases rank with
  | none => rfl
  | some n =>
    refine ⟨_,rfl,⟨rfl,?_,?_⟩,rfl,rfl,rfl⟩ <;>
      simp only [Index.generation,Index.revision,Index.book,record.run]

/-- A second check of an already retained ordinal is not another edge or
another rejection. No attempt is issued, even when the new budget is zero. -/
theorem validate_duplicate {memory sdk root h i s x tip} (live : LiveAt memory sdk root h i s)
    (issued : SubmissionFresh h i x) (present : Selection.findTip i.book x.rank = some tip) (budget : Nat)
    (flag : FlagRead memory s h i (checkWith x budget)) (finish : Finalize memory s h i (checkWith x budget)) :
    At (validate h x budget) s (fun out t => ∃ j, LiveAt memory sdk root h j t ∧
      ReportOnly i j (checkWith x budget) ∧ out = .error (.selection .duplicate)) := by
  obtain ⟨l,cell,old⟩ := live.storage
  have execute : ∀ context spool failed t,
      TypedSelection.execute i.provider context spool failed i.run (checkWith x budget) t =
        .ok ⟨some i.run,.duplicate,some x.rank,0,false,none⟩ t := by
    intro ctx spool failed t
    have dupe : Selection.checkedAt i.book x.rank (BranchProbe.LocalSource.candidate x.source) =
        .error .duplicate := by simp [Selection.checkedAt,present]; rfl
    simp [checkWith,TypedSelection.execute,SelectionProbe.perform,Selection.completeM,dupe,bindIO,EST.bind,pureIO]
    rfl
  unfold validate
  unfoldHistorical checkInput
  refine (withLive_entry cell old.2.1 ?_).weaken (by rintro _ _ ⟨_,_,cert⟩; exact cert)
  intro u lock ready
  obtain ⟨v,key,transfer⟩ := memory.sameKey (handleKey h) ready
  have owned : (historical% owns) h i.book x u = .ok true v := by
    unfoldHistorical owns
    have ptr : ((handleKey h).ptrEq ((historical% Submission.key) x) : IO Bool) u = .ok true v := by
      rw [issued.owner]; exact lifted key
    simp only [issued.generation,issued.revision,bindIO,EST.bind,ptr,beq_self_eq_true,
      Index.generation,Index.revision,pureIO,Bool.and_self]
  apply bind_at owned
  simp only [↓reduceIte,List.isEmpty_nil,Bool.not_true]
  refine (reportOnly_at (cmd := checkWith x budget) (result := (historical% checkResult) h x budget) old
    (SelectedLock.compared cell old lock key transfer) (memory.available_of transfer ready)
    (by change "workCheck" ≠ "workPlan"; decide) execute flag finish).weaken ?_
  rintro ⟨after,out⟩ _ ⟨held,j,selected,record,ret⟩
  exact ⟨held,fun _ stored _ => ⟨j,record.live live stored selected,record,ret⟩⟩

end Zcash.Validator.Historical.Proofs
