module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
import all Zcash.Experimental.NU8.Acceptance.BatchEvidence
public import Zcash.Experimental.NU8.Acceptance.ActionLocalSelection
public import Zcash.Runtime.NU8CapacityCheck
public import Zcash.Runtime.NU8BatchOwnerProofs
public import Zcash.Runtime.NU8BatchWireTrace
public import Zcash.Runtime.NU8StrictOwner
public import Zcash.Runtime.NU8Acceptance

public section
namespace Zcash.Runtime.NU8AttemptCapacity

open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity Parallel.SpendBatch

/-- The selected local mode permits conditional Action evidence only in the
conditional route, and does not permit a native aggregate. -/
def batchRowAllowed (mode : Mode) (row : Batch.Reply bp) : Bool :=
  ActionLocalSelection.batchPermitted mode row

structure BatchShieldedSource (check : Option NU8Acceptance.ActionCheck) (mode : Mode) (bp : Parallel.Plan)
    (rows : List (Batch.Reply bp)) : Prop where
  checks : BatchRows bp 0 bp.shielded rows
  sapling : MixedShielded.owners bp.mixed.prepared Batch.Reply.local? 0 bp.shielded rows = true
  action : MixedShielded.actionOwners bp.mixed.prepared (some bp.owner.session)
    Batch.Reply.action? 0 bp.shielded rows = true
  localRows : check.isSome = true → ∀ i job row, bp.shielded[i]? = some job → rows[i]? = some row →
    batchRowAllowed mode row = true ∧
      ActionLocalSelection.selected bp.mixed.prepared bp.owner.session i job row.action? = true

/-- One source slot at its physical position. The local producer proves
these predicates from the selected individual or residual source judgment;
native slots may instead provide the typed native receipt. -/
inductive BatchSlot (mode : Mode) (bp : Parallel.Plan) :
    Nat → MixedShielded.Job → Batch.Reply bp → Prop where
  | individual (associated : MixedShielded.association j e = true)
      (accepted : e.receipts.all Authorization.Shielded.Receipt.accepted = true)
      (sapling : MixedShielded.owned bp.mixed.prepared i j e.local? = true)
      (action : ActionLocalSelection.selected bp.mixed.prepared bp.owner.session i j e.action? = true)
      (permitted : batchRowAllowed mode (.individual (p := bp) e mark) = true) :
      BatchSlot mode bp i j (.individual e mark)
  | localAggregate {g : Batch.Group bp} {positive : Positive g}
      (slot : g.position = i) (eligible : Batch.eligible g = true)
      (owner : Batch.Residual.associated g (Batch.localBatchView residual) = true)
      (spends : residual.spendCalls = g.members.map Member.call)
      (action : ActionLocalSelection.selected bp.mixed.prepared bp.owner.session i (.modern g.modern)
        (some (.conditional residual)) = true) (conditional : mode = .conditional) :
      BatchSlot mode bp i (.modern g.modern) (.localAggregate g residual positive)

inductive BatchSlotRows (mode : Mode) (bp : Parallel.Plan) :
    Nat → List MixedShielded.Job → List (Batch.Reply bp) → Prop where
  | nil : BatchSlotRows mode bp i [] []
  | cons : BatchSlot mode bp i j row → BatchSlotRows mode bp (i+1) js rows →
      BatchSlotRows mode bp i (j :: js) (row :: rows)

private theorem BatchSlotRows.atIndex {mode bp n js rows} (slots : BatchSlotRows mode bp n js rows)
    {i j row} (atJob : js[i]? = some j) (atRow : rows[i]? = some row) :
    BatchSlot mode bp (n+i) j row := by
  induction slots generalizing i j row with
  | nil => simp at atJob
  | cons head _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj atJob
      cases Option.some.inj atRow
      exact head
    | succ i =>
      have tail := ih (List.getElem?_cons_succ ▸ atJob) (List.getElem?_cons_succ ▸ atRow)
      simpa only [Nat.add_assoc, show 1 + i = i + 1 from Nat.add_comm _ _] using tail

theorem BatchSlotRows.source {mode bp rows} (slots : BatchSlotRows mode bp 0 bp.shielded rows) :
    BatchShieldedSource (some check) mode bp rows := by
  have checked {n js rs} (w : BatchSlotRows mode bp n js rs) : BatchRows bp n js rs := by
    induction w with
    | nil => exact .nil
    | cons h _ ih =>
      cases h with
      | individual associated accepted => exact .individual associated accepted ih
      | localAggregate slot eligible owner spends => exact .localAggregate slot eligible owner spends ih
  refine ⟨checked slots, MixedShielded.owners_complete ?_, MixedShielded.actionOwners_complete ?_, ?_⟩
  · intro i j row here seen
    cases slots.atIndex here seen with
    | individual _ _ sapling => exact sapling
    | localAggregate => rfl
  · intro i j row here seen
    have h := slots.atIndex here seen
    cases h with
    | individual _ _ _ action | localAggregate _ _ _ _ action =>
      exact (Bool.and_eq_true_iff.mp action).2
  · intro _ i j row here seen
    cases slots.atIndex here seen with
    | individual _ _ _ action permitted => exact ⟨permitted,by simpa only [Nat.zero_add,Batch.Reply.action?] using action⟩
    | localAggregate _ _ _ _ action conditional => exact ⟨by simp [batchRowAllowed,
        ActionLocalSelection.batchPermitted,conditional],by simpa only [Nat.zero_add,Batch.Reply.action?] using action⟩

private theorem local_schedule_complete {p session read permitted n js} {rows : List α}
    (length : js.length = rows.length)
    (each : ∀ i job row, js[i]? = some job → rows[i]? = some row →
      permitted row = true ∧ ActionLocalSelection.selected p session (n+i) job (read row) = true) :
    ActionLocalSelection.checkSchedule p session read permitted n js rows = true := by
  induction js generalizing n rows with
  | nil => cases rows <;> simp_all [ActionLocalSelection.checkSchedule]
  | cons job js ih =>
    cases rows with
    | nil => simp at length
    | cons row rows =>
      have here : permitted row = true ∧ ActionLocalSelection.selected p session n job (read row) = true :=
        each 0 job row rfl rfl
      have tail := ih (n := n+1) (rows := rows) (Nat.succ.inj length) (fun i job row a b => by
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using each (i+1) job row a b)
      simp only [ActionLocalSelection.checkSchedule, here.1, here.2, tail, Bool.and_true]

private theorem batchRows_length {bp i jobs rows} (checked : BatchRows bp i jobs rows) :
    jobs.length = rows.length := by
  induction checked <;> simp_all

theorem BatchShieldedSource.gate {check mode bp rows}
    (source : BatchShieldedSource check mode bp rows) (selected : check.isSome = true) :
    ActionLocalSelection.checkBatch mode bp rows = .ok () := by
  have complete := local_schedule_complete (n := 0) (read := Batch.Reply.action?)
    (permitted := ActionLocalSelection.batchPermitted mode) (batchRows_length source.checks)
    (by simpa only [Nat.zero_add,batchRowAllowed] using source.localRows selected)
  simp only [ActionLocalSelection.checkBatch,complete,↓reduceIte]

/-- The positive owner calls can be placed on the same ledger as the
selected wire. No paid rows at validation or retirement are assumed. -/
def BatchWireUse {h : NU8BatchOwner.Handle} (lock : NU8BatchOwner.LockModel h)
    (check : Option NU8Acceptance.ActionCheck) (mode : Mode) (token : NU8BatchOwner.Token bp) (rows : List (Batch.Reply bp))
    (wireDone : World) : Prop :=
  match check with
  | none => ∀ g residual cert, .aggregate g residual cert ∈ rows →
      ∃ u v, NU8BatchOwner.run h token g u = .ok (.ok (.inr cert)) v ∧
        (lock.state v).Continues (lock.state wireDone) ∧
        (mode = .strict → NU8BatchOwner.StrictStart h token u)
  | some _ => ∀ g residual cert, .localAggregate g residual cert ∈ rows →
      ∃ u v, NU8BatchOwner.runChecked h token g u = .ok (.ok (.inr cert)) v ∧
        (lock.state v).Continues (lock.state wireDone)

theorem BatchWireUse.native_entries {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {bp mode token limits native trace full residual sapling rows u v}
    (answered : NU8BatchWire.run h (p := bp) token limits native trace full residual sapling u = .ok (.ok rows) v)
    (timed : BatchWireUse lock none mode token rows v) :
    ∀ entry ∈ rows.flatMap Batch.Reply.entries, (lock.state v).HasEntry entry := by
  obtain ⟨_,execution⟩ := NU8BatchWire.wire_returned answered
  intro entry member
  obtain ⟨row,seen,inside⟩ := List.mem_flatMap.mp member
  cases row with
  | individual => simp [Batch.Reply.entries] at inside
  | aggregate g residual cert =>
    obtain ⟨_,_,call,continued,_⟩ := timed g residual cert seen
    exact continued.hasEntry ((lock.run_entries call).2 entry inside)
  | localAggregate => exact (execution.no_localAggregate seen).elim

theorem BatchWireUse.local_entries {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {bp check mode token rows v}
    (selected : BatchShieldedSource (some check) mode bp rows)
    (timed : BatchWireUse lock (some check) mode token rows v) :
    ∀ entry ∈ rows.flatMap Batch.Reply.entries, (lock.state v).HasEntry entry := by
  intro entry member
  obtain ⟨row,seen,inside⟩ := List.mem_flatMap.mp member
  rcases ActionLocalSelection.checkBatch_reply (selected.gate rfl) seen with
    ⟨_,_,rfl,_⟩ | ⟨g,residual,cert,_,rfl⟩
  · simp [Batch.Reply.entries] at inside
  · obtain ⟨_,_,call,continued⟩ := timed g residual cert seen
    exact continued.hasEntry ((lock.runChecked_entries call).2 entry inside)

/-- In a strict native run no positive aggregate can escape its actual
start lock. This does not require the owner's future mode to stay strict. -/
theorem BatchWireUse.native_strict {h : NU8BatchOwner.Handle} {lock : NU8BatchOwner.LockModel h}
    {bp token limits native trace full residual sapling rows u v}
    (answered : NU8BatchWire.run h (p := bp) token limits native trace full residual sapling u = .ok (.ok rows) v)
    (timed : BatchWireUse lock none .strict token rows v) :
    rows.flatMap Batch.Reply.entries = [] := by
  obtain ⟨_,execution⟩ := NU8BatchWire.wire_returned answered
  apply List.flatMap_eq_nil_iff.mpr
  intro row seen
  cases row with
  | individual => rfl
  | aggregate g residual cert =>
    obtain ⟨_,_,call,_,strict⟩ := timed g residual cert seen
    cases NU8BatchOwner.run_strict_receipts (strict rfl) call
  | localAggregate => exact (execution.no_localAggregate seen).elim

end Zcash.Runtime.NU8AttemptCapacity
