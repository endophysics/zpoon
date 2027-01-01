module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8AttemptCapacityBatchSource
import all Zcash.Runtime.NU8LocalAction
import all Zcash.Runtime.NU8LocalSapling
import all Zcash.Runtime.NU8LocalBatchOwnerSupply
import all Zcash.Experimental.NU8.Acceptance.LocalActionCheck
import all Zcash.Validation.Historical.RedPallas.PlanCheck
import all Zcash.Runtime.NU8SelectedMixedCapacity
public import Zcash.Runtime.NU8LocalBatchOwnerSupply
public import Zcash.Runtime.NU8AttemptCapacityBatchSource
public import Zcash.Runtime.NU8SelectedEvidence
public import Zcash.Experimental.NU8.Acceptance.ActionLocalReadback

public section
namespace Zcash.Runtime.NU8LocalBatch
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity NU8BatchWire
open Parallel.SpendBatch NU8BatchOwner NU8SelectedEvidence
open Authorization.Shielded (Receipt)
open NU8Capacity.Transport

abbrev actionOwner (bp : Parallel.Plan) (i : Nat) := LocalActionCheck.owner bp.owner.session bp.mixed.prepared i
abbrev saplingOwner (bp : Parallel.Plan) (i : Nat) := LocalSaplingCheck.owner bp.owner.session bp.mixed.prepared i

/-- The selected key pair's original spans, signature calls and association.
The gate and its diagnostic write are produced, not supplied. -/
structure SaplingSlot (k : Zcash.Validation.Historical.SaplingGroth16.Keys) (bp : Parallel.Plan)
    (i : Nat) (j : MixedShielded.Job) where
  input : SaplingInput k j
  layout : MixedShielded.association j (.localSapling (input.evidence (saplingOwner bp i))) = true

/-- The direct Action slot has the exact selected primitive inputs on the
original position. Layout relates physical calls, not successful IO. -/
structure ActionSlot (check : LocalActionCheck.Checker) (bp : Parallel.Plan) (i : Nat) (j : MixedShielded.Job) where
  input : ActionInput check j
  layout : MixedShielded.association j (.localAction (input.evidence (actionOwner bp i))) = true

/-- An eligible group's local proof/Binding input agrees with the separate
physical SpendAuth roster. Neither individual receipts nor a positive
certificate are supplied by this judgment. -/
structure GroupSlot (check : LocalActionCheck.Checker) {bp : Parallel.Plan} (g : Batch.Group bp) where
  action : ActionSlot check bp g.position (.modern g.modern)
  admitted : g.WorkerAdmitted
  layout : Batch.Residual.associated g (Batch.localBatchView (action.input.residual (actionOwner bp g.position))) = true
  calls : (action.input.residual (actionOwner bp g.position)).spendCalls = g.members.map Member.call

theorem GroupSlot.spends {check : LocalActionCheck.Checker} {bp : Parallel.Plan} {g : Batch.Group bp}
    (source : GroupSlot check g) : g.members.all Member.individual = true := by
  apply List.all_eq_true.mpr
  intro member seen
  have reached : member.call ∈ (source.action.input.residual (actionOwner bp g.position)).spendCalls := by
    rw [source.calls]
    exact List.mem_map_of_mem seen
  exact actionSpendCalls source.action.input.spends _ reached

private theorem checked_individual {r : Request bp} {e : MixedShielded.Evidence} {mark : Bool}
    (layout : MixedShielded.association r.job e = true) (yes : e.receipts.all Receipt.accepted = true) :
    checkedReply r (.individual e mark) = .ok (.individual e mark) := by
  simp [checkedReply,Batch.check,layout,yes,Except.map,Except.mapError]

private theorem saplingAccepted (a : LocalSaplingCheck.Evidence) :
    (MixedShielded.Evidence.localSapling a).receipts.all Receipt.accepted = true := by
  simp [MixedShielded.Evidence.receipts,List.all_eq_true]

private theorem actionAccepted (a : LocalActionCheck.Evidence) :
    (MixedShielded.Evidence.localAction a).receipts.all Receipt.accepted = true := by
  simp [MixedShielded.Evidence.receipts,List.all_eq_true]

private theorem actionSelected {bp : Parallel.Plan} {i j} {a : MixedShielded.ActionEvidence}
    (covered : LocalActionCheck.covers j = true) (owner : a.residual.owner = actionOwner bp i)
    (selected : LocalActionCheck.select j = .ok (some a.residual.site)) :
    ActionLocalSelection.selected bp.mixed.prepared bp.owner.session i j (some a) = true := by
  simp [ActionLocalSelection.selected,MixedShielded.actionOwned,covered,owner,
    (LocalActionCheck.associated_iff a.residual j).mpr selected]

private theorem modern_residual_of_prepared {check bp i j}
    (prepared : LocalActionCheck.Prepared (.v7 j))
    (selected : LocalActionCheck.select (.modern j) = .ok (some (.v7 j)))
    (decoded : LocalActionCheck.prepare (.v7 j) = .ok prepared)
    (accepted : check prepared.input = .accepted)
    (binding : LocalActionCheck.ValidBinding (prepared.wire.bindingCall prepared.bindingPoint.representation)) :
    LocalActionCheck.runResidual check (actionOwner bp i) (.modern j) =
      .ok (some ⟨actionOwner bp i,.v7 j,prepared,check,accepted,binding⟩) := by
  change LocalActionCheck.prepareModern j = .ok prepared at decoded
  have bounded : Zcash.Validation.Historical.RedPallas.verifyBinding
      prepared.bindingPoint.representation prepared.wire.bindingMessage.val
      (prepared.wire.binding.extract prepared.wire.bindingRaw) = .ok () := by
    simpa [LocalActionCheck.ValidBinding,LocalActionCheck.Wire.bindingCall,
      Zcash.Validation.Historical.RedPallas.verifyBinding] using binding
  have run : ∃ out, LocalActionCheck.checkModern false check (actionOwner bp i) j = .ok out ∧
      out.residual = ⟨actionOwner bp i,.v7 j,prepared,check,accepted,binding⟩ := by
    simp only [LocalActionCheck.checkModern,decoded,bind,Except.bind]
    split <;> rename_i result
    · simp [accepted] at result
    · simp [accepted] at result
    · split <;> rename_i actual
      · simp [bounded] at actual
      · exact ⟨_,rfl,rfl⟩
  obtain ⟨out,run,eq⟩ := run
  simp [LocalActionCheck.runResidual,selected,LocalActionCheck.checkSite,run,eq,bind,Except.bind,pure,Except.pure]

private theorem ActionSlot.modernResidual {check bp i j} (x : ActionSlot check bp i (.modern j)) :
    LocalActionCheck.runResidual check (actionOwner bp i) (.modern j) = .ok (some (x.input.residual (actionOwner bp i))) := by
  rcases x with ⟨⟨site,selected,prepared,decoded,accepted,spends,binding⟩,_⟩
  have siteAt : site = .v7 j := by
    cases found : j.bundle <;> simp [LocalActionCheck.select,found] at selected
    exact selected.symm
  subst site
  exact modern_residual_of_prepared prepared selected decoded accepted binding

abbrev Still {h : Handle} (lock : LockModel h) (s : NU8Capacity.World) : NU8Capacity.World → Prop :=
  fun z => lock.state z = lock.state s

theorem idle_frame {h : Handle} {lock : LockModel h} {t : Token bp} {mode s z}
    (idle : Idle lock t mode s) (frame : Still lock s z) : Idle lock t mode z := by
  unfold Idle at *
  rw [frame]
  exact idle

/-- The selected wire's single local visit, with no change to the executable
or to the authoritative owner's invocation. -/
def selectedVisit (h : Handle) (token : Token bp) (check : LocalActionCheck.Checker)
    (observe : NU8LocalAction.Observer) (sapling : Option NU8LocalSapling.Gate) (r : Request bp) :
    IO (Except Failure (Batch.Reply bp)) := NU8BatchWire.visitLocalAction h token check observe sapling r

/-- Local-only diagnostics are operational writes. They do not update the
owner, so an exhausted or superseded owner cannot be hidden by a log. -/
structure Diagnostics (live : NU8Capacity.World → Prop) {h : Handle} (lock : LockModel h)
    (observe : NU8LocalAction.Observer) (saplingLog : NU8LocalSapling.Trace) where
  action : ∀ payload s, live s → At (observe payload) s (fun _ z => live z ∧ Still lock s z)
  sapling : ∀ f s, live s → At (saplingLog.modify f : IO Unit) s (fun _ z => live z ∧ Still lock s z)

private theorem io_bind_assoc (first : IO α) (next : α → IO β) (finish : β → IO γ) :
    ((first >>= next) >>= finish) = (first >>= fun a => next a >>= finish) := by
  funext s
  change EST.bind (EST.bind first next) finish s = EST.bind first (fun a => EST.bind (next a) finish) s
  cases h : first s <;> simp only [EST.bind,h]

private theorem localAction_visit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log mode} {r : Request bp}
    (io : Diagnostics live lock observe log) (slot : r.group = none)
    (covered : LocalActionCheck.covers r.job = true) (x : ActionSlot check bp r.position r.job) (hs : live s) :
    let a := MixedShielded.Evidence.localAction (x.input.evidence (actionOwner bp r.position))
    At (selectedVisit h token check observe sapling r) s (fun result z => live z ∧ Still lock s z ∧
      result = .ok (.individual a false) ∧ BatchSlot mode bp r.position r.job (.individual a false)) := by
  let a := x.input.evidence (actionOwner bp r.position)
  have ran := x.input.run (actionOwner bp r.position)
  have selected := actionSelected (a := .individual a) covered rfl x.input.selected
  simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot,localVisit,NU8LocalAction.check,ran,NU8LocalAction.accept]
  rw [io_bind_assoc]
  apply (io.action _ s hs).bind
  intro _ z ⟨hz,still⟩
  apply (At.pure (post := fun (out : Except Failure MixedShielded.Evidence) t =>
    out = .ok (.localAction a) ∧ t = z) ⟨rfl,rfl⟩).bind
  intro out t ⟨eq,same⟩
  subst t
  rw [eq]
  exact At.pure ⟨hz,still,checked_individual x.layout (actionAccepted a),
    .individual x.layout (actionAccepted a) rfl selected rfl⟩

private theorem localSapling_visit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe log mode keys} {r : Request bp}
    (io : Diagnostics live lock observe log) (uncovered : LocalActionCheck.covers r.job = false)
    (x : SaplingSlot keys bp r.position r.job) (hs : live s) :
    let a := MixedShielded.Evidence.localSapling (x.input.evidence (saplingOwner bp r.position))
    At (selectedVisit h token check observe (some (NU8LocalSapling.check keys bp.owner.session bp.mixed log)) r) s
      (fun result z => live z ∧ Still lock s z ∧
        result = .ok (.individual a false) ∧ BatchSlot mode bp r.position r.job (.individual a false)) := by
  let a := x.input.evidence (saplingOwner bp r.position)
  have selected : ActionLocalSelection.selected bp.mixed.prepared bp.owner.session r.position r.job none = true := by
    simp [ActionLocalSelection.selected,uncovered,MixedShielded.actionOwned]
  have owned : MixedShielded.owned bp.mixed.prepared r.position r.job (some a) = true := by
    simp [MixedShielded.owned,LocalSaplingCheck.Evidence.associated,x.input.selected]
    exact ⟨rfl,rfl⟩
  simp only [selectedVisit,visitLocalAction,uncovered,Bool.false_eq_true,↓reduceIte,localVisit,NU8LocalSapling.check,
    x.input.run (saplingOwner bp r.position)]
  rw [io_bind_assoc]
  apply (io.sapling _ s hs).bind
  intro _ z ⟨hz,still⟩
  apply (At.pure (post := fun (out : Except Failure MixedShielded.Evidence) t =>
    out = .ok (.localSapling a) ∧ t = z) ⟨rfl,rfl⟩).bind
  intro out t ⟨eq,same⟩
  subst t
  rw [eq]
  exact At.pure ⟨hz,still,checked_individual x.layout (saplingAccepted a),
    .individual x.layout (saplingAccepted a) owned selected rfl⟩

/-- The actual start and end worlds of the local owner's positive call.
Continuation keeps its typed entries on the same ledger as the wire. -/
def PositiveUse {h : Handle} (lock : LockModel h) (token : Token bp) (row : Batch.Reply bp) (z : NU8Capacity.World) : Prop :=
  match row with
  | .localAggregate g _ cert =>
    ∃ a b, runChecked h token g a = .ok (.ok (.inr cert)) b ∧ (lock.state b).Continues (lock.state z)
  | _ => True

theorem PositiveUse.frame {h : Handle} {lock : LockModel h} {token : Token bp} {row z t}
    (used : PositiveUse lock token row z) (moved : (lock.state z).Continues (lock.state t)) :
    PositiveUse lock token row t := by
  cases row with
  | individual | aggregate => trivial
  | localAggregate =>
    obtain ⟨a,b,ran,rest⟩ := used
    exact ⟨a,b,ran,rest.trans moved⟩

private theorem group_audit {check : LocalActionCheck.Checker} {bp : Parallel.Plan}
    {g : Batch.Group bp} {r : Request bp} (x : GroupSlot check g)
    (position : r.position = g.position) (job : r.job = .modern g.modern) (covered : LocalActionCheck.covers r.job = true)
    (rs : AuditSpends g) :
    ∃ row, localJoined r g (x.action.input.residual (actionOwner bp g.position)) (.inl rs) = .ok row ∧
      BatchSlot .strict bp r.position r.job row ∧
      row = .individual (.localAction (x.action.input.evidence (actionOwner bp g.position))) true := by
  let residual := x.action.input.residual (actionOwner bp g.position)
  have accepted : rs.val.all Receipt.accepted = true := by
    rw [rs.property]
    simpa [serialReceipts,List.all_map,Function.comp_def,Member.receipt] using x.spends
  have joined : Batch.localOwnerReply g residual (.inl rs) = .ok (.individual
      (.localAction (x.action.input.evidence (actionOwner bp g.position))) true) := by
    have own : residual.owner = actionOwner bp g.position := rfl
    have same : residual.spendCalls = g.members.map Member.call := x.calls
    simp only [Batch.localOwnerReply,own,decide_true,↓reduceIte,dite_eq_left same,dite_eq_left accepted]
    rfl
  have layout : MixedShielded.association r.job (.localAction (x.action.input.evidence (actionOwner bp g.position))) = true :=
    by rw [job]; exact x.action.layout
  have yes := actionAccepted (x.action.input.evidence (actionOwner bp g.position))
  have selected := actionSelected (a := .individual (x.action.input.evidence (actionOwner bp g.position)))
    covered (congrArg (actionOwner bp) position.symm) (by rw [job]; exact x.action.input.selected)
  refine ⟨_,?_,.individual layout yes rfl selected rfl,rfl⟩
  change ((Batch.localOwnerReply g residual (.inl rs)).mapError mixedError).bind (checkedReply r) = _
  rw [joined]
  exact checked_individual layout yes

/-- A funded eligible group must call the actual owner before entering the
local residual check. On a positive return the same entries, not a second
run or counterfactual receipts, are retained by the local wire row. -/
theorem group_visit_records {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log mode} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (source : GroupSlot check g) (slot : r.group = some g) (position : r.position = g.position)
    (job : r.job = .modern g.modern) (covered : LocalActionCheck.covers r.job = true)
    (eligible : Batch.eligible g = true) (opened : Idle lock token mode s) (hs : live s)
    (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) :
    At (selectedVisit h token check observe sapling r) s (fun result z => live z ∧ Idle lock token mode z ∧
      (lock.state s).Continues (lock.state z) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ row, result = .ok row ∧ BatchSlot mode bp r.position r.job row ∧ PositiveUse lock token row z ∧
        (mode = .conditional → ∃ cert,
          row = .localAggregate g (source.action.input.residual (actionOwner bp g.position)) cert) ∧
        batchRecordBytes row ≤ evidenceRecordBytes (.localAction (source.action.input.evidence
          (actionOwner bp g.position))) + h.groupRecordNeed mode g (lock.state s).owner.issued.size) := by
  let a := source.action.input.residual (actionOwner bp g.position)
  have residual : LocalActionCheck.runResidual check (actionOwner bp r.position) r.job = .ok (some a) := by
    rw [position,job]
    exact source.action.modernResidual
  obtain ⟨out,u,ran,hu,idle,spent,owned,eq,selected,records⟩ :=
    owner.group_records session opened hs room quota source.admitted source.spends
  subst out
  have ⟨_,_,debited,_⟩ := lock.runChecked_charges ran
  have checked : NU8LocalAction.checkResidual check bp.owner.session bp.mixed observe r.position r.job u =
      .ok (.ok a) u := by simp only [NU8LocalAction.checkResidual,residual]; rfl
  have joined : ∃ row, localJoined r g a owned = .ok row ∧ BatchSlot mode bp r.position r.job row ∧
      PositiveUse lock token row u ∧ (mode = .conditional → ∃ cert, row = .localAggregate g a cert) ∧
      batchRecordBytes row ≤ evidenceRecordBytes (.localAction (source.action.input.evidence
        (actionOwner bp g.position))) + h.groupRecordNeed mode g (lock.state s).owner.issued.size := by
    cases owned with
    | inl rs =>
      cases mode with
      | conditional => exact (show False from selected).elim
      | strict =>
        obtain ⟨row,joined,slot,rfl⟩ := group_audit source position job covered rs
        exact ⟨_,joined,slot,trivial,(fun no => nomatch no),by
          simp [batchRecordBytes,Batch.Reply.observed,Batch.Reply.entries,Batch.Reply.observations,
            Handle.groupRecordNeed]⟩
    | inr cert =>
      cases mode with
      | strict => exact (show False from selected).elim
      | conditional =>
        have selected := actionSelected (a := .conditional a) covered (congrArg (actionOwner bp) position.symm)
          (by rw [job]; exact source.action.input.selected)
        refine ⟨.localAggregate g a cert,?_,?_,⟨s,u,ran,.same⟩,(fun _ => ⟨cert,rfl⟩),?_⟩
        · change checkedReply r (.localAggregate g a cert) = _
          have rest := source.layout
          have calls := source.calls
          simp [checkedReply,Batch.check,position,eligible,rest,calls,a,Except.mapError,Except.map]
        · rw [job] at selected ⊢
          exact .localAggregate position.symm eligible source.layout source.calls selected rfl
        · have length := congrArg List.length cert.entriesExact
          simp only [List.length_map] at length
          have journal := journalRecordBytes_eq cert.entries
          simp only [checkedJournalBytes] at records
          simp only [batchRecordBytes,Batch.Reply.observed,Batch.Reply.entries,Batch.Reply.observations]
          have residualRoom : evidenceRecordBytes (.conditionalAction a [] (by simp)) ≤
              evidenceRecordBytes (.localAction (source.action.input.evidence (actionOwner bp g.position))) := by
            simp only [a,evidenceRecordBytes,MixedShielded.Evidence.derived,MixedShielded.Evidence.receipts,
              ActionInput.evidence,LocalActionCheck.Evidence.calls,LocalActionCheck.Residual.calls,
              List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_append,List.sum_nil, Nat.add_zero]
            omega
          omega
  obtain ⟨row,joined,rowSource,ownedUse,positive,priced⟩ := joined
  have logSuccess : At (NU8LocalAction.accept observe r.position r.job (localDisposition owned) a) u
      (fun _ z => live z ∧ Still lock u z) := by
    unfold NU8LocalAction.accept
    exact io.action _ u hu
  obtain ⟨⟨⟩,z,logged,hz,still⟩ := logSuccess
  have frame : (lock.state u).Continues (lock.state z) := still.symm ▸ State.Continues.same
  refine ⟨.ok row,z,?_,hz,idle_frame idle still,debited.history.trans frame,
    still.symm ▸ spent,row,rfl,rowSource,ownedUse.frame frame,positive,priced⟩
  simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot]
  apply bind_run ran
  apply bind_run checked
  simp only [localJoined] at joined
  simp only [joined]
  cases owned <;> exact bind_run logged rfl

theorem group_visit {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log mode} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (source : GroupSlot check g) (slot : r.group = some g) (position : r.position = g.position)
    (job : r.job = .modern g.modern) (covered : LocalActionCheck.covers r.job = true)
    (eligible : Batch.eligible g = true) (opened : Idle lock token mode s) (hs : live s)
    (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) :
    At (selectedVisit h token check observe sapling r) s (fun result z => live z ∧ Idle lock token mode z ∧
      (lock.state s).Continues (lock.state z) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ row, result = .ok row ∧ BatchSlot mode bp r.position r.job row ∧ PositiveUse lock token row z ∧
        (mode = .conditional → ∃ cert,
          row = .localAggregate g (source.action.input.residual (actionOwner bp g.position)) cert)) :=
  (group_visit_records io owner source slot position job covered eligible opened hs session room quota).weaken
    (fun _ _ ⟨ready,idle,steps,count,row,eq,slot,used,positive,_⟩ =>
      ⟨ready,idle,steps,count,row,eq,slot,used,positive⟩)

/-- A proof refusal is derived from the exact selected and decoded source
input. No assumed return from the residual gate is needed for this case. -/
theorem invalid_modern_residual {check : LocalActionCheck.Checker} {owner : LocalActionCheck.Owner}
    {j : Authorization.Shielded.Job} {prepared : LocalActionCheck.Prepared (.v7 j)}
    (selected : LocalActionCheck.select (.modern j) = .ok (some (.v7 j)))
    (decoded : LocalActionCheck.prepare (.v7 j) = .ok prepared)
    (invalid : check prepared.input = .invalid) :
    LocalActionCheck.runResidual check owner (.modern j) = .error .invalidProof := by
  change LocalActionCheck.prepareModern j = .ok prepared at decoded
  have checked : LocalActionCheck.checkModern false check owner j = .error .invalidProof := by
    simp only [LocalActionCheck.checkModern,decoded,bind,Except.bind]
    split <;> rename_i result
    · rfl
    · simp [invalid] at result
    · simp [invalid] at result
  simp [LocalActionCheck.runResidual,selected,LocalActionCheck.checkSite,checked,bind,Except.bind]

/-- A refusing residual is checked only after the real conditional owner
returns. Its diagnostics do not refund the reached, ordered reservations. -/
theorem group_residual_refused {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {check observe sapling log} {r : Request bp} {g : Batch.Group bp}
    (io : Diagnostics live lock observe log) (owner : LocalOperations live lock token)
    (slot : r.group = some g) (covered : LocalActionCheck.covers r.job = true)
    (invalid : LocalActionCheck.runResidual check (actionOwner bp r.position) r.job = .error cause)
    (opened : Idle lock token .conditional s) (hs : live s) (session : bp.owner.session = h.session)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (valid : g.members.all Member.individual = true) :
    At (selectedVisit h token check observe sapling r) s (fun result z => live z ∧
      result = .error (NU8LocalAction.failure r.job cause) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ (call : CheckedOwnerCall h token) (charges : List Charge),
        call.group = g ∧ call.atWorld = s ∧
        LocalRowTrace h token check observe sapling r s z result [.inr call] ∧
        ReachedCharges h token g s charges ∧ (lock.state s).Charges (lock.state z) charges ∧
        (∃ cert, call.result = .ok (.inr cert)) ∧
        NU8LocalAction.checkResidual check bp.owner.session bp.mixed observe r.position r.job call.afterWorld =
          .ok (.error (NU8LocalAction.failure r.job cause)) z) := by
  obtain ⟨result,u,ran,hu,_,count,owned,rfl,selected⟩ :=
    owner.group session opened hs room quota admitted valid
  cases owned with
  | inl => exact (show False from selected).elim
  | inr cert =>
    obtain ⟨charges,reached,charged,_⟩ := lock.runChecked_charges ran
    have rejected : At (NU8LocalAction.checkResidual check bp.owner.session bp.mixed observe r.position r.job) u
        (fun a z => live z ∧ a = .error (NU8LocalAction.failure r.job cause) ∧ Still lock u z) := by
      simp only [NU8LocalAction.checkResidual,invalid,NU8LocalAction.reject]
      exact (io.action _ u hu).bind (fun _ _ ⟨hz,frame⟩ => At.pure ⟨hz,rfl,frame⟩)
    obtain ⟨_,z,checked,hz,rfl,frame⟩ := rejected
    let call : CheckedOwnerCall h token := ⟨g,s,u,.ok (.inr cert),ran⟩
    refine ⟨_,z,?_,hz,rfl,frame.symm ▸ count,call,charges,rfl,rfl,
      .owned call covered slot (.rejected checked),reached,frame.symm ▸ charged,⟨cert,rfl⟩,checked⟩
    simp only [selectedVisit,visitLocalAction,covered,↓reduceIte,slot]
    apply bind_run ran
    exact bind_run checked rfl

end Zcash.Runtime.NU8LocalBatch
