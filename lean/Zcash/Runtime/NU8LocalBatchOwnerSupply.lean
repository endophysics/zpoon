module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchOwnerProofs
import all Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedLedger
import all Zcash.Runtime.NU8LateChargesPrimitives
public import Zcash.Runtime.NU8LateChargesPrimitives
public import Zcash.Runtime.NU8LocalBatchRecordSize
import all Zcash.Runtime.NU8SelectedMixedCapacity

public section
namespace Zcash.Runtime.NU8BatchOwner
open Zcash.Experimental.NU8 Parallel.SpendBatch Acceptance NU8Capacity
open NU8Capacity.Transport

private def ChunkClean : {mode : Mode} → ChunkAnswer o mode → Prop
  | _, .fallback _ => False
  | _, .audit .. | _, .positive .. => True

private theorem ChunkClean.cast {a b : Mode} (eq : a = b) {head : ChunkAnswer o a}
    (clean : ChunkClean head) : ChunkClean (eq ▸ head : ChunkAnswer o b) := by
  cases eq
  exact clean

private theorem complete_valid {r : ReservedChunk} {bytes : ByteArray}
    (extent : 16 * r.opportunity.drawCount = bytes.size)
    (screen : Admitted r.opportunity.prior.values (r.opportunity.rawOfAllocation bytes extent))
    (valid : r.opportunity.members.all Member.individual = true) :
    ∃ done, (complete r left r.opportunity.drawCount rfl history (.ok bytes) row).2 = .ok done ∧
      ChunkClean done.answer := by
  have verdict : (evaluateLocalCore r.opportunity.members r.opportunity.drawCount r.opportunity.prior
      (localDraws bytes r.opportunity.drawCount extent) exactOps).verdict = .ok true := by
    change (r.opportunity.evaluateLocal (r.opportunity.rawOfAllocation bytes extent) exactOps).verdict = _
    rw [Opportunity.evaluateLocal_eq_evaluate]
    simpa only [exactOps] using congrArg SamplerReply.verdict (r.opportunity.all_valid_positive _ screen valid)
  simp only [complete, Id.run, dite_eq_left extent]
  split <;> rename_i eq
  · rw [verdict] at eq; cases eq
  · have yes := Except.ok.inj (eq.symm.trans verdict)
    subst yes
    split <;> rename_i hm
    · exact ⟨_,rfl,ChunkClean.cast hm.symm trivial⟩
    · simp only [↓reduceDIte]
      exact ⟨_,rfl,ChunkClean.cast hm.symm trivial⟩

private theorem positiveRow_size {r : ReservedChunk} {e : OwnedEntry} {seq : Nat} {history bytes : ByteArray}
    (wire : r.requestBytes = ByteArray.empty) (prior : history.size = 16 * r.opportunity.prior.size)
    (extent : 16 * r.opportunity.drawCount = bytes.size)
    (request : e.request = r)
    (row : e.row = ⟨seq,gate,r.opportunity.members,count,some history,.bytes bytes,reply,.notRun⟩)
    (canonical : gate.canonicalRequest = r.requestBytes) :
    batchEntryBytes e + 1 ≤ chunkRecordNeed seq r.opportunity.members := by
  have draws := r.opportunity.prior_and_draws_le
  unfold chunkRecordNeed batchEntryBytes
  simp only [row,request,canonical,wire,ByteArray.size_empty,Option.elim_some,prior,← extent]
  omega

/-- The selected owner's completion grammar bounds both its next acquisition
checkpoint and the retained entry. No verification bit enters this tariff. -/
private theorem completed_record_size {r : ReservedChunk} {done : Completed r.opportunity r.mode}
    {bytes history : ByteArray} {row : TicketReadback}
    (wire : r.requestBytes = ByteArray.empty)
    (members : row.members = r.opportunity.members)
    (canonical : row.gate.canonicalRequest = r.requestBytes)
    (notRun : row.individual = .notRun) (checkpoint : row.history = some history)
    (prior : history.size = 16 * r.opportunity.prior.size)
    (extent : 16 * r.opportunity.drawCount = bytes.size)
    (screen : Admitted r.opportunity.prior.values (r.opportunity.rawOfAllocation bytes extent))
    (valid : r.opportunity.members.all Member.individual = true)
    (returned : (complete r left r.opportunity.drawCount rfl history (.ok bytes) row).2 = .ok done) :
    done.bytes.size = 16 * done.next.size ∧
      ∀ e, done.answer.entry? = some e → batchEntryBytes e + 1 ≤ chunkRecordNeed row.sequence r.opportunity.members := by
  have next : (history ++ bytes).size = 16 * (r.opportunity.prior.size + r.opportunity.drawCount) := by
    simp only [ByteArray.size_append,prior,← extent]; omega
  have verdict : (evaluateLocalCore r.opportunity.members r.opportunity.drawCount r.opportunity.prior
      (localDraws bytes r.opportunity.drawCount extent) exactOps).verdict = .ok true := by
    change (r.opportunity.evaluateLocal (r.opportunity.rawOfAllocation bytes extent) exactOps).verdict = _
    rw [Opportunity.evaluateLocal_eq_evaluate]
    simpa only [exactOps] using congrArg SamplerReply.verdict (r.opportunity.all_valid_positive _ screen valid)
  revert returned
  simp only [complete, Id.run, dite_eq_left extent]
  split <;> rename_i eq
  · rw [verdict] at eq; cases eq
  · have yes := Except.ok.inj (eq.symm.trans verdict)
    subst yes
    split
    · intro same
      cases same
      refine ⟨next,?_⟩
      intro e eq
      change (Eq.ndrec _ _ : ChunkAnswer r.opportunity r.mode).entry? = some e at eq
      rw [ChunkAnswer.entry?_cast] at eq
      cases eq
    · simp only [↓reduceDIte]
      intro same
      cases same
      refine ⟨next,?_⟩
      intro e eq
      rw [ChunkAnswer.entry?_cast] at eq
      cases eq
      apply positiveRow_size (count := row.prefix) (reply := .reply
        (evaluateLocalCore r.opportunity.members r.opportunity.drawCount r.opportunity.prior
          (localDraws bytes r.opportunity.drawCount extent) exactOps)) wire prior extent rfl ?_ canonical
      cases row
      simp_all

private theorem complete_audit {r : ReservedChunk} {seq : Nat} {i : ChunkInput r history seq}
    (audit : r.mode = .strict) :
    ∃ done, (i.compute left).2 = .ok done ∧ ChunkClean done.answer ∧
      done.bytes = history ++ i.bytes ∧ done.answer.entry? = none := by
  classical
  let o := r.opportunity
  let raw := o.rawOfAllocation i.bytes i.extent
  let reply := evaluateLocalCore o.members o.drawCount o.prior (localDraws i.bytes o.drawCount i.extent) exactOps
  have semantics : reply = o.evaluate raw exactOps := o.evaluateLocal_eq_evaluate raw exactOps
  have screen : Admitted o.prior.values raw := i.screen
  have extent : 16 * r.opportunity.drawCount = i.bytes.size := i.extent
  have decided : reply.verdict = .ok (decide (o.idealEquation raw)) := by
    rw [semantics]
    simp [Opportunity.evaluate,exactOps,screen]
  simp only [ChunkInput.compute,complete,Id.run]
  rw [dite_eq_left extent]
  split
  · rename_i result
    change reply.verdict = .error _ at result
    rw [decided] at result
    cases result
  · split <;> rename_i selected
    · exact ⟨_,rfl,ChunkClean.cast selected.symm trivial,rfl,ChunkAnswer.entry?_cast selected.symm _⟩
    · cases audit.symm.trans selected

private theorem LocalOperations.chunk {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {r : ReservedChunk}
    (opened : OpenGroup lock t r.mode s) (hs : live s) (room : (lock.state s).owner.issued.size < h.cap)
    (audit : ¬ (lock.state s).auditShort r)
    (valid : r.mode = .conditional → r.opportunity.members.all Member.individual = true)
    (wire : r.requestBytes = ByteArray.empty) (prior : history.size = 16 * r.opportunity.prior.size) :
    At (runChunk h t r left history) s (fun a z => live z ∧ OpenGroup lock t r.mode z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + 1 ∧
      ∃ done, a = .ok done ∧ ChunkClean done.answer ∧ done.bytes.size = 16 * done.next.size ∧
        ∀ e, done.answer.entry? = some e →
          batchEntryBytes e + 1 ≤ chunkRecordNeed (lock.state s).owner.issued.size r.opportunity.members) := by
  by_cases strict : r.mode = .strict
  · have resolves (i : ChunkInput r history (lock.state s).owner.issued.size) :=
      complete_audit (i := i) (left := left) strict
    apply (io.chunkResolved opened hs room audit (fun i => (resolves i).imp fun _ h => h.1)).weaken
    rintro a z ⟨hz,active,count,i,done,returned,computed,_⟩
    obtain ⟨chosen,checked,clean,bytes,entries⟩ := resolves i
    obtain rfl := Except.ok.inj (checked.symm.trans computed)
    refine ⟨hz,active,count,chosen,returned,clean,?_,?_⟩
    · simp only [bytes,ByteArray.size_append,prior,← i.extent,chosen.grows]; omega
    · intro e found
      rw [entries] at found
      cases found
  · have conditional : r.mode = .conditional := by cases found : r.mode <;> simp_all
    have accepted := valid conditional
    have resolves (i : ChunkInput r history (lock.state s).owner.issued.size) :=
      complete_valid (left := left) (row := i.row) (history := history) i.extent i.screen accepted
    apply (io.chunkResolved opened hs room audit (fun i => (resolves i).imp fun _ h => h.1)).weaken
    rintro a z ⟨hz,active,count,i,done,returned,computed,_⟩
    obtain ⟨_,checked,clean⟩ := resolves i
    have same := Except.ok.inj (checked.symm.trans computed)
    have priced := completed_record_size wire i.members i.canonical i.notRun i.checkpoint prior i.extent i.screen accepted computed
    exact ⟨hz,active,count,done,returned,same ▸ clean,priced.1,by simpa only [i.number] using priced.2⟩

private def NoFallback {g : Parallel.SpendBatch.Group p} {mode : Mode} (out : Collected g mode chunks) : Prop :=
  match mode with
  | .strict => True
  | .conditional => out.isOk = true

private theorem collectedRecord_cons {g : Parallel.SpendBatch.Group p} {o : Opportunity} {mode : Mode}
    {head : ChunkAnswer o mode} {tail : Collected g mode chunks} {sequence : Nat}
    (bound : o.plan = p ∧ o.group.position = g.position)
    (headRoom : ∀ e, head.entry? = some e → batchEntryBytes e + 1 ≤ chunkRecordNeed sequence o.members)
    (tailRoom : journalRecordBytes tail.entries ≤ chunkRecordsNeed (sequence + 1) chunks) :
    journalRecordBytes (Collected.cons bound head tail).entries ≤
      chunkRecordsNeed sequence (o.members :: chunks) := by
  cases head with
  | audit => exact Nat.zero_le _
  | fallback => exact Nat.zero_le _
  | positive entry sample same yes exactSample =>
    cases tail with
    | error => exact Nat.zero_le _
    | ok rest =>
      have priced := headRoom entry rfl
      simpa only [journalRecordBytes,Collected.cons,Collected.entries,Except.map,List.map_cons,List.sum_cons,
        chunkRecordsNeed] using Nat.add_le_add priced tailRoom

private theorem noFallback_cons {g : Parallel.SpendBatch.Group p} {o : Opportunity} {mode : Mode}
    {head : ChunkAnswer o mode} {tail : Collected g mode chunks}
    (bound : o.plan = p ∧ o.group.position = g.position) (headClean : ChunkClean head)
    (clean : NoFallback tail) :
    NoFallback (Collected.cons bound head tail) := by
  cases head with
  | audit => trivial
  | positive =>
    cases tail
    · exact clean
    · rfl
  | fallback => exact headClean.elim

set_option maxHeartbeats 600000 in
private theorem LocalOperations.walk {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p} {admitted : g.WorkerAdmitted}
    {mode invocation funded before chunks exact prior fits history left s}
    (opened : OpenGroup lock t mode s) (hs : live s)
    (room : (lock.state s).owner.issued.size + chunks.length ≤ h.cap)
    (valid : mode = .conditional → g.members.all Member.individual = true) (historySize : history.size = 16 * prior.size) :
    At (walk h t g admitted mode invocation funded before chunks exact prior fits history left) s
      (fun a z => live z ∧ OpenGroup lock t mode z ∧
        (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + chunks.length ∧
        ∃ out, a = .ok out ∧ NoFallback out ∧
          journalRecordBytes out.entries ≤ chunkRecordsNeed (lock.state s).owner.issued.size chunks) := by
  induction chunks generalizing before prior history left s with
  | nil =>
    apply At.pure
    refine ⟨hs,opened,rfl,_,rfl,?_⟩
    cases mode
    · exact ⟨trivial, Nat.le_refl _⟩
    · exact ⟨rfl, Nat.le_refl _⟩
  | cons head rest ih =>
    let o : Opportunity := ⟨p,g,h.config.width,before,head,rest,exact,admitted.withinWorker,
      admitted.admittedKeys,prior,fits⟩
    let r : ReservedChunk := ⟨o,mode,h.config.quota,.local,invocation,ByteArray.empty,admitted,funded⟩
    have headValid : mode = .conditional → head.all Member.individual = true := by
      intro conditional
      apply List.all_eq_true.mpr
      intro m hm
      apply List.all_eq_true.mp (valid conditional)
      rw [← partition_exact h.config.width g.members, show partition h.config.width g.members = before ++ head :: rest from exact]
      exact List.mem_flatten.mpr ⟨head,by simp,hm⟩
    have enough : (lock.state s).owner.issued.size < h.cap := by simp at room; omega
    have audit : ¬ (lock.state s).auditShort r := fun short => (Nat.not_lt.mpr room) short.2.2
    simp only [NU8BatchOwner.walk]
    apply (io.chunk (r := r) opened hs enough audit headValid rfl historySize).bind
    intro a u ⟨hu,marked,count,done,doneEq,clean,nextSize,headRoom⟩
    rw [doneEq]
    apply (ih marked hu (by simp at room ⊢; omega) nextSize).bind
    intro more z ⟨hz,opened,tail,out,outEq,tailClean,tailRoom⟩
    rw [outEq]
    exact At.pure ⟨hz,opened,by simp at tail ⊢; omega,_,rfl,noFallback_cons ⟨rfl,rfl⟩ clean tailClean,
      collectedRecord_cons ⟨rfl,rfl⟩ headRoom (count ▸ tailRoom)⟩

/-- Audit returns its genuine individual outcomes; in conditional mode the
same funded, admitted group returns the owner's positive certificate. -/
def SelectedSpends {g : Parallel.SpendBatch.Group p} (mode : Mode) (owned : CheckedSpends g) : Prop :=
  match mode, owned with
  | .strict, .inl _ | .conditional, .inr _ => True
  | _, _ => False

/-- Audit returns an individual row; only conditional retention copies the
positive journal into the wire row. Owner debit reservation is independent. -/
def Handle.groupRecordNeed (h : Handle) (mode : Mode) (g : Parallel.SpendBatch.Group p) (sequence : Nat) : Nat :=
  match mode with
  | .strict => 0
  | .conditional => chunkRecordsNeed sequence (g.chunks h.config.width)

/-- The selected owner advances the sequence by the actual width partition,
even in strict mode, where the returned batch row retains no journal. -/
@[expose] def Handle.scheduleRecordNeed (h : Handle) (mode : Mode) (sequence : Nat) :
    List (Parallel.SpendBatch.Group p) → Nat
  | [] => 0
  | g :: gs => h.groupRecordNeed mode g sequence +
      h.scheduleRecordNeed mode (sequence + h.auditAttempts g) gs

def checkedJournalBytes {g : Parallel.SpendBatch.Group p} : CheckedSpends g → Nat
  | .inl _ => 0
  | .inr positive => journalRecordBytes positive.entries

private theorem selected_result_records {h : Handle} {g : Parallel.SpendBatch.Group p} {mode} {sequence : Nat}
    {out : Collected g mode (g.chunks h.config.width)} (clean : NoFallback out)
    (records : journalRecordBytes out.entries ≤ chunkRecordsNeed sequence (g.chunks h.config.width)) :
    ∃ owned, Collected.result g h.config.width id mode out = .ok owned ∧ SelectedSpends mode owned ∧
      checkedJournalBytes owned ≤ h.groupRecordNeed mode g sequence := by
  cases mode with
  | strict => exact ⟨_,rfl,trivial,Nat.le_refl _⟩
  | conditional =>
    cases out with
    | error => cases clean
    | ok => exact ⟨_,rfl,trivial,records⟩

set_option maxHeartbeats 600000 in
private theorem LocalOperations.groupRecords {live : World → Prop} {h : Handle} {lock : LockModel h} {mode : Mode}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t mode s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (valid : mode = .conditional → g.members.all Member.individual = true) :
    At (runChecked h t g) s (fun a z => live z ∧ Idle lock t mode z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ owned, a = .ok owned ∧ SelectedSpends mode owned ∧
        checkedJournalBytes owned ≤ h.groupRecordNeed mode g (lock.state s).owner.issued.size) := by
  unfold runChecked runWith
  apply (io.start session opened hs).bind
  rintro a u ⟨hu,opened,count,invocation,rfl⟩
  have keys : g.members.all NU8SpendBatch.keyAdmitted = true :=
    List.all_eq_true.mpr fun m hm => (NU8SpendBatch.keyAdmitted_iff m).mpr (admitted.admittedKeys m hm)
  have sizes : g.members.all (fun m => decide (m.signature.size = 64)) = true :=
    List.all_eq_true.mpr fun m hm => decide_eq_true (admitted.signatureSize m hm)
  have funded : mode = .strict → g.members.length ≤ h.config.quota.val := fun _ => quota
  have collect : At (collectWithResult h t g id mode invocation) u (fun out v =>
      live v ∧ OpenGroup lock t mode v ∧
      (lock.state v).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ owned, out = .ok owned ∧ SelectedSpends mode owned ∧
        checkedJournalBytes owned ≤ h.groupRecordNeed mode g (lock.state s).owner.issued.size) := by
    unfold collectWithResult
    simp only [admitted.nonempty,admitted.withinWorker,keys,sizes,dite_eq_left funded,↓reduceDIte]
    apply (io.walk (g := g) (before := []) (exact := rfl) (prior := DrawHistory.empty) (fits := Nat.le_refl 0)
      opened hu (by rw [count]; exact room) valid rfl).bind
    intro result v ⟨hv,still,paid,out,outEq,clean,priced⟩
    rw [outEq]
    obtain ⟨owned,eq,kind,records⟩ := selected_result_records clean (count ▸ priced)
    exact At.pure ⟨hv,still,by rw [paid,count]; rfl,owned,eq,kind,records⟩
  obtain ⟨out,v,collected,hv,⟨modeAt,current,isLive,ok,_,settled⟩,spent,owned,outEq,kind,records⟩ := collect
  subst out
  obtain ⟨answer,z,finished,hz,value,ended⟩ :=
    io.mutex false (fun s l => (true,some (s.finishGroup l))) (fun _ _ h => State.Transition.finishGroup h)
      v current hv isLive ok
  change answer = true at value
  subst answer
  change lock.state z = (lock.state v).finishGroup current at ended
  refine ⟨.ok owned,z,?_,hz,
    ⟨by rw [ended]; exact modeAt,{current with busy := false},by rw [ended]; rfl,ok,rfl,settled⟩,
    by rw [ended]; exact spent,owned,rfl,kind,records⟩
  apply bind_run
  · apply without_handler
    apply bind_run collected
    exact bind_run finished rfl
  · rfl

theorem LocalOperations.group_records {live : World → Prop} {h : Handle} {lock : LockModel h} {mode : Mode}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t mode s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (valid : g.members.all Member.individual = true) :
    At (runChecked h t g) s (fun a z => live z ∧ Idle lock t mode z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ owned, a = .ok owned ∧ SelectedSpends mode owned ∧
        checkedJournalBytes owned ≤ h.groupRecordNeed mode g (lock.state s).owner.issued.size) :=
  io.groupRecords session opened hs room quota admitted (fun _ => valid)

/-- A funded audit completes with the genuine, ordered individual decisions,
including false decisions. Admitted entropy is an availability prerequisite;
no aggregate bit or SpendAuth validity is required. -/
theorem LocalOperations.strict_group {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t .strict s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted) :
    At (runChecked h t g) s (fun a z => live z ∧ Idle lock t .strict z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ rs : AuditSpends g, a = .ok (.inl rs)) := by
  apply (io.groupRecords session opened hs room quota admitted (fun h => nomatch h)).weaken
  rintro a z ⟨hz,idle,paid,owned,rfl,selected,_⟩
  cases owned with
  | inl rs => exact ⟨hz,idle,paid,rs,rfl⟩
  | inr _ => exact (show False from selected).elim

theorem LocalOperations.group {live : World → Prop} {h : Handle} {lock : LockModel h} {mode : Mode}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t mode s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (valid : g.members.all Member.individual = true) :
    At (runChecked h t g) s (fun a z => live z ∧ Idle lock t mode z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ owned, a = .ok owned ∧ SelectedSpends mode owned) :=
  (io.group_records session opened hs room quota admitted valid).weaken
    (fun _ _ ⟨ready,idle,paid,owned,eq,selected,_⟩ => ⟨ready,idle,paid,owned,eq,selected⟩)

end Zcash.Runtime.NU8BatchOwner
