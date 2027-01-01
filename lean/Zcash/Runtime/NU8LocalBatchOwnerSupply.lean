module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchOwner
import all Zcash.Runtime.NU8BatchOwnerProofs
import all Zcash.Experimental.NU8.Parallel.SpendBatch.OwnedLedger
public import Zcash.Runtime.NU8BatchOwnerProofs
public import Zcash.Runtime.NU8CapacityIO
public import Zcash.Runtime.NU8LocalBatchRecordSize
import all Zcash.Runtime.NU8SelectedMixedCapacity

public section
namespace Zcash.Runtime.NU8BatchOwner
open Zcash.Experimental.NU8 Parallel.SpendBatch Acceptance NU8Capacity
open NU8Capacity.Transport

/-- The selected token is current and settled at this position. These are
synchronization facts, not a result of any authorization call. -/
def Idle {h : Handle} (lock : LockModel h) (t : Token p) (mode : Mode) (s : World) : Prop :=
  (lock.state s).mode = some mode ∧
  ∃ l, (lock.state s).live = some l ∧ l.key = t.key ∧ l.busy = false ∧ l.pending = none

/-- Availability for the selected token's mutex and entropy source. A
linearized callback runs against the same projected state, with no competing
owner mutation until its write. Entropy is supplied at the real outstanding
ticket and must pass screening against that group's reached draw history.
Neither service supplies a signature, an equation verdict or an owner return. -/
structure LocalOperations (live : World → Prop) {h : Handle} (lock : LockModel h) (t : Token p) where
  private mutex : ∀ {α : Type} (refused : α) (step : State h.session h.cap → Live → Update h.session h.cap α),
    (∀ (st : State h.session h.cap) (current : Live),
      st.live = some current → st.Step ((step st current).2.getD st)) →
    ∀ s l, live s → (lock.state s).live = some l → l.key = t.key →
    At (withLive h t refused step) s (fun a z => live z ∧ a = (step (lock.state s) l).1 ∧
      lock.state z = (step (lock.state s) l).2.getD (lock.state s))
  private entropy : ∀ (request : ReservedChunk) s l ticket pending, live s →
    (lock.state s).live = some l → l.key = t.key → l.atTicket ticket = some pending →
    (lock.state s).owner.issued[ticket.sequence]? = some request →
    At (acquire h request.opportunity.drawCount) s (fun a z => live z ∧ lock.state z = lock.state s ∧
      ∃ (bytes : ByteArray) (extent : 16 * request.opportunity.drawCount = bytes.size),
        a = .ok bytes ∧ Admitted request.opportunity.prior.values (request.opportunity.rawOfAllocation bytes extent))

private theorem reserve_room {s : State session cap} {l : Live} {r : ReservedChunk}
    (valid : s.Valid) (empty : l.pending = none) (room : s.owner.issued.size < cap)
    (audit : ¬ s.auditShort r) :
    ∃ ticket next, s.reserve l r = (.ok ticket,some next) := by
  have allowed : (⟨session, r.invocation, r.requestBytes, r.lane, r.range, r.mode, r.quota,
    r.opportunity.width⟩ : EntryGate).Allows session r := by simp [EntryGate.Allows]
  simp [State.reserve, empty, audit, Owner.reserveEntered, Owner.reserve, valid.openOwner, room, allowed]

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

private theorem without_handler {a : IO α} {s t : World} {out : α}
    (ran : a s = .ok out t) (handle : IO.Error → IO α) :
    (try a catch e => handle e) s = .ok out t := by
  change EST.tryCatch a handle s = _
  simp [EST.tryCatch, ran]

private def OpenGroup {h : Handle} (lock : LockModel h) (t : Token p) (mode : Mode) (s : World) : Prop :=
  (lock.state s).mode = some mode ∧
  ∃ l, (lock.state s).live = some l ∧ l.key = t.key ∧ l.busy = true ∧ l.pending = none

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

set_option maxHeartbeats 2000000 in
private theorem LocalOperations.chunk {live : World → Prop} {h : Handle} {lock : LockModel h}
    {t : Token p} (io : LocalOperations live lock t) {r : ReservedChunk}
    (opened : OpenGroup lock t r.mode s) (hs : live s) (room : (lock.state s).owner.issued.size < h.cap)
    (audit : ¬ (lock.state s).auditShort r)
    (valid : r.opportunity.members.all Member.individual = true)
    (wire : r.requestBytes = ByteArray.empty) (prior : history.size = 16 * r.opportunity.prior.size) :
    At (runChunk h t r left history) s (fun a z => live z ∧ OpenGroup lock t r.mode z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + 1 ∧
      ∃ done, a = .ok done ∧ ChunkClean done.answer ∧ done.bytes.size = 16 * done.next.size ∧
        ∀ e, done.answer.entry? = some e →
          batchEntryBytes e + 1 ≤ chunkRecordNeed (lock.state s).owner.issued.size r.opportunity.members) := by
  obtain ⟨selected,l,active,key,busy,empty⟩ := opened
  have invariant := (lock.rooted s).valid State.valid_initial
  obtain ⟨ticket,next,reserved⟩ := reserve_room invariant empty room audit
  obtain ⟨issued,owner,gate,_,ok,allowed,issuedAt,shape⟩ :=
    State.reserve_value (show ((lock.state s).reserve l r).2 = some next from congrArg Prod.snd reserved)
  have sameTicket : issued = ticket := Except.ok.inj (ok.symm.trans (congrArg Prod.fst reserved))
  subst issued
  obtain ⟨_,sequence,count,_,onLedger⟩ := Owner.reserved issuedAt
  let pending : Pending := ⟨ticket,⟨ticket.sequence,gate,r.opportunity.members,none,none,
      .missing .notDispatched,.missing .notDispatched,.notRun⟩⟩
  let running := {l with pending := some pending}
  unfold runChunk reserve
  apply (io.mutex (.error stale) (fun s l => s.reserve l r) (fun _ _ h => reserve_step h) s l hs active key).bind
  intro answer u ⟨hu,answerEq,atReserve⟩
  rw [reserved] at answerEq atReserve
  subst answer
  change lock.state u = next at atReserve
  rw [shape] at atReserve
  have activeU : (lock.state u).live = some running := by rw [atReserve]
  have atTicket : running.atTicket ticket = some pending := by simp [Live.atTicket,running,pending]
  let saved := {pending with row := {pending.row with
    «prefix» := some r.opportunity.drawCount, history := some history}}
  let staged := {l with pending := some saved}
  have stageEq : (lock.state u).checkpoint running ticket r.opportunity.drawCount history =
      (true, some {lock.state u with live := some staged}) := by
    simp [State.checkpoint, atTicket, running, staged, saved]
  unfold checkpoint
  have checkpointStep : ∀ (st : State h.session h.cap) current, st.live = some current →
      st.Step ((st.checkpoint current ticket r.opportunity.drawCount history).2.getD st) := by
    intro st current active
    cases wrote : (st.checkpoint current ticket r.opportunity.drawCount history).2 with
    | none => exact State.Transition.same
    | some next => exact State.Transition.checkpoint active wrote
  apply (io.mutex false (fun s l => s.checkpoint l ticket r.opportunity.drawCount history)
    checkpointStep u running hu activeU key).bind
  intro answer v ⟨hv,answerEq,stateV⟩
  rw [stageEq] at answerEq stateV
  subst answer
  change lock.state v = {lock.state u with live := some staged} at stateV
  have activeV : (lock.state v).live = some staged := by rw [stateV]
  have savedTicket : staged.atTicket ticket = some saved := by simp [Live.atTicket,staged,saved,pending]
  have issued : (lock.state v).owner.issued[ticket.sequence]? = some r := by
    rw [stateV,atReserve]
    exact onLedger
  apply (io.entropy r v staged ticket saved hv activeV key savedTicket issued).bind
  intro allocation w ⟨hw,stateW,bytes,extent,allocationEq,screen⟩
  subst allocation
  have activeW : (lock.state w).live = some staged := stateW ▸ activeV
  have invariantW := (lock.rooted w).valid State.valid_initial
  obtain ⟨done,completed,clean⟩ :=
    complete_valid (left := left) (history := history) (row := saved.row) extent screen valid
  obtain ⟨after,finished⟩ := State.canFinish invariantW activeW
    (show staged.pending = some saved from rfl)
    (complete r left r.opportunity.drawCount rfl history (.ok bytes) saved.row).1
  have delivered : (lock.state w).deliver staged ticket r left r.opportunity.drawCount rfl history (.ok bytes) =
      (.ok done,some after) := by
    simp [State.deliver, savedTicket, finished, completed]
  have afterOwner := (State.finish_ledger finished).2.1
  obtain ⟨_,_,_,afterShape⟩ := State.finish_value finished
  refine (io.mutex (.error stale) (fun s l => s.deliver l ticket r left r.opportunity.drawCount rfl history (.ok bytes))
    (fun _ _ h => deliver_step h) w staged hw activeW key).weaken ?_
  intro a z ⟨hz,answerEq,stateZ⟩
  rw [delivered] at answerEq stateZ
  change lock.state z = after at stateZ
  have priced := completed_record_size (row := saved.row) wire rfl allowed.2.2.1 rfl rfl prior extent screen valid completed
  refine ⟨hz,⟨?_,l,?_,key,busy,empty⟩,?_,done,answerEq,clean,priced.1,?_⟩
  · rw [stateZ,afterShape,stateW,stateV,atReserve]
    exact selected
  · rw [stateZ,afterShape]
    simp only [staged]
    have eq : {l with pending := none} = l := by cases l; simp_all
    rw [eq]
  · rw [stateZ,afterOwner,stateW,stateV,atReserve]
    simp only [count,Array.size_push]
  · simpa only [saved,pending,sequence] using priced.2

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
    (valid : g.members.all Member.individual = true) (historySize : history.size = 16 * prior.size) :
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
    have headValid : head.all Member.individual = true := by
      apply List.all_eq_true.mpr
      intro m hm
      apply List.all_eq_true.mp valid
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

def Handle.groupQuota (h : Handle) : Nat := h.config.quota.val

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
theorem LocalOperations.group_records {live : World → Prop} {h : Handle} {lock : LockModel h} {mode : Mode}
    {t : Token p} (io : LocalOperations live lock t) {g : Parallel.SpendBatch.Group p}
    (session : p.owner.session = h.session) (opened : Idle lock t mode s) (hs : live s)
    (room : (lock.state s).owner.issued.size + h.auditAttempts g ≤ h.cap)
    (quota : g.members.length ≤ h.groupQuota) (admitted : g.WorkerAdmitted)
    (valid : g.members.all Member.individual = true) :
    At (runChecked h t g) s (fun a z => live z ∧ Idle lock t mode z ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + h.auditAttempts g ∧
      ∃ owned, a = .ok owned ∧ SelectedSpends mode owned ∧
        checkedJournalBytes owned ≤ h.groupRecordNeed mode g (lock.state s).owner.issued.size) := by
  obtain ⟨selected,l,active,key,idle,empty⟩ := opened
  let invocation := (lock.state s).invocation
  let busy := {l with busy := true}
  have startEq : (lock.state s).startGroup l p.owner.session =
      (.ok (mode,invocation), some {lock.state s with invocation := invocation + 1, live := some busy}) := by
    simp [State.startGroup,session,selected,idle,busy,invocation]
  unfold runChecked runWith startGroup
  have startStep : ∀ (st : State h.session h.cap) current, st.live = some current →
      st.Step ((st.startGroup current p.owner.session).2.getD st) := by
    intro st current active
    cases wrote : (st.startGroup current p.owner.session).2 with
    | none => exact State.Transition.same
    | some next => exact State.Transition.startGroup active wrote
  apply (io.mutex (.error stale) (fun s l => s.startGroup l p.owner.session) startStep s l hs active key).bind
  intro a u ⟨hu,value,started⟩
  rw [startEq] at value started
  subst a
  change lock.state u = {lock.state s with invocation := invocation + 1, live := some busy} at started
  have opened : OpenGroup lock t mode u :=
    ⟨by rw [started]; exact selected,busy,by rw [started],key,rfl,empty⟩
  have count : (lock.state u).owner.issued.size = (lock.state s).owner.issued.size := by rw [started]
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
