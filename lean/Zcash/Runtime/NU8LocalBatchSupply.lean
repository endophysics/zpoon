module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8BatchWire
import all Zcash.Runtime.NU8BatchWireTrace
import all Zcash.Runtime.NU8LocalBatchSlots
import all Zcash.Experimental.NU8.Acceptance.BatchEvidence
import all Zcash.Runtime.NU8SelectedMixedCapacity
public import Zcash.Runtime.NU8LocalBatchSlots

public section
namespace Zcash.Runtime.NU8LocalBatch
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity NU8BatchWire
open Parallel.SpendBatch NU8BatchOwner NU8MixedShieldedWire
open Authorization.Shielded (Receipt)
open Zcash.Validation.Historical
open NU8Capacity.Transport

/-- Only the canonical local producer for this physical occurrence supplies
the typed evidence whose bytes are reserved, including the full Action
receipt inventory before conditional SpendAuth elision. -/
inductive RecordSource (keys : Option SaplingGroth16.Keys) (check : LocalActionCheck.Checker)
    (bp : Parallel.Plan) (i : Nat) (j : MixedShielded.Job) : MixedShielded.Evidence → Prop where
  | sapling (pool : j.pool = .sapling) (chosen : keys = some k)
      (ran : LocalSaplingCheck.run k (saplingOwner bp i) j = .ok (some a)) :
      RecordSource keys check bp i j (.localSapling a)
  | action (covered : LocalActionCheck.covers j = true)
      (ran : LocalActionCheck.run check (actionOwner bp i) j = .ok (some a)) :
      RecordSource keys check bp i j (.localAction a)

private theorem RecordSource.unique {keys check bp i j a b}
    (first : RecordSource keys check bp i j a) (second : RecordSource keys check bp i j b) : a = b := by
  cases first with
  | sapling pool chosen ran =>
    cases second with
    | sapling _ other returned =>
      cases Option.some.inj (chosen.symm.trans other)
      cases Option.some.inj (Except.ok.inj (ran.symm.trans returned))
      rfl
    | action covered => simp [LocalActionCheck.covers,pool] at covered
  | action covered ran =>
    cases second with
    | sapling pool => simp [LocalActionCheck.covers,pool] at covered
    | action _ returned =>
      cases Option.some.inj (Except.ok.inj (ran.symm.trans returned))
      rfl

inductive RecordSchedule (keys : Option SaplingGroth16.Keys) (check : LocalActionCheck.Checker)
    (bp : Parallel.Plan) : Nat → List MixedShielded.Job → List MixedShielded.Evidence → Prop where
  | nil : RecordSchedule keys check bp i [] []
  | cons : RecordSource keys check bp i job row → RecordSchedule keys check bp (i+1) jobs rows →
      RecordSchedule keys check bp i (job :: jobs) (row :: rows)

theorem RecordSchedule.ofSlots {keys check bp i jobs rows}
    (count : jobs.length = rows.length)
    (atSlot : ∀ k j row, jobs[k]? = some j → rows[k]? = some row → RecordSource keys check bp (i+k) j row) :
    RecordSchedule keys check bp i jobs rows := by
  induction jobs generalizing i rows with
  | nil => cases rows with
    | nil => exact .nil
    | cons => simp at count
  | cons job jobs ih =>
    cases rows with
    | nil => simp at count
    | cons row rows =>
      exact .cons (by simpa only [Nat.add_zero] using atSlot 0 job row rfl rfl)
        (ih (Nat.succ.inj count) fun k j r hj hr => by
          simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm 1 k] using atSlot (k+1) j r hj hr)

/-- The selected source addresses exactly the reached job and its original
position. The pure local gates run from these per-primitive judgments. -/
structure Sources (check : LocalActionCheck.Checker) (keys : Option SaplingGroth16.Keys)
    (bp : Parallel.Plan) (limits : Limits) : Prop where
  individual : ∀ i j r, bp.shielded[i]? = some j → requestLocalAction bp limits keys.isSome (j,i) = .ok r →
    LocalActionCheck.covers j = true → r.group = none → Nonempty (ActionSlot check bp i j)
  owned : ∀ i j r g, bp.shielded[i]? = some j → requestLocalAction bp limits keys.isSome (j,i) = .ok r →
    LocalActionCheck.covers j = true → r.group = some g → Nonempty (GroupSlot check g)
  sapling : ∀ i j r k, bp.shielded[i]? = some j → requestLocalAction bp limits keys.isSome (j,i) = .ok r →
    LocalActionCheck.covers j = false → keys = some k → Nonempty (SaplingSlot k bp i j)

/-- The only external shielded alternative in an Action-selected run is an
emitted native slot; its packet cannot stand in for any omitted local call.
Availability is conditional on the actual prefix and cumulative wire use. -/
structure NativeSlots (live : NU8Capacity.World → Prop) {h : Handle} (lock : LockModel h) (bp : Parallel.Plan)
    (keys : Option SaplingGroth16.Keys) (limits : Limits) (native : String)
    (trace : IO.Ref (List Json)) (full : ExtraCheck) where
  bound : Json → Nat
  funded : ∀ (rs : List (Request bp)),
    bp.shielded.zipIdx.mapM (requestLocalAction bp limits keys.isSome) = .ok rs →
    NU8Framing.permits limits.outputBytes ((rs.filterMap Request.packet).map bound).sum = true
  receive : ∀ i j (r : Request bp) q used log s, bp.shielded[i]? = some j →
    requestLocalAction bp limits keys.isSome (j,i) = .ok r → r.packet = some q →
    NU8Framing.permits limits.outputBytes (used + bound q) = true → live s →
    At (receiveNative limits native trace q used log) s (fun a z => live z ∧ Still lock s z ∧
      ∃ (packet : Json) (nextUsed : Nat) (nextLog : Array Json) (key : Zcash.Types.Hash32) (receipts : List Receipt),
        a = .ok (packet,nextUsed,nextLog) ∧ nextUsed ≤ used + bound q ∧
        decodeEvidence packet = .ok (.mk key receipts) ∧
        MixedShielded.association r.job (.mk key receipts) = true ∧ receipts.all Receipt.accepted = true ∧
        At (full r.position r.job (.mk key receipts)) z (fun a t => a = .ok () ∧ live t ∧ Still lock z t))

abbrev saplingGate (keys : Option SaplingGroth16.Keys) (bp : Parallel.Plan) (log : NU8LocalSapling.Trace) :=
  keys.map fun k => NU8LocalSapling.check k bp.owner.session bp.mixed log

/-- Operating conditions at the wire entrance, after token installation, and
for the actual later effects. Debit room is checked separately against the
real request list, never supplied by this structure. -/
structure Supply (live : NU8Capacity.World → Prop) {h : Handle} (lock : LockModel h) {bp : Parallel.Plan}
    (token : Token bp) (mode : Mode) (check : LocalActionCheck.Checker) (keys : Option SaplingGroth16.Keys)
    (observe : NU8LocalAction.Observer) (log : NU8LocalSapling.Trace) (limits : Limits)
    (native : String) (trace : IO.Ref (List Json)) (full : ExtraCheck) (s : NU8Capacity.World) where
  owner : LocalOperations live lock token
  ready : Idle lock token mode s
  session : bp.owner.session = h.session
  diagnostics : Diagnostics live lock observe log
  sources : Sources check keys bp limits
  nativeSlots : NativeSlots live lock bp keys limits native trace full

private theorem request_shape {bp : Parallel.Plan} {keys : Option SaplingGroth16.Keys}
    {limits i j} {r : Request bp} (atJob : bp.shielded[i]? = some j)
    (built : requestLocalAction bp limits keys.isSome (j,i) = .ok r) :
    r.position = i ∧ r.job = j ∧
      (LocalActionCheck.covers j = true → r.packet = none ∧ r.group = (select bp i).filter Batch.eligible) ∧
      (LocalActionCheck.covers j = false → r.group = none ∧
        (keys.isSome = true → r.packet = none) ∧ (keys = none → ∃ q, r.packet = some q)) := by
  have coveredSelect : ∀ g, select bp i = some g → LocalActionCheck.covers j = true := by
    intro g chosen
    have pos := selected_position chosen
    have found := Batch.group_at g
    rw [pos, atJob] at found
    rw [Option.some.inj found]
    simp [LocalActionCheck.covers,MixedShielded.Job.pool,g.bundleAt,g.ironwood]
  unfold requestLocalAction at built
  cases covered : LocalActionCheck.covers j with
  | true =>
    simp only [covered,↓reduceIte,Except.ok.injEq] at built
    subst r
    exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩,fun no => nomatch no⟩
  | false =>
    have noGroup : select bp i = none := by
      cases chosen : select bp i with
      | none => rfl
      | some g => exact (Bool.noConfusion (covered.symm.trans (coveredSelect g chosen)))
    have pool : j.pool = .sapling := by simpa [LocalActionCheck.covers] using covered
    simp only [covered,Bool.false_eq_true,↓reduceIte] at built
    unfold request at built
    cases keys with
    | none =>
      simp only [Option.isSome_none,Bool.false_and,Bool.false_eq_true,↓reduceIte,noGroup,Option.filter_none,
        bind,Except.bind,pure,Except.pure] at built
      split at built <;> cases built
      exact ⟨rfl,rfl,by simp,fun _ => ⟨rfl,by simp,fun _ => ⟨_,rfl⟩⟩⟩
    | some k =>
      simp only [Option.isSome_some,pool,beq_self_eq_true,Bool.and_true,↓reduceIte,pure,Except.pure,Except.ok.injEq] at built
      subst r
      exact ⟨rfl,rfl,by simp,fun _ => ⟨rfl,fun _ => rfl,by simp⟩⟩

private abbrev cost (h : Handle) (r : Request bp) : Nat := r.group.elim 0 h.auditAttempts

private theorem permits_mono {cap lo hi : Nat} (h : NU8Framing.permits cap hi = true) (order : lo ≤ hi) :
    NU8Framing.permits cap lo = true := by
  by_cases z : cap = 0
  · simp [NU8Framing.permits,z]
  · have bound : hi ≤ cap := by simpa [NU8Framing.permits,z] using h
    simp [NU8Framing.permits,order.trans bound]

private theorem cost_sum {h : Handle} {ls : List (Request bp)} :
    (ls.map (cost h)).sum = ((ls.filterMap (·.group)).map h.auditAttempts).sum := by
  induction ls with
  | nil => rfl
  | cons r rs ih => cases eq : r.group <;> simp [cost,eq,ih]

private theorem native_step {live : NU8Capacity.World → Prop} {h : Handle} {token : Token bp} {lock : LockModel h}
    {full residual mode} {r : Request bp} {packet key receipts}
    (service : At (full r.position r.job (.mk key receipts)) s (fun a z => a = .ok () ∧ live z ∧ Still lock s z))
    (decoded : decodeEvidence packet = .ok (.mk key receipts))
    (layout : MixedShielded.association r.job (.mk key receipts) = true) (accepted : receipts.all Receipt.accepted = true)
    (noneGroup : r.group = none) (uncovered : LocalActionCheck.covers r.job = false) :
    At (visit h token full residual r packet) s (fun result z => live z ∧ Still lock s z ∧ ∃ row,
      result = .ok row ∧ BatchSlot mode bp r.position r.job row ∧ PositiveUse lock token row z) := by
  simp only [visit,noneGroup,decoded]
  apply service.bind
  intro a t ⟨eq,ht,frame⟩
  subst a
  have selected : ActionLocalSelection.selected bp.mixed.prepared bp.owner.session r.position r.job none = true :=
    by simp [ActionLocalSelection.selected,uncovered,MixedShielded.actionOwned]
  exact At.pure ⟨ht,frame,_,checked_individual layout accepted,
    .individual layout accepted rfl selected rfl,trivial⟩

private theorem local_step {live : NU8Capacity.World → Prop} {h : Handle} {lock : LockModel h} {bp : Parallel.Plan}
    {token : Token bp} {mode check keys observe log limits native trace full start}
    (io : Supply live lock token mode check keys observe log limits native trace full start)
    {i j} {r : Request bp} {s : NU8Capacity.World}
    (atJob : bp.shielded[i]? = some j)
    (built : requestLocalAction bp limits keys.isSome (j,i) = .ok r) (packet : r.packet = none)
    (hs : live s) (idle : Idle lock token mode s) (room : (lock.state s).owner.issued.size + cost h r ≤ h.cap)
    (quota : ∀ g, r.group = some g → g.members.length ≤ h.groupQuota) :
    At (selectedVisit h token check observe (saplingGate keys bp log) r) s (fun result z => live z ∧
      Idle lock token mode z ∧ (lock.state s).Continues (lock.state z) ∧
      (lock.state z).owner.issued.size = (lock.state s).owner.issued.size + cost h r ∧
      ∃ row, result = .ok row ∧ BatchSlot mode bp i j row ∧ PositiveUse lock token row z ∧
        ∀ source, RecordSource keys check bp i j source →
          batchRecordBytes row ≤ evidenceRecordBytes source +
            r.group.elim 0 (fun g => h.groupRecordNeed mode g (lock.state s).owner.issued.size)) := by
  obtain ⟨position,job,action,sapling⟩ := request_shape atJob built
  subst i
  subst j
  cases covered : LocalActionCheck.covers r.job with
  | true =>
    cases slot : r.group with
    | none =>
      obtain ⟨source⟩ := io.sources.individual r.position r.job r atJob built covered slot
      refine (localAction_visit (mode := mode) io.diagnostics slot covered source hs).weaken ?_
      intro result z ⟨hz,frame,eq,verified⟩
      refine ⟨hz,idle_frame idle frame,frame.symm ▸ State.Continues.same,
        by simp [frame,cost,slot],_,eq,verified,trivial,?_⟩
      intro e reference
      have same := reference.unique (.action covered (source.input.run _))
      subst e
      simp [batchRecordBytes,Batch.Reply.observed,Batch.Reply.entries,Batch.Reply.observations]
    | some g =>
      have chosen := (action covered).2
      rw [slot] at chosen
      have ⟨chosen,eligible⟩ := Option.filter_eq_some_iff.mp chosen.symm
      have pos := selected_position chosen
      have hit : r.job = .modern g.modern := by
        have origin := Batch.group_at g
        rw [pos,atJob] at origin
        exact Option.some.inj origin
      obtain ⟨source⟩ := io.sources.owned r.position r.job r g atJob built covered slot
      refine (group_visit_records io.diagnostics io.owner source slot pos.symm hit covered eligible idle hs
        io.session (by simpa [cost,slot] using room) (quota g slot)).weaken ?_
      intro result z ⟨hz,current,step,count,row,eq,verified,used,_,priced⟩
      refine ⟨hz,current,step,by simpa [cost,slot] using count,row,eq,verified,used,?_⟩
      intro e reference
      rw [hit,pos.symm] at reference
      have same := reference.unique (.action (hit ▸ covered) (source.action.input.run _))
      simpa only [slot,Option.elim_some,same] using priced
  | false =>
    obtain ⟨slot,_,native⟩ := sapling covered
    cases selected : keys with
    | none =>
      obtain ⟨q,hq⟩ := native selected
      rw [packet] at hq
      cases hq
    | some k =>
      obtain ⟨source⟩ := io.sources.sapling r.position r.job r k atJob built covered selected
      refine (localSapling_visit (mode := mode) io.diagnostics covered source hs).weaken ?_
      intro result z ⟨hz,frame,eq,verified⟩
      refine ⟨hz,idle_frame idle frame,frame.symm ▸ State.Continues.same,
        by simp [frame,cost,slot],_,eq,verified,trivial,?_⟩
      intro e reference
      have pool : r.job.pool = .sapling := by simpa [LocalActionCheck.covers] using covered
      have same := reference.unique (.sapling pool rfl (source.input.run _))
      subst e
      simp [batchRecordBytes,Batch.Reply.observed,Batch.Reply.entries,Batch.Reply.observations]

set_option maxHeartbeats 800000 in
private theorem run_slots {live : NU8Capacity.World → Prop} {h : Handle} {lock : LockModel h} {bp : Parallel.Plan}
    {token : Token bp} {mode check keys observe logRef limits native trace full residual start}
    (io : Supply live lock token mode check keys observe logRef limits native trace full start)
    {i : Nat} {jobs : List MixedShielded.Job} {rs : List (Request bp)} {s : NU8Capacity.World}
    (built : (jobs.zipIdx i).mapM (requestLocalAction bp limits keys.isSome) = .ok rs)
    (original : ∀ k j, jobs[k]? = some j → bp.shielded[i+k]? = some j)
    (hs : live s) (idle : Idle lock token mode s)
    (room : (lock.state s).owner.issued.size + (rs.map (cost h)).sum ≤ h.cap)
    (quota : ∀ r ∈ rs, ∀ g, r.group = some g → g.members.length ≤ h.groupQuota)
    (used : Nat) (log : Array Json) (acc : Array (Batch.Reply bp))
    (available : NU8Framing.permits limits.outputBytes
      (used + ((rs.filterMap Request.packet).map io.nativeSlots.bound).sum) = true) :
    At (incremental h token limits native trace full residual
      (visitLocalAction h token check observe (saplingGate keys bp logRef)) rs used log acc) s
      (fun result z => live z ∧ Idle lock token mode z ∧ (lock.state s).Continues (lock.state z) ∧
        ∃ rows, result = .ok (acc.toList ++ rows) ∧ BatchSlotRows mode bp i jobs rows ∧
          (∀ row ∈ rows, PositiveUse lock token row z) ∧
          ((∀ r ∈ rs, r.packet = none) → ∀ source, RecordSchedule keys check bp i jobs source →
            (rows.map batchRecordBytes).sum ≤ (source.map evidenceRecordBytes).sum +
              h.scheduleRecordNeed mode (lock.state s).owner.issued.size (rs.filterMap (·.group)))) := by
  induction jobs generalizing rs i s used log acc with
  | nil =>
    simp only [List.zipIdx_nil,List.mapM_nil,pure,Except.pure,Except.ok.injEq] at built
    subst rs
    refine At.pure ⟨hs,idle,.same,[],by simp,.nil,by simp,?_⟩
    intro _ _ _
    exact Nat.zero_le _
  | cons j jobs ih =>
    rw [List.zipIdx_cons] at built
    obtain ⟨r,rs,head,tail,rfl⟩ := EthLib.Base.mapM_cons_ok.mp built
    have atJob := original 0 j rfl
    simp only [Nat.add_zero] at atJob
    have restOriginal : ∀ k a, jobs[k]? = some a → bp.shielded[i+1+k]? = some a := by
      intro k a seen
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using original (k+1) a seen
    have tailQuota := fun r mem => quota r (List.mem_cons_of_mem _ mem)
    have oneQuota := quota r List.mem_cons_self
    simp only [List.map_cons,List.sum_cons] at room
    have resume {row u left diagnostics}
        (hu : live u) (current : Idle lock token mode u) (step : (lock.state s).Continues (lock.state u))
        (count : (lock.state u).owner.issued.size = (lock.state s).owner.issued.size + cost h r)
        (source : BatchSlot mode bp i j row) (usedHere : PositiveUse lock token row u)
        (priced : r.packet = none → ∀ e, RecordSource keys check bp i j e →
          batchRecordBytes row ≤ evidenceRecordBytes e +
            r.group.elim 0 (fun g => h.groupRecordNeed mode g (lock.state s).owner.issued.size))
        (nextRoom : NU8Framing.permits limits.outputBytes
          (left + ((rs.filterMap Request.packet).map io.nativeSlots.bound).sum) = true) :
        At (incremental h token limits native trace full residual
          (visitLocalAction h token check observe (saplingGate keys bp logRef)) rs left diagnostics (acc.push row)) u
          (fun result z => live z ∧ Idle lock token mode z ∧ (lock.state s).Continues (lock.state z) ∧
            ∃ rows, result = .ok (acc.toList ++ rows) ∧ BatchSlotRows mode bp i (j :: jobs) rows ∧
              (∀ row ∈ rows, PositiveUse lock token row z) ∧
              ((∀ req ∈ r :: rs, req.packet = none) → ∀ expected,
                RecordSchedule keys check bp i (j :: jobs) expected →
                (rows.map batchRecordBytes).sum ≤ (expected.map evidenceRecordBytes).sum +
                  h.scheduleRecordNeed mode (lock.state s).owner.issued.size ((r :: rs).filterMap (·.group)))) := by
      refine (ih tail restOriginal hu current (by omega) tailQuota left diagnostics _ nextRoom).weaken ?_
      intro result z ⟨hz,idle,continued,rows,returned,rest,other,tailPrice⟩
      refine ⟨hz,idle,step.trans continued,row :: rows,?_,.cons source rest,?_,?_⟩
      · simpa only [Array.toList_push,List.append_assoc,List.singleton_append] using returned
      · intro a mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact usedHere.frame continued
        · exact other a later
      · intro noPacket expected scheduled
        cases scheduled with
        | cons point later =>
          have one := priced (noPacket _ List.mem_cons_self) _ point
          have more := tailPrice (fun req mem => noPacket req (List.mem_cons_of_mem _ mem)) _ later
          cases group : r.group with
          | none =>
            simp only [cost,group,Option.elim_none,Nat.add_zero] at one count
            rw [count] at more
            simpa only [List.filterMap_cons,group,List.map_cons,List.sum_cons,Nat.add_assoc] using
              Nat.add_le_add one more
          | some g =>
            simp only [cost,group,Option.elim_some] at one count
            rw [count] at more
            simp only [List.filterMap_cons,group,List.map_cons,List.sum_cons,Handle.scheduleRecordNeed]
            omega
    simp only [incremental]
    cases packet : r.packet with
    | none =>
      apply (local_step io atJob head packet hs idle (by omega) oneQuota).bind
      intro result u ⟨hu,current,step,count,row,eq,source,usedHere,priced⟩
      rw [eq]
      exact resume hu current step count source usedHere (fun _ => priced)
        (by simpa only [List.filterMap_cons,packet] using available)
    | some q =>
      obtain ⟨pos,job,localSlot,nativeSlot⟩ := request_shape atJob head
      have notAction : LocalActionCheck.covers j = false := by
        cases covered : LocalActionCheck.covers j with
        | false => rfl
        | true =>
          have missing := (localSlot covered).1
          rw [packet] at missing
          cases missing
      have empty := (nativeSlot notAction).1
      have total : NU8Framing.permits limits.outputBytes (used + (io.nativeSlots.bound q +
          ((rs.filterMap Request.packet).map io.nativeSlots.bound).sum)) = true := by
        simpa only [List.filterMap_cons,packet,List.map_cons,List.sum_cons] using available
      apply (io.nativeSlots.receive i j r q used log s atJob head packet
        (permits_mono total (by omega)) hs).bind
      intro arrived u ⟨hu,unchanged,returnedPacket,used',log',key,receipts,eq,reached,decoded,layout,accepted,delivery⟩
      rw [eq]
      apply (native_step (mode := mode) delivery decoded layout accepted empty (job ▸ notAction)).bind
      intro result v ⟨hv,still,row,eq,source,usedHere⟩
      rw [eq]
      have frame := still.trans unchanged
      exact resume hv (idle_frame idle frame) (frame.symm ▸ State.Continues.same)
        (by simp [frame,cost,empty]) (pos ▸ job ▸ source) usedHere
        (fun no => by rw [packet] at no; cases no) (permits_mono total (by omega))

/-- Produce the selected wire's exact reached result from the actual
request grammar, owner credit, original primitive judgments and reached
operating services. The same owner and token go through all slots. -/
theorem Supply.run_records {live : NU8Capacity.World → Prop} {h : Handle} {lock : LockModel h} {bp : Parallel.Plan}
    {token : Token bp} {mode check keys observe log limits native trace full residual s}
    (io : Supply live lock token mode check keys observe log limits native trace full s) (hs : live s)
    {requests : List (Request bp)}
    (built : bp.shielded.zipIdx.mapM (requestLocalAction bp limits keys.isSome) = .ok requests)
    (admission : NU8ParallelWire.admitFrom limits.requestBytes Request.packet requests = true)
    (room : (lock.state s).owner.issued.size + ((requests.filterMap (·.group)).map h.auditAttempts).sum ≤ h.cap)
    (quota : ∀ g ∈ requests.filterMap (·.group), g.members.length ≤ h.groupQuota) :
    At (runLocalAction h token limits native trace full residual (saplingGate keys bp log) check observe) s
      (fun result z => live z ∧ ∃ rows, result = .ok rows ∧ BatchShieldedSource (some check) mode bp rows ∧
        BatchWireUse lock (some check) mode token rows z ∧
        ((∀ r ∈ requests, r.packet = none) → ∀ source, RecordSchedule keys check bp 0 bp.shielded source →
          (rows.map batchRecordBytes).sum ≤ (source.map evidenceRecordBytes).sum +
            h.scheduleRecordNeed mode (lock.state s).owner.issued.size (requests.filterMap (·.group)))) := by
  simp only [runLocalAction,Option.isSome_map,built,admission,↓reduceIte]
  refine (run_slots io built (by intro k j atJob; simpa only [Nat.zero_add] using atJob)
    hs io.ready (by rwa [cost_sum]) (fun r seen g group => quota g (List.mem_filterMap.mpr ⟨r,seen,group⟩))
    0 #[] #[] (by simpa only [Nat.zero_add] using io.nativeSlots.funded requests built)).weaken ?_
  intro result z ⟨hz,_,_,rows,eq,source,used,priced⟩
  exact ⟨hz,rows,eq,source.source,(fun g a cert here => used (.localAggregate g a cert) here),priced⟩

theorem Supply.run {live : NU8Capacity.World → Prop} {h : Handle} {lock : LockModel h} {bp : Parallel.Plan}
    {token : Token bp} {mode check keys observe log limits native trace full residual s}
    (io : Supply live lock token mode check keys observe log limits native trace full s) (hs : live s)
    {requests : List (Request bp)}
    (built : bp.shielded.zipIdx.mapM (requestLocalAction bp limits keys.isSome) = .ok requests)
    (admission : NU8ParallelWire.admitFrom limits.requestBytes Request.packet requests = true)
    (room : (lock.state s).owner.issued.size + ((requests.filterMap (·.group)).map h.auditAttempts).sum ≤ h.cap)
    (quota : ∀ g ∈ requests.filterMap (·.group), g.members.length ≤ h.groupQuota) :
    At (runLocalAction h token limits native trace full residual (saplingGate keys bp log) check observe) s
      (fun result z => live z ∧ ∃ rows, result = .ok rows ∧ BatchShieldedSource (some check) mode bp rows ∧
        BatchWireUse lock (some check) mode token rows z) :=
  (io.run_records hs built admission room quota).weaken
    (fun _ _ ⟨alive,rows,eq,source,owner,_⟩ => ⟨alive,rows,eq,source,owner⟩)

end Zcash.Runtime.NU8LocalBatch
