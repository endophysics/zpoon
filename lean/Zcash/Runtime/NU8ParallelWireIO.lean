module

import all Init.System.ST
import all Init.System.IO
import all Zcash.Runtime.NU8LocalSapling
import all Zcash.Runtime.NU8MixedShieldedWire
import all Zcash.Runtime.NU8ParallelWire
import all Zcash.Runtime.NU8DriverReplies
public import Zcash.Runtime.NU8LocalSapling
public import Zcash.Runtime.NU8ParallelResults
public import Zcash.Runtime.NU8DriverReplies

@[expose] public section
namespace Zcash.Runtime.NU8ParallelWireIO
open Lean Zcash.Experimental.NU8 Acceptance NU8ParallelPool NU8ParallelResults
open NU8ParallelWire NU8MixedShieldedWire
open NU8DriverReplies (Returns ret bindIO)

def framed (k : Limits) (p : MixedShielded.Plan) (packet : Json → Packet) :
    Except String (List Json) :=
  match encode k p with
  | .error e => .error e
  | .ok requests =>
    if admit k.requestBytes 0 requests then
      (framesParts requests (stream k.outputBytes 0 [] (requests.map packet))).result
    else .error "limit"

def interpret (k : Limits) (p : MixedShielded.Plan) (packet : Json → Packet) :
    Except String (List MixedShielded.Evidence) :=
  evidence (framed k p packet)

/-- A line-independent provider emits the same framed inventory when its
records are received through the serial spool as when run separately. This
is a contract on wire envelopes, including refusals, never on decoded
authorization results, work, or execution success. -/
structure Transport (k : Limits) (exe : String) (packet : Json → Packet) : Prop where
  one : ∀ q s r t, (process k exe (NU8Framing.line q)).toBaseIO s = ⟨r,t⟩ → r = .ok (packet q)
  combined : ∀ p trace s r t,
    collectChecked k exe (MixedShielded.jobs p) (requestFor k p) Except.ok trace
      (fun _ => pure ()) s = .ok r t →
    (r.mapError (frameStatus ∘ Refusal.detail)).bind id = (framed k p packet).mapError frameStatus
  replay : ∀ pool dir p sends launch replies after trace readAt r done,
    shieldedSends k p = .ok sends →
    dispatch dir pool k exe sends launch = .ok (.ok replies) after →
    readSpool k sends replies trace Except.ok readAt = .ok r done →
    (r.mapError (frameStatus ∘ Refusal.detail)).bind id = (framed k p packet).mapError frameStatus

/-- The spool collector runs the inline decoder, while the equivalence
argument uses only the proof-view inventory of associated packets. -/
theorem reference {k exe packet s p r t log} (law : Transport k exe packet)
    (ran : runWithTrace k exe p log s = .ok r t) : r.map Prod.fst = interpret k p packet := by
  unfold runWithTrace at ran
  rw [collectChecked_map] at ran
  change EST.bind (EST.bind (collectChecked k exe (MixedShielded.jobs p) (requestFor k p) Except.ok log
    (fun _ => pure ())) _) _ s = _ at ran
  cases h : collectChecked k exe (MixedShielded.jobs p) (requestFor k p) Except.ok log
      (fun _ => pure ()) s with
  | error => simp [EST.bind,h] at ran
  | ok raw w =>
    have sections := collectChecked_identity h
    have same := law.combined p log s raw w h
    simp only [EST.bind,EST.pure,h] at ran
    rcases sections with ⟨reason,rfl⟩ | ⟨packets,rfl,count⟩
    · change Except.error (frameStatus reason.detail) = _ at same
      cases ran
      simp only [interpret,evidence,bind,Except.bind,← same,Except.map]
    · change Except.ok packets = _ at same
      have received : framed k p packet = .ok packets := by
        cases h : framed k p packet <;> simp_all [Except.mapError]
      cases decoded : packets.mapM decodeEvidence with
      | error e =>
        simp only [mapDecoded,Except.map,Except.bind,decoded] at ran
        cases ran
        simp [interpret,evidence,received,decoded,Except.mapError,bind,Except.bind,Except.map]
      | ok es =>
        simp only [mapDecoded,Except.map,Except.bind,decoded] at ran
        have out : r.map Prod.fst = .ok es := by
          exact (show Returns (do return .ok (es,← log.get) : IO (Except String _)) w
            (fun v => v.map Prod.fst = .ok es) from bindIO (fun _ _ => ret rfl)) r t ran
        rw [out]
        simp [interpret,evidence,received,decoded,Except.mapError,bind,Except.bind,Except.map]

private theorem leaf {k exe packet} (law : Transport k exe packet) :
    Authentic (fetch k exe) (fun j => entry j.2 (packet j.2)) := by
  intro j s r t ran
  cases h : process k exe (NU8Framing.line j.2) s with
  | error e w => cases law.one j.2 s (.error e) w (by simp [EIO.toBaseIO,h])
  | ok raw w =>
    have good := law.one j.2 s (.ok raw) w (by simp [EIO.toBaseIO,h])
    have fx : fetch k exe j s = .ok (entry j.2 raw) w := by
      change EST.bind (process k exe (NU8Framing.line j.2)) _ s = _
      simp only [EST.bind,h]; rfl
    simp only [EIO.toBaseIO,fx] at ran
    cases ran; cases good; rfl

private theorem bound {k exe packet} (law : Transport k exe packet) (q : Json) (s : NU8CostIO.World) :
    (entry q (packet q)).responseBytes ≤ processCapacity k (NU8Framing.line q) := by
  cases h : process k exe (NU8Framing.line q) s with
  | error e w => cases law.one q s (.error e) w (by simp [EIO.toBaseIO,h])
  | ok r w =>
    have good := law.one q s (.ok r) w (by simp [EIO.toBaseIO,h])
    cases good
    exact process_bound h

private theorem joined_bytes (k : Limits) (packet : Json → Packet) (xs : List Send) (used : Nat)
    (acc : List String) :
    stream k.outputBytes used acc (serial k.outputBytes used (xs.map fun j => entry j.2 (packet j.2))) =
      stream k.outputBytes used acc (xs.map fun j => packet j.2) := by
  induction xs generalizing used acc with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.map_cons,serial]
    cases h : packet j.2 with
    | error => rfl
    | ok value =>
      by_cases over : k.outputBytes ≠ 0 ∧ used + value.utf8ByteSize > k.outputBytes
      · simp [entry,stream,over,Except.toOption,Option.elim]
      · simpa [entry,stream,over,Except.toOption,Option.elim,Except.isOk,Except.toBool]
          using ih (used + value.utf8ByteSize) (value::acc)

private theorem same_length {k p qs} (h : encode k p = .ok qs) : (MixedShielded.jobs p).length = qs.length := by
  unfold encode at h
  generalize MixedShielded.jobs p = js at h ⊢
  induction js generalizing qs with
  | nil => cases h; rfl
  | cons j js ih =>
    cases e : requestJob k p.prepared j with
    | error => simp [e,Except.mapError,bind,Except.bind] at h
    | ok q =>
      cases m : js.mapM (requestJob k p.prepared) with
      | error => simp [e,m,Except.mapError,bind,Except.bind] at h
      | ok rest =>
        simp [e,m,Except.mapError,bind,Except.bind,pure,Except.pure] at h
        subst qs
        exact congrArg Nat.succ (ih (by simp [m,Except.mapError]))

def SpoolRefusal (pool : Pool) (k : Limits) (exe : String) (p : MixedShielded.Plan)
    (trace : IO.Ref (List Json)) (out : Except String (List MixedShielded.Evidence × List Json)) : Prop :=
  (∃ sends s e t, shieldedSends k p = .ok sends ∧
    IO.FS.withTempDir (m := IO) (shieldedIn pool k exe sends trace) s = .error e t ∧ out = .error "limit") ∨
  (∃ sends dir s e t, shieldedSends k p = .ok sends ∧
    dispatch dir pool k exe sends s = .ok (.error e) t ∧ out = .error "operational")

/-- Availability at the owned spool boundaries. The native process still
returns any success, timeout, malformed-frame or primitive-refusal packet;
only failures of allocation, file operations or task machinery are
excluded by this operational contract. -/
structure SpoolAvailable (pool : Pool) (k : Limits) (exe : String) (p : MixedShielded.Plan)
    (trace : IO.Ref (List Json)) : Prop where
  scope : ∀ sends s e t, shieldedSends k p = .ok sends →
    IO.FS.withTempDir (m := IO) (shieldedIn pool k exe sends trace) s ≠ .error e t
  tasks : ∀ sends dir s e t, shieldedSends k p = .ok sends →
    dispatch dir pool k exe sends s ≠ .ok (.error e) t

/-- The selected source, actual launched tasks and all sealed spills share
one ordered ledger. The empty branch is the observation of a refusal before
a joined ledger is available. -/
def Entered (pool : Pool) (k : Limits) (exe : String) (p : MixedShielded.Plan)
    (_packet : Json → Packet) (rows : List (Entry DiskPacket)) : Prop :=
  (rows = [] ∧ ((∃ e, shieldedSends k p = .error e) ∨
    (∃ sends, shieldedSends k p = .ok sends ∧ admitFrom k.requestBytes (some ∘ LazySend.packet) sends = false) ∨
    ∃ trace out, SpoolRefusal pool k exe p trace out)) ∨
  ∃ dir sends out raw, shieldedSends k p = .ok sends ∧
    Produced pool "shielded" sends.zipIdx (store dir k exe) k.outputBytes out raw ∧
    rows = raw.filterMap Except.toOption

def planReplyBound (k : Limits) (p : MixedShielded.Plan) : Nat :=
  match shieldedSends k p with
  | .error _ => 0
  | .ok sends => spoolNeed k sends

theorem response_bound {pool k exe p packet rows}
    (dispatched : Entered pool k exe p packet rows) :
    (measure rows).output ≤ planReplyBound k p := by
  rcases dispatched with ⟨rfl,_⟩ | ⟨dir,sends,out,raw,preflight,actual,rfl⟩
  · exact Nat.zero_le _
  rw [planReplyBound,preflight]
  refine Nat.le_trans ?_ (dispatch_extent actual)
  have same : ∀ (i : Nat) (row : Except IO.Error (Entry DiskPacket)), raw[i]? = some row →
      row.toOption.elim 0 (·.responseBytes) = row.toOption.elim 0 (·.retainedBytes) := by
    intro i r h
    cases r with
    | error => rfl
    | ok row =>
      obtain ⟨_,_,executed⟩ := actual.slot i _ h
      obtain ⟨_,_,ran⟩ := emitted_world executed
      exact (stored_extent ran).2.1.symm
  clear actual
  induction raw with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    have tail := ih (fun i r atSlot => same (i+1) r atSlot)
    cases r with
    | error => simpa only [NU8ParallelResults.measure,List.filterMap_cons,Except.toOption,Option.elim,
        List.map_cons,List.sum_cons,Nat.zero_add] using tail
    | ok row =>
      have width : row.responseBytes = row.retainedBytes := same 0 (.ok row) rfl
      simpa only [NU8ParallelResults.measure,List.filterMap_cons,Except.toOption,Option.elim,List.map_cons,List.sum_cons,width]
        using Nat.add_le_add_left tail row.retainedBytes

theorem thenIO {x : IO α} {next : α → IO β} {s out t}
    (ran : (x >>= next) s = .ok out t) : ∃ v w, x s = .ok v w ∧ next v w = .ok out t := by
  change EST.bind x next s = _ at ran
  cases h : x s with
  | error => simp [EST.bind,h] at ran
  | ok v w => exact ⟨v,w,rfl,by simpa only [EST.bind,h] using ran⟩

private theorem sends_encode (k : Limits) (p : MixedShielded.Plan) :
    (shieldedSends k p).map (List.map LazySend.packet) = encode k p := by
  unfold shieldedSends encode
  generalize MixedShielded.jobs p = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases staged : prepareJob k p.prepared j with
    | error e =>
      by_cases supported : e = "unsupported" <;>
        simp [List.mapM_cons,requestJob,staged,bind,Except.bind,Except.mapError,Except.map,supported]
    | ok f =>
      cases r : js.mapM (fun j =>
        ((prepareJob k p.prepared j).map (j,·)).mapError (fun e => if e == "unsupported" then e else "provider")) <;>
        cases req : js.mapM (requestJob k p.prepared) <;>
        simp_all [List.mapM_cons,requestJob,Except.mapError,bind,Except.bind,Except.map,pure,Except.pure,
          LazySend.packet]

private theorem admit_sends (cap : Nat) (jobs : List LazySend) :
    admitFrom cap (some ∘ LazySend.packet) jobs = admit cap 0 (jobs.map LazySend.packet) := by
  rw [admitFrom_eq]
  congr 1
  induction jobs <;> simp_all

private theorem decode_result {k exe packet p sends replies dir pool launch after trace w t r}
    (law : Transport k exe packet) (built : shieldedSends k p = .ok sends)
    (issued : dispatch dir pool k exe sends launch = .ok (.ok replies) after)
    (ran : (do
      match ← readSpool k sends replies trace decodeEvidence with
      | .error reason => return .error (frameStatus reason.detail)
      | .ok (.error e) => return .error (decodeStatus e)
      | .ok (.ok rows) => return .ok (rows,← trace.get) :
      IO (Except String (List MixedShielded.Evidence × List Json))) w = .ok r t) :
    r.map Prod.fst = interpret k p packet := by
  rw [readSpool_map] at ran
  change EST.bind (EST.bind (readSpool k sends replies trace Except.ok) _) _ w = _ at ran
  cases read : readSpool k sends replies trace Except.ok w with
  | error => simp [EST.bind,read] at ran
  | ok raw u =>
    obtain ⟨reason,rfl⟩ | ⟨packets,rfl,_,_⟩ := readSpool_identity read
    · have eq := law.replay pool dir p sends launch replies after trace w _ u built issued read
      change Except.error (frameStatus reason.detail) = _ at eq
      simp only [EST.bind,EST.pure,read,mapDecoded,Except.map] at ran
      cases ran
      simp only [interpret,evidence,bind,Except.bind,← eq,Except.map]
    · have eq := law.replay pool dir p sends launch replies after trace w _ u built issued read
      change Except.ok packets = _ at eq
      have received : framed k p packet = .ok packets := by
        cases h : framed k p packet <;> simp_all [Except.mapError]
      simp only [EST.bind,EST.pure,read,mapDecoded,Except.map,Except.bind] at ran
      cases decoded : packets.mapM decodeEvidence with
      | error e =>
        simp only [decoded] at ran
        cases ran
        simp [interpret,evidence,received,decoded,Except.mapError,Except.map,bind,Except.bind]
      | ok es =>
        simp only [decoded] at ran
        have out : r.map Prod.fst = .ok es := by
          exact (show Returns (do return .ok (es,← trace.get) : IO (Except String _)) u
            (fun v => v.map Prod.fst = .ok es) from bindIO (fun _ _ => ret rfl)) r t ran
        rw [out]
        simp [interpret,evidence,received,decoded,Except.mapError,Except.map,bind,Except.bind]

/-- Comparison is conditional on successful spool availability. An owned
spool or task failure is reported separately, not silently equated with a
provider verdict, and successful waves retain their actual physical ledger. -/
theorem scheduled {pool : Pool} {k exe packet s p r t log} (handles : Handles)
    (positive : 0 < pool.plan.owner.limits.workers) (law : Transport k exe packet)
    (ran : shielded pool k exe p log s = .ok r t) :
    (r.map Prod.fst = interpret k p packet ∨ SpoolRefusal pool k exe p log r) ∧
      ∃ rows, Entered pool k exe p packet rows := by
  unfold shielded at ran
  obtain ⟨_,_,_,ran⟩ := thenIO ran
  cases built : shieldedSends k p with
  | error e =>
    simp only [built] at ran
    cases ran
    have native := sends_encode k p
    rw [built] at native
    have malformed : e = "provider" ∨ e = "unsupported" := by
      have enc : encode k p = .error e := native.symm
      unfold encode at enc
      cases src : (MixedShielded.jobs p).mapM (requestJob k p.prepared) with
      | error f =>
        by_cases kind : f == "unsupported"
        · simp [src,Except.mapError,kind] at enc
          exact .inr enc.symm
        · simp [src,Except.mapError,kind] at enc
          exact .inl enc.symm
      | ok => simp [src,Except.mapError] at enc
    refine ⟨.inl ?_,[],.inl ⟨rfl,.inl ⟨e,built⟩⟩⟩
    rcases malformed with rfl | rfl <;>
      simp [interpret,framed,evidence,← native,Except.mapError,Except.map,bind,Except.bind,frameStatus]
  | ok sends =>
    simp only [built] at ran
    cases admitted : admitFrom k.requestBytes (some ∘ LazySend.packet) sends with
    | false =>
      simp only [admitted,Bool.false_eq_true,↓reduceIte] at ran
      cases ran
      have enc := sends_encode k p
      rw [built] at enc
      have fit : admit k.requestBytes 0 (sends.map LazySend.packet) = false :=
        (admit_sends k.requestBytes sends).symm.trans admitted
      refine ⟨.inl ?_,[],.inl ⟨rfl,.inr (.inl ⟨sends,built,admitted⟩)⟩⟩
      simp [interpret,framed,evidence,← enc,Except.map,Except.mapError,bind,Except.bind,fit,frameStatus]
    | true =>
      simp only [admitted,↓reduceIte] at ran
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      rcases withSpool_reached ran with ⟨e,before,failed,out⟩ | ⟨dir,start,_,_,ran⟩
      · have refusal : SpoolRefusal pool k exe p log r := .inl ⟨sends,_,e,before,built,failed,out⟩
        exact ⟨.inr refusal,[],.inl ⟨rfl,.inr (.inr ⟨log,r,refusal⟩)⟩⟩
      unfold shieldedIn at ran
      obtain ⟨output,after,issued,ran⟩ := thenIO ran
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      obtain ⟨waves,_,_,_,got⟩ := run_with_ledger handles positive issued
      refine ⟨?_,_,.inr ⟨dir,sends,output,_,built,got,rfl⟩⟩
      cases output with
      | error e => cases ran; exact .inr (.inr ⟨sends,dir,start,e,after,built,issued,rfl⟩)
      | ok replies => exact .inl (decode_result law built issued ran)

theorem scheduled_available {pool : Pool} {k exe packet s p r t log} (handles : Handles)
    (positive : 0 < pool.plan.owner.limits.workers) (law : Transport k exe packet)
    (available : SpoolAvailable pool k exe p log)
    (ran : shielded pool k exe p log s = .ok r t) :
    r.map Prod.fst = interpret k p packet ∧ ∃ rows, Entered pool k exe p packet rows := by
  obtain ⟨h,rows⟩ := scheduled handles positive law ran
  refine ⟨?_,rows⟩
  rcases h with eq | refusal
  · exact eq
  · rcases refusal with ⟨sends,s,e,t,built,no,_⟩ | ⟨sends,dir,s,e,t,built,no,_⟩
    · exact (available.scope sends s e t built no).elim
    · exact (available.tasks sends dir s e t built no).elim

def responseBytes (r : Except IO.Error (Entry Packet)) :=
  r.toOption.elim 0 (·.responseBytes)

private theorem sum_slots {xs ys : List Nat}
    (assoc : ∀ (i x : Nat), xs[i]? = some x → ∃ y, ys[i]? = some y ∧ x ≤ y) : xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨y,atHead,le⟩ := assoc 0 x rfl
    cases ys with
    | nil => cases atHead
    | cons h ys =>
      cases atHead
      exact Nat.add_le_add le (ih (fun i z hit => assoc (i+1) z hit))

/-- The physical replies of a residual wave, including a joined speculative
tail, are bounded by the extents of the very occurrences issued. -/
theorem issued_response_bound {pool family jobs k exe out rows}
    (issued : Produced pool family jobs (fetch k exe) k.outputBytes out rows) :
    (rows.map responseBytes).sum ≤ (jobs.map fun j => processCapacity k (NU8Framing.line j.2)).sum := by
  apply sum_slots
  intro i bytes atSlot
  rw [List.getElem?_map] at atSlot
  cases h : rows[i]? with
  | none => simp [h] at atSlot
  | some r =>
    simp only [h,Option.map_some,Option.some.injEq] at atSlot
    subst bytes
    obtain ⟨job,original,entered⟩ := issued.slot i r h
    refine ⟨processCapacity k (NU8Framing.line job.2),by simp [original],?_⟩
    cases r with
    | error => exact Nat.zero_le _
    | ok row =>
      obtain ⟨_,_,ran⟩ := emitted_world entered
      unfold fetch at ran
      obtain ⟨_,_,packet,done⟩ := thenIO ran
      cases done
      exact process_bound packet

private def sends (slots : List NU8LocalSapling.Slot) : List LazySend :=
  slots.filterMap fun s => s.emit.map fun emit => (s.job,emit)

/-- The native dispatch in the selected local collector is built from its
own preflight, not the ordinary all-pool wire encoding. -/
@[no_expose] def localRequests (session : Nat) (p : MixedShielded.Plan) (k : Limits) : Except Failure (List LazySend) :=
  (NU8LocalSapling.schedule session p k).map sends

/-- Only non-Sapling occurrences are sent to the native authorization
provider, in source order and with their *unfiltered* job indexes. -/
theorem localRequests_exact (session : Nat) (p : MixedShielded.Plan) (k : Limits) :
    localRequests session p k =
      ((MixedShielded.jobs p).zipIdx.filter fun source => !(source.1.pool == .sapling)).mapM
        (fun source => ((NU8RedJubjub.prepareRequest session p k source.2 source.1).mapError
          NU8LocalSapling.wireFailure).map (source.1, ·)) := by
  unfold localRequests NU8LocalSapling.schedule
  generalize (MixedShielded.jobs p).zipIdx = source
  induction source with
  | nil => rfl
  | cons ji tail ih =>
    obtain ⟨job,i⟩ := ji
    cases sapling : (job.pool == .sapling) with
    | true =>
      simp only [List.mapM_cons,List.filter_cons,NU8LocalSapling.makeSlot,sapling,Bool.not_true,
        Bool.false_eq_true,Bool.and_self,↓reduceIte,pure,Except.pure,bind,Except.bind]
      rw [← ih]
      cases tail.mapM (NU8LocalSapling.makeSlot session p k true (fun _ => false)) <;> rfl
    | false =>
      simp only [List.mapM_cons,List.filter_cons,NU8LocalSapling.makeSlot,sapling,Bool.not_false,
        Bool.false_eq_true,Bool.and_false,Bool.or_self,↓reduceIte]
      rw [← ih]
      cases NU8RedJubjub.prepareRequest session p k i job with
      | error e => simp only [Except.mapError,bind,Except.bind,Except.map]
      | ok q =>
        simp only [Except.mapError,pure,Except.pure,bind,Except.bind,Except.map]
        cases tail.mapM (NU8LocalSapling.makeSlot session p k true (fun _ => false)) <;> rfl

/-- Preflight refuses without issuing, or the actual pool wave joins before
a source-ordered local authorization can be consumed. Storage refusal stays
operational and cannot make a partial response authorize. -/
def LocalIssued (pool : Pool) (session : Nat) (k : Limits) (native : String)
    (p : MixedShielded.Plan) (out : Except Failure (List MixedShielded.Evidence × List Json)) : Prop :=
  out = .error (requestQuota k.requestBytes) ∨ out = .error spoolFailure ∨
    match localRequests session p k with
    | .error e => out = .error e
    | .ok jobs =>
      ∃ dir packets raw,
        Produced pool "shielded" jobs.zipIdx (store dir k native) k.outputBytes packets raw ∧
        (∀ e, packets = .error e → out = .error spoolFailure)

theorem local_scheduled {pool session observe keys localTrace k native p log s out t}
    (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (ran : NU8LocalSapling.run session (some pool) observe keys localTrace k native p log s = .ok out t) :
    LocalIssued pool session k native p out := by
  unfold NU8LocalSapling.run NU8LocalSapling.runSelected at ran
  simp only [Option.isSome_some,Option.map_none,Option.getD_none] at ran
  unfold LocalIssued localRequests
  cases built : NU8LocalSapling.schedule session p k with
  | error e => rw [built] at ran; cases ran; exact .inr (.inr rfl)
  | ok slots =>
    simp only [built,withAdmittedRequests] at ran
    cases fit : admitFrom k.requestBytes NU8LocalSapling.Slot.packet slots with
    | false =>
      simp only [fit,Bool.false_eq_true,↓reduceIte] at ran
      cases ran
      exact .inl rfl
    | true =>
      simp only [fit,↓reduceIte,withShieldedSpool] at ran
      rcases withSpool_returned ran with stopped | ⟨dir,start,_,_,ran⟩
      · exact .inr (.inl stopped)
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      obtain ⟨output,_,issued,ran⟩ := thenIO ran
      obtain ⟨waves,_,_,_,produced⟩ := run_with_ledger handles positive issued
      refine .inr (.inr ⟨dir,output,_,produced,?_⟩)
      intro e same
      subst output
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      exact (EST.Out.ok.inj ran).1.symm

end Zcash.Runtime.NU8ParallelWireIO
