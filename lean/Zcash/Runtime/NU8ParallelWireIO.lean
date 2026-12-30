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

/-- Byte-level contract of a line-independent provider. A subprocess can
fail after producing earlier lines. Its unsuccessful exit discards them all.
It cannot inspect the response parser, plan reducer or authorizer. Contended
timeouts, cross-request state and a changed process policy need not satisfy
this relation. -/
inductive Emits (capacity : Nat) : Nat → List String → List Packet → Packet → Prop where
  | done : Emits capacity used acc [] (.ok (String.join acc.reverse))
  | abort : Emits capacity used acc (.error e :: tail) (.error e)
  | overflow (over : used + s.utf8ByteSize > capacity) :
      Emits capacity used acc (.ok s :: tail) (.error "limit")
  | send (room : used + s.utf8ByteSize ≤ capacity)
      (more : Emits capacity (used + s.utf8ByteSize) (s :: acc) tail packet) :
      Emits capacity used acc (.ok s :: tail) packet

theorem Emits.bytes (h : Emits cap n acc xs o) : o = stream cap n acc xs := by
  induction h with
  | done | abort => rfl
  | overflow over => simp [stream,over]
  | send room _ ih => simpa only [stream,Nat.not_lt_of_ge room,↓reduceIte] using ih

structure Transport (k : Limits) (exe : String) (packet : Json → Packet) : Prop where
  one : ∀ q s r t, (process k exe (NU8Framing.line q)).toBaseIO s = ⟨r,t⟩ → r = .ok (packet q)
  combined : ∀ (qs : List Json), qs ≠ [] → ∀ s r t,
    process k exe (String.join (qs.map NU8Framing.line)) s = .ok r t →
    Emits k.outputBytes 0 [] (qs.map packet) r

def interpret (k : Limits) (p : MixedShielded.Plan) (packet : Json → Packet) :
    Except String (List MixedShielded.Evidence) := do
  let requests ← encode k p
  if !admit k.requestBytes 0 requests then throw "limit"
  evidence (frames requests (stream k.outputBytes 0 [] (requests.map packet))).result

private theorem packing (cap : Nat) (qs : List Json) (used : Nat) (acc : List String) :
    match NU8Framing.pack cap used acc qs with
    | .ready input => admit cap used qs = true ∧ input = String.join (acc.reverse ++ qs.map NU8Framing.line)
    | .refused _ => admit cap used qs = false := by
  induction qs generalizing used acc with
  | nil => simp [NU8Framing.pack,admit]
  | cons q qs ih =>
    cases h : NU8Framing.debit cap used (NU8Framing.line q).utf8ByteSize with
    | none => simp [NU8Framing.pack,admit,h]
    | some n => simpa [NU8Framing.pack,admit,h] using ih n (NU8Framing.line q :: acc)

private def originalPacket (k : Limits) (qs : List Json) (packet : Json → Packet) :=
  if !admit k.requestBytes 0 qs then Except.error "limit"
  else stream k.outputBytes 0 [] (qs.map packet)

private theorem whole {k exe packet s qs r t} (law : Transport k exe packet)
    (ran : exchange k exe qs s = .ok r t) : r = originalPacket k qs packet := by
  cases qs with
  | nil => cases ran; simp [originalPacket,admit,stream]
  | cons q qs =>
    have hp := packing k.requestBytes (q::qs) 0 []
    unfold exchange at ran
    cases h : NU8Framing.pack k.requestBytes 0 [] (q::qs) with
    | refused n =>
      rw [h] at hp
      simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,h] at ran
      cases ran
      simp [originalPacket,hp]
    | ready input =>
      rw [h] at hp
      obtain ⟨yes,rfl⟩ := hp
      simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,h,List.reverse_nil,List.nil_append] at ran
      exact (law.combined (q::qs) (by simp) _ _ _ ran).bytes.trans (by simp [originalPacket,yes])

private theorem reference_frames {k exe packet s qs r t log} (law : Transport k exe packet)
    (ran : collectWithTrace k exe qs log s = .ok r t) :
    r = (frames qs (originalPacket k qs packet)).result := by
  change EST.bind (exchange k exe qs) _ s = _ at ran
  cases h : exchange k exe qs s with
  | error => simp [EST.bind,h] at ran
  | ok raw w =>
    simp only [EST.bind,h] at ran
    rw [← whole law h]
    revert ran
    suffices Returns _ w (fun x => x = (frames qs raw).result) from this r t
    split
    · exact ret rfl
    · exact bindIO (fun _ _ => ret rfl)

/-- Interpret the actual whole-inventory serial call, including representation
refusal and transport, framing, echo and evidence failures. -/
theorem reference {k exe packet s p r t log} (law : Transport k exe packet)
    (ran : runWithTrace k exe p log s = .ok r t) : r.map Prod.fst = interpret k p packet := by
  unfold runWithTrace at ran
  cases h : encode k p with
  | error e => rw [h] at ran; cases ran; simp [interpret,h,bind,Except.bind,Except.map]
  | ok qs =>
    rw [h] at ran
    change EST.bind (collectWithTrace k exe qs log) _ s = _ at ran
    cases g : collectWithTrace k exe qs log s with
    | error => simp [EST.bind,g] at ran
    | ok replies w =>
      have eq := reference_frames law g
      simp only [EST.bind,g] at ran
      have final : r.map Prod.fst = evidence replies := by
        cases e : evidence replies with
        | error => rw [e] at ran; cases ran; rfl
        | ok es =>
          rw [e] at ran
          apply (show Returns (do return .ok (es,← log.get) : IO (Except String _)) w
            (fun v => v.map Prod.fst = .ok es) from bindIO (fun _ _ => ret rfl)) r t ran
      rw [final,eq]
      simp only [interpret,h,bind,Except.bind,originalPacket]
      split <;> rfl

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

private theorem process_cap {k exe input s r t} (ran : process k exe input s = .ok r t) :
    r.toOption.elim 0 String.utf8ByteSize ≤ k.outputBytes := by
  unfold process at ran
  revert ran
  apply (show Returns _ s (fun v : Packet => v.toOption.elim 0 String.utf8ByteSize ≤ k.outputBytes) from ?_) r t
  apply bindIO
  intro x w
  cases x with
  | error => exact ret (Nat.zero_le _)
  | ok response =>
    simp only
    split
    · exact ret (Nat.zero_le _)
    split
    · exact ret (Nat.zero_le _)
    · exact ret (Nat.le_of_not_gt (by assumption))

private theorem bound {k exe packet} (law : Transport k exe packet) (q : Json) (s : NU8CostIO.World) :
    (entry q (packet q)).responseBytes ≤ k.outputBytes := by
  cases h : process k exe (NU8Framing.line q) s with
  | error e w => cases law.one q s (.error e) w (by simp [EIO.toBaseIO,h])
  | ok r w =>
    have good := law.one q s (.ok r) w (by simp [EIO.toBaseIO,h])
    cases good
    exact process_cap h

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
      by_cases over : used + value.utf8ByteSize > k.outputBytes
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

/-- Raw slots and logical output are produced together. A failed preflight
executes no shielded task; a failed packet still belongs to the store. -/
def Entered (pool : Pool) (k : Limits) (exe : String) (p : MixedShielded.Plan)
    (packet : Json → Packet) (rows : List (Entry Packet)) : Prop :=
  match encode k p with
  | .error _ => rows = []
  | .ok qs => if admit k.requestBytes 0 qs then
      ∃ out, Completed pool "shielded" ((MixedShielded.jobs p).zip qs) (fetch k exe) k.outputBytes
        (fun j => entry j.2 (packet j.2)) out rows
    else rows = []

theorem response_bound {pool k exe p packet rows} (law : Transport k exe packet)
    (s : NU8CostIO.World) (dispatched : Entered pool k exe p packet rows) :
    (measure rows).output ≤ (MixedShielded.jobs p).length * k.outputBytes := by
  unfold Entered at dispatched
  split at dispatched
  · subst rows; exact Nat.zero_le _
  split at dispatched
  case isFalse => subst rows; exact Nat.zero_le _
  obtain ⟨out,h⟩ := dispatched
  have size := h.physical.1
  rw [List.length_zip] at size
  have total := Nat.le_trans size (Nat.min_le_left ..)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ total)
  have cap : ∀ x ∈ rows, x.responseBytes ≤ k.outputBytes := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (h.prefixOf.subset hx)
    exact bound law j.2 s
  clear h size total
  induction rows with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [NU8ParallelResults.measure,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm x.responseBytes]
    exact Nat.add_le_add (ih (fun r hr => cap _ (List.mem_cons_of_mem _ hr))) (cap x (by simp))

theorem thenIO {x : IO α} {next : α → IO β} {s out t}
    (ran : (x >>= next) s = .ok out t) : ∃ v w, x s = .ok v w ∧ next v w = .ok out t := by
  change EST.bind x next s = _ at ran
  cases h : x s with
  | error => simp [EST.bind,h] at ran
  | ok v w => exact ⟨v,w,rfl,by simpa only [EST.bind,h] using ran⟩

set_option maxHeartbeats 800000 in
theorem scheduled {pool : Pool} {k exe packet s p r t log} (handles : Handles)
    (positive : 0 < pool.plan.owner.limits.workers) (law : Transport k exe packet)
    (ran : shielded pool k exe p log s = .ok r t) :
    r.map Prod.fst = interpret k p packet ∧ ∃ rows, Entered pool k exe p packet rows := by
  unfold shielded at ran
  change EST.bind (pool.mark _) _ s = _ at ran
  cases start : pool.mark "transparent-checked" s with
  | error => simp [EST.bind,start] at ran
  | ok _ w =>
    simp only [EST.bind,start] at ran
    unfold interpret Entered
    cases h : encode k p with
    | error e => rw [h] at ran; cases ran; exact ⟨rfl,[],rfl⟩
    | ok qs =>
      simp only [h,bind,Except.bind] at ran ⊢
      cases fits : admit k.requestBytes 0 qs with
      | false => simp only [fits] at ran; cases ran; exact ⟨rfl,[],rfl⟩
      | true =>
        simp only [fits,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ran ⊢
        obtain ⟨_,u,_,ran⟩ := thenIO ran
        obtain ⟨out,v,loop,ran⟩ := thenIO ran
        obtain ⟨rows,done⟩ := from_dispatch handles positive loop (leaf law)
        refine ⟨?_,rows,out,done⟩
        obtain ⟨_,w,_,ran⟩ := thenIO ran
        rw [done.serial_prefix] at ran
        have bytes := joined_bytes k packet ((MixedShielded.jobs p).zip qs) 0 []
        have snd : ((MixedShielded.jobs p).zip qs).map Prod.snd = qs := by
          simp [List.map_snd_zip,same_length h]
        have all := congrArg (List.map packet) snd
        simp only [List.map_map,Function.comp_def] at all
        rw [all] at bytes
        simp only [bytes] at ran
        obtain ⟨_,_,_,ran⟩ := thenIO ran
        cases ran
        cases evidence (frames qs (stream k.outputBytes 0 [] (qs.map packet))).result <;> rfl

private def responseBytes (r : Except IO.Error (Entry Packet)) :=
  r.toOption.elim 0 (·.responseBytes)

/-- The physical replies of a residual wave, including a joined speculative
tail, are bounded by its actual request inventory and per-process cap.
A worker exception contributes no returned packet. -/
theorem issued_response_bound {pool family jobs k exe out rows}
    (issued : Produced pool family jobs (fetch k exe) k.outputBytes out rows) :
    (rows.map fun r => r.toOption.elim 0 (·.responseBytes)).sum ≤ jobs.length * k.outputBytes := by
  change (rows.map responseBytes).sum ≤ jobs.length * k.outputBytes
  have cap : ∀ r ∈ rows, responseBytes r ≤ k.outputBytes := by
    intro r member
    cases r with
    | error => exact Nat.zero_le _
    | ok row =>
      obtain ⟨i,atSlot⟩ := List.mem_iff_getElem?.mp member
      obtain ⟨job,_,entered⟩ := issued.slot i (.ok row) atSlot
      obtain ⟨_,_,ran⟩ := emitted_world entered
      unfold fetch at ran
      obtain ⟨_,_,packet,done⟩ := thenIO ran
      cases done
      exact process_cap packet
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ issued.size)
  clear issued
  induction rows with
  | nil => exact Nat.zero_le _
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (responseBytes r)]
    exact Nat.add_le_add (ih (fun a h => cap a (List.mem_cons_of_mem _ h))) (cap r (by simp))

private def sends (slots : List NU8LocalSapling.Slot) : List Send :=
  slots.filterMap fun s => s.packet.map fun q => (s.job,q)

/-- The native dispatch in the selected local collector is built from its
own preflight, not the ordinary all-pool wire encoding. -/
@[no_expose] def localRequests (session : Nat) (p : MixedShielded.Plan) (k : Limits) : Except Failure (List Send) :=
  (NU8LocalSapling.schedule session p k).map sends

private def slotOf (session : Nat) (p : MixedShielded.Plan) (k : Limits)
    (source : MixedShielded.Job × Nat) : Except Failure NU8LocalSapling.Slot := do
  let (job,i) := source
  if job.pool == .sapling then return ⟨job,i,none⟩
  let q ← (NU8RedJubjub.request session p k i job).mapError NU8LocalSapling.wireFailure
  return ⟨job,i,some q⟩

/-- Only non-Sapling occurrences are sent to the native authorization
provider, in source order and with their *unfiltered* job indexes. -/
theorem localRequests_exact (session : Nat) (p : MixedShielded.Plan) (k : Limits) :
    localRequests session p k =
      ((MixedShielded.jobs p).zipIdx.filter fun source => !(source.1.pool == .sapling)).mapM
        (fun source => ((NU8RedJubjub.request session p k source.2 source.1).mapError
          NU8LocalSapling.wireFailure).map (source.1, ·)) := by
  unfold localRequests NU8LocalSapling.schedule
  change ((MixedShielded.jobs p).zipIdx.mapM (slotOf session p k)).map sends = _
  generalize (MixedShielded.jobs p).zipIdx = source
  induction source with
  | nil => rfl
  | cons ji tail ih =>
    obtain ⟨job,i⟩ := ji
    cases sapling : (job.pool == .sapling) with
    | true =>
      simp only [List.mapM_cons,List.filter_cons,slotOf,sapling,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,pure,Except.pure,bind,Except.bind]
      rw [← ih]
      cases tail.mapM (slotOf session p k) <;> rfl
    | false =>
      simp only [List.mapM_cons,List.filter_cons,slotOf,sapling,Bool.not_false,
        Bool.false_eq_true,↓reduceIte]
      rw [← ih]
      cases NU8RedJubjub.request session p k i job with
      | error e => simp only [Except.mapError,bind,Except.bind,Except.map]
      | ok q =>
        simp only [Except.mapError,pure,Except.pure,bind,Except.bind,Except.map]
        cases tail.mapM (slotOf session p k) <;> rfl

/-- Preflight refuses without issuing, or the actual pool wave joins before
any source-ordered local authorization can be consumed. The raw store
includes speculative replies, even if a later local check refuses. -/
def LocalIssued (pool : Pool) (session : Nat) (k : Limits) (native : String)
    (p : MixedShielded.Plan) (out : Except Failure (List MixedShielded.Evidence × List Json)) : Prop :=
  match localRequests session p k with
  | .error e => out = .error e
  | .ok jobs =>
    if admit k.requestBytes 0 (jobs.map Prod.snd) then
      ∃ s t packets waves final,
        NU8ParallelDispatch.Executed (driver pool "shielded" site (fetch k native) k.outputBytes)
          (pool.plan.owner.limits.workers - 1) 0 jobs {} s waves final t ∧
        NU8ParallelDispatch.Summary (driver pool "shielded" site (fetch k native) k.outputBytes)
          pool.plan.owner.limits.workers 0 jobs {} waves final
          (fun job r => Emitted (fetch k native) job r.reply) ∧
        Produced pool "shielded" jobs (fetch k native) k.outputBytes packets
          (waves.flatten.map fun e => e.reply.reply) ∧
        (∀ e, packets = .error e → out = .error (.operational "parallel shielded"))
    else out = .error (NU8LocalSapling.wireFailure "limit")

theorem local_scheduled {pool session observe keys localTrace k native p log s out t}
    (handles : Handles) (positive : 0 < pool.plan.owner.limits.workers)
    (ran : NU8LocalSapling.run session (some pool) observe keys localTrace k native p log s = .ok out t) :
    LocalIssued pool session k native p out := by
  unfold NU8LocalSapling.run NU8LocalSapling.runSelected at ran
  simp only [Option.isSome_some, Option.map_none, Option.getD_none] at ran
  unfold LocalIssued localRequests
  cases built : NU8LocalSapling.schedule session p k with
  | error e => rw [built] at ran; cases ran; rfl
  | ok slots =>
    rw [built] at ran
    obtain ⟨_,_,accepted,ran⟩ := thenIO ran
    cases accepted
    simp only [Except.map]
    cases fits : admit k.requestBytes 0 ((sends slots).map Prod.snd) with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      simp only [sends] at fits
      simp only [fits,Bool.false_eq_true,↓reduceIte] at ran
      exact (EST.Out.ok.inj ran).1.symm
    | true =>
      simp only [↓reduceIte]
      simp only [sends] at fits
      simp only [fits,↓reduceIte] at ran
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      obtain ⟨_,start,_,ran⟩ := thenIO ran
      obtain ⟨packets,handoff,issued,ran⟩ := thenIO ran
      obtain ⟨waves,final,execution,summary,produced⟩ := run_with_ledger handles positive issued
      refine ⟨start,handoff,packets,waves,final,execution,summary,produced,?_⟩
      intro e failed
      subst packets
      obtain ⟨_,_,_,ran⟩ := thenIO ran
      exact (EST.Out.ok.inj ran).1.symm

end Zcash.Runtime.NU8ParallelWireIO
