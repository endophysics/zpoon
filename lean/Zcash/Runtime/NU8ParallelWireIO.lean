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
    Except String (List Json) := do
  let requests ← encode k p
  if !admit k.requestBytes 0 requests then throw "limit"
  (framesParts requests (stream k.outputBytes 0 [] (requests.map packet))).result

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

/-- Every independently owned process can retain at most its source-sized
reply record. Include the drained speculative rows in the observed sum. -/
def planReplyBound (k : Limits) (p : MixedShielded.Plan) : Nat :=
  match encode k p with
  | .error _ => 0
  | .ok qs => (qs.map fun q => processCapacity k (NU8Framing.line q)).sum

theorem response_bound {pool k exe p packet rows} (law : Transport k exe packet)
    (s : NU8CostIO.World) (dispatched : Entered pool k exe p packet rows) :
    (measure rows).output ≤ planReplyBound k p := by
  cases encoded : encode k p <;> simp only [Entered,planReplyBound,encoded] at dispatched ⊢
  · subst rows; exact Nat.zero_le _
  rename_i qs
  split at dispatched
  case isFalse => subst rows; exact Nat.zero_le _
  obtain ⟨out,h⟩ := dispatched
  let sends := (MixedShielded.jobs p).zip qs
  obtain ⟨tail,parts⟩ := h.prefixOf
  have within : (measure rows).output ≤ (sends.map fun j => (entry j.2 (packet j.2)).responseBytes).sum := by
    have parts' : rows ++ tail = sends.map fun j => entry j.2 (packet j.2) := parts
    have eq := congrArg (fun es : List (Entry Packet) => (es.map (·.responseBytes)).sum) parts'
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def] at eq
    rw [← eq]
    exact Nat.le_add_right _ _
  have each : ∀ xs : List Send, (xs.map fun j => (entry j.2 (packet j.2)).responseBytes).sum ≤
      (xs.map fun j => processCapacity k (NU8Framing.line j.2)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons j xs ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (bound law j.2 s) ih
  have ordered : sends.map Prod.snd = qs := by simp [sends,List.map_snd_zip,same_length encoded]
  have sum := congrArg (fun qs : List Json => (qs.map fun q => processCapacity k (NU8Framing.line q)).sum) ordered
  have le := within.trans (each sends)
  simp only [List.map_map,Function.comp_def] at sum
  exact sum ▸ le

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
    unfold interpret framed Entered
    cases h : encode k p with
    | error e =>
      rw [h] at ran
      cases ran
      have mode : e = "provider" ∨ e = "unsupported" := by
        unfold encode at h
        cases src : (MixedShielded.jobs p).mapM (requestJob k p.prepared) with
        | error f =>
          by_cases kind : f == "unsupported"
          · simp [src,Except.mapError,kind] at h
            exact .inr h.symm
          · simp [src,Except.mapError,kind] at h
            exact .inl h.symm
        | ok => simp [src,Except.mapError] at h
      rcases mode with rfl | rfl <;> exact ⟨rfl,[],rfl⟩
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
        cases evidence (framesParts qs (stream k.outputBytes 0 [] (qs.map packet))).result <;> rfl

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
