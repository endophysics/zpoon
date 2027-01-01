module

import all Init.System.IO
import all Init.System.ST
import all Zcash.Runtime.NU8AttemptCapacity
import all Zcash.Runtime.NU8LegacyWork
import all Zcash.Runtime.NU8PQWork
import all Zcash.Runtime.V7PQDriver
import all Zcash.Runtime.NU8ParallelSerial
import all Zcash.Runtime.NU8ParallelScriptIO
import all Zcash.Runtime.NU8ParallelVM
import all Zcash.Runtime.NU8ParallelPool
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.NU8Acceptance
public import Zcash.Runtime.NU8AttemptCapacity
public import Zcash.Runtime.NU8AttemptCapacityBatch
import all Zcash.Runtime.NU8AttemptCapacityBatch
public import Zcash.Runtime.NU8LegacyWork
public import Zcash.Runtime.NU8PolicyProviders
public import Zcash.Runtime.NU8ParallelScriptIO
public import Zcash.Runtime.NU8ParallelScriptOwnership
public import Zcash.Runtime.NU8OldScript
public import Zcash.Runtime.NU8ScriptSourceCapacity
public import Zcash.Experimental.NU8.Resources.ScriptCoordinates
public import Zcash.Experimental.NU8.Resources.PQFrames
public import Zcash.Runtime.V7PQDriver
public import Zcash.Experimental.NU8.Acceptance.AuthorizationProgress
public import Zcash.Experimental.NU8.Acceptance.Ready

public section
namespace Zcash.Runtime.NU8ScriptSupply

open Lean Zcash.Experimental.NU8 Acceptance Authorization AuthorizationProgress
open Zcash.Pools.Transparent.Script Zcash.Runtime.Historical
open NU8Capacity
open NU8AttemptCapacity (Action Setup ScriptsAt collectorId collectorOrigin)

private def bytes (j : Json) := (NU8Compact.render j).utf8ByteSize

def oldNeed (old : OldScript.Transcript) : Nat :=
  (old.records.map fun r => bytes (NU8OldScript.observation r.events)).sum

/-- The extra caller quota is checked at the actual read, after the scope
write. Zero selects the source-derived size. -/
def Quota (a : Setup) (p : NU8Acceptance.Providers) (session : Nat)
    (c : Economics.Candidate) (plan : MixedShielded.Plan) (r : Answers)
    (entry : World) (coins : Report.Document) : Prop :=
  ∀ pool cap s, ScriptsAt a p session c plan entry pool coins cap s → cap = 0 ∨ oldNeed r.old ≤ cap

structure Supplied (live : World → Prop) (a : Setup) (p : NU8Acceptance.Providers)
    (check : Action) (session : Nat) (c : Economics.Candidate) (plan : MixedShielded.Plan)
    (r : Answers) (entry : World) (coins : Report.Document) where
  scripts : NU8Transparent.Collected
  scriptRows : scripts.answers = r.scripts ∧ scripts.old = r.old
  scriptDelivery : ∀ pool cap s, ScriptsAt a p session c plan entry pool coins cap s → live s →
    At (a.scripts p check session pool (collectorId session c) (collectorOrigin session c) c cap)
      s (fun out t => out = .ok scripts ∧ live t)
  scriptReadback : Transparent.scriptCheck p.scripts.legacy.script r.scripts r.old = true

/-- Supply only the actual primitive suspensions of the original job, in
event order. A local `attempt` does not demand any provider availability. -/
def ScriptReplies (live : World → Prop) (call : Nat → VM.Event → IO VM.Event) :
    Nat → List VM.Event → Prop
  | _, [] => True
  | i, .attempt _ :: tail => ScriptReplies live call (i+1) tail
  | i, (.hash site alg input output) :: tail =>
    Service live (call i (.hash site alg input .empty)) (.hash site alg input output) ∧
      ScriptReplies live call (i+1) tail
  | i, (.verify trial digest valid) :: tail =>
    Service live (call i (.verify trial .empty false)) (.verify trial digest valid) ∧
      ScriptReplies live call (i+1) tail

/-- Each Script event admits only its canonical pending request: replay
candidates are local and verification sends the selected source digest. -/
def PendingFits (context : Json) : VM.Event → Prop
  | .attempt _ => True
  | .hash site alg input _ => ScriptBackend.EventFits context (.hash site alg input .empty)
  | .verify trial digest _ => ScriptBackend.EventFits context (.verify trial digest false)

def EventsFit (context : Nat → Json) (events : List VM.Event) : Prop :=
  ∀ i e, events[i]? = some e → PendingFits (context i) e

def PrimitiveTurn (live : World → Prop) (call : Nat → VM.Event → IO VM.Event)
    (context : Nat → Json) (i : Nat) : VM.Event → Prop
  | .attempt _ => True
  | .hash site alg input output => PendingFits (context i) (.hash site alg input output) →
      Service live (call i (.hash site alg input .empty)) (.hash site alg input output)
  | .verify trial digest valid => PendingFits (context i) (.verify trial digest valid) →
      Service live (call i (.verify trial .empty false)) (.verify trial digest valid)

/-- An owned event needs only its pure primitive meaning. A residual event
needs physical delivery of the canonically associated reply with its
numeric/Boolean meaning. Neither is a successful `Backend.call` premise. -/
def FramedPrimitive (live : World → Prop) (b : ScriptBackend.Backend) (context : Json) : VM.Event → Prop
  | .attempt _ => True
  | .hash site alg input output =>
    let pending := VM.Event.hash site alg input .empty
    if b.script.hash.isSome then b.script.answer pending = some (.hash site alg input output)
    else ScriptBackend.FrameFits [ScriptBackend.eventWire context pending] →
      ∀ s, live s → ∃ t result,
        ScriptBackend.nativeEventExchange b context pending s = .ok #[result] t ∧
        ScriptBackend.decodeResult alg.width result = .ok output ∧ live t
  | .verify trial digest valid =>
    let pending := VM.Event.verify trial digest false
    if b.script.verify.isSome then b.script.answer pending = some (.verify trial digest valid)
    else ScriptBackend.FrameFits [ScriptBackend.eventWire context pending] →
      Service live (ScriptBackend.nativeEventExchange b context pending) #[Lean.Json.bool valid]

private theorem FramedPrimitive.hash_service {live b context site alg input output}
    (primitive : FramedPrimitive live b context (.hash site alg input output))
    (fit : PendingFits context (.hash site alg input output)) :
    Service live (NU8ScriptBackend.call b context (.hash site alg input .empty)) (.hash site alg input output) := by
  intro s hs
  cases owned : b.script.hash.isSome
  · simp only [FramedPrimitive,owned,Bool.false_eq_true,↓reduceIte] at primitive
    obtain ⟨t,result,ran,decoded,live⟩ := primitive (ScriptBackend.event_fits_frames fit) s hs
    exact ⟨_,t,by simpa only [NU8ScriptBackend.call,owned,Bool.false_eq_true,↓reduceIte] using
      ScriptBackend.call_hash_complete fit ran decoded,rfl,live⟩
  · simp only [FramedPrimitive,owned,↓reduceIte] at primitive
    exact ⟨_,s,by simpa only [NU8ScriptBackend.call,owned,↓reduceIte] using
      ScriptBackend.ownedFor_complete fit primitive s,rfl,hs⟩

private theorem FramedPrimitive.verify_service {live b context trial digest valid}
    (primitive : FramedPrimitive live b context (.verify trial digest valid))
    (fit : PendingFits context (.verify trial digest valid)) :
    Service live (NU8ScriptBackend.call b context (.verify trial digest false)) (.verify trial digest valid) := by
  intro s hs
  cases owned : b.script.verify.isSome
  · simp only [FramedPrimitive,owned,Bool.false_eq_true,↓reduceIte] at primitive
    obtain ⟨_,t,ran,rfl,live⟩ := primitive (ScriptBackend.event_fits_frames fit) s hs
    exact ⟨_,t,by simpa only [NU8ScriptBackend.call,owned,Bool.false_eq_true,↓reduceIte] using
      ScriptBackend.call_verify_complete fit ran,rfl,live⟩
  · simp only [FramedPrimitive,owned,↓reduceIte] at primitive
    exact ⟨_,s,by simpa only [NU8ScriptBackend.call,owned,↓reduceIte] using
      ScriptBackend.ownedFor_complete fit primitive s,rfl,hs⟩

private theorem script_replies {live call context start events}
    (turn : ∀ i e, events[i]? = some e → PrimitiveTurn live call context (start+i) e)
    (fits : ∀ i e, events[i]? = some e → PendingFits (context (start+i)) e) :
    ScriptReplies live call start events := by
  induction events generalizing start with
  | nil => trivial
  | cons event rest ih =>
    have head := turn 0 event rfl
    have room := fits 0 event rfl
    have tail := ih (start := start+1)
      (fun i e atEvent => by
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using turn (i+1) e atEvent)
      (fun i e atEvent => by
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using fits (i+1) e atEvent)
    cases event with
    | attempt => exact tail
    | hash => exact ⟨head room,tail⟩
    | verify => exact ⟨head room,tail⟩

/-- Only source coordinates enter the context. Event fields are bounded
separately by the actual source VM derivation. -/
structure Contexts (id : String) (origin : Json) (prepared : Policy.Prepared) (r : Answers) : Prop where
  legacy : ∀ row ∈ r.scripts.legacy.records, ∀ i, i < 2 ^ 64 →
    ScriptBackend.ContextFits (V7LegacyProbe.eventContext id prepared.request.parameters.job row.input i)
  old : ∀ jobs, OldScript.plan prepared = .ok jobs → ∀ j ∈ jobs, ∀ i, i < 2 ^ 64 →
    ScriptBackend.ContextFits (NU8OldScript.eventContext origin prepared.request.parameters.job j i)

theorem reached_contexts {m q x plan build r c} (source : Admitted m q x plan build r)
    (demand : Demanded q x c) {session : Nat} (sessionWidth : session < 2 ^ 64) (jobWidth : q.input.job < 2 ^ 64) :
    Contexts (collectorId session c) (collectorOrigin session c) c.prepared r := by
  have job : c.prepared.request.parameters.job = q.input.job := by rw [demand.prepared]; rfl
  have jobAt : c.prepared.request.parameters.job < 2 ^ 64 := job.symm ▸ jobWidth
  have id := NU8ScriptSourceCapacity.collector_id_width sessionWidth jobWidth
  have origin := NU8ScriptSourceCapacity.origin_width c.prepared.block.headerId c.prepared.block.fingerprint
    sessionWidth jobWidth
  constructor
  · intro row member i ordinal
    have inJobs := List.mem_map_of_mem (f := Legacy.Record.input) member
    rw [source.obligations.modern.legacyOrder] at inJobs
    have ⟨tx,input⟩ := Resources.ScriptCoordinates.legacy_planned source.toPreparedSource
      source.obligations.resources inJobs
    exact NU8ScriptSourceCapacity.legacy_context row.input i
      (by simpa only [collectorId,demand.original] using id) jobAt tx input ordinal
  · intro jobs planned j member i ordinal
    rw [demand.prepared] at planned
    have ⟨tx,input⟩ := Resources.ScriptCoordinates.old_planned source.toPreparedSource
      source.obligations.resources planned member
    exact NU8ScriptSourceCapacity.old_context j i
      (by simpa only [collectorOrigin,demand.original] using origin) jobAt tx input ordinal

private theorem legacy_frames {id origin prepared r row}
    (ctx : Contexts id origin prepared r) (mem : row ∈ r.scripts.legacy.records)
    (source : Legacy.Execution row (.ok ())) :
    EventsFit (V7LegacyProbe.eventContext id prepared.request.parameters.job row.input) row.events := by
  intro i e atEvent
  have ordinal := Resources.ScriptCoordinates.event_ordinal source.1 atEvent
  have member := List.mem_of_getElem? atEvent
  cases e with
  | attempt => trivial
  | hash =>
    exact NU8ScriptSourceCapacity.hash_fits (ctx.legacy row mem i ordinal) source.1 member
  | verify trial digest accepted =>
    have same := source.2 trial digest accepted member
    rw [same]
    exact NU8ScriptSourceCapacity.verify_fits (ctx.legacy row mem i ordinal) source.1 member row.input.message.property

private theorem old_frames {id origin prepared r jobs j row prim}
    (ctx : Contexts id origin prepared r) (planned : OldScript.plan prepared = .ok jobs)
    (job : j ∈ jobs) (source : OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash prim j row) :
    EventsFit (NU8OldScript.eventContext origin prepared.request.parameters.job j) row.events := by
  intro i e atEvent
  have run := source.2.2.1
  have ordinal := Resources.ScriptCoordinates.event_ordinal run atEvent
  have member := List.mem_of_getElem? atEvent
  cases e with
  | attempt => trivial
  | hash => exact NU8ScriptSourceCapacity.hash_fits (ctx.old jobs planned j job i ordinal) run member
  | verify =>
    obtain ⟨_,_,_,_,_,_,_,width⟩ := run.verify_shape member
    exact NU8ScriptSourceCapacity.verify_fits (ctx.old jobs planned j job i ordinal) run member width

/-- An operation supplies one associated provider payload, not a result of
the PQ driver. In local Bonsai mode the verification result is pure. -/
def PQReply (live : World → Prop) (backend : V7PQ.Backend) (id : String)
    (header : PQ.Header) : PQ.VM.Event → Prop
  | .hash site double input output =>
    if backend.mode.localHash then (V7PQ.localDigest double input).val = output
    else ∃ bound value, V7PQ.binding id header site = .ok bound ∧
      Zcash.Runtime.WireV7.Transport.decodeHex value = .ok output ∧
      Service live (V7PQ.exchange backend (V7PQ.hashRequest bound double input) "output").run (.ok value)
  | .verify site key signature accepted =>
    match backend.mode with
    | .native =>
      ∃ bound, V7PQ.binding id header site = .ok bound ∧
        Service live (V7PQ.exchange backend (V7PQ.verifyRequest bound header key signature) "accepted").run
          (.ok (.bool accepted))
    | .localBonsai _ =>
      ∃ bound, V7PQ.binding id header site = .ok bound ∧
        PQ.Bonsai.verify PQ.Bonsai.concrete key header.input.message.val header.ctx signature = accepted
    | .local _ =>
      PQ.Bonsai.verify PQ.Bonsai.concrete key header.input.message.val header.ctx signature = accepted

/-- Supply actual reached primitive replies on the source traces, before
the selected local drivers, retention, readback and guard. -/
structure Turns (live : World → Prop) (b : NU8PolicyProviders.Backends) (id : String) (origin : Json)
    (prepared : Policy.Prepared) (r : Answers) where
  modern : ModernInputs prepared b.pq.identity r.scripts
  primitives : VM.Primitives
  historical : OldSource Zcash.Primitives.Blake2b256.Model.hash primitives prepared r.old
  association : NU8LegacyWork.Associated b.legacy
  clearFailure : ∀ s, live s → At b.legacy.takeFailure s (fun _ t => live t)
  legacyTurn : ∀ row ∈ r.scripts.legacy.records, ∀ i e, row.events[i]? = some e →
    FramedPrimitive live b.legacy (V7LegacyProbe.eventContext id prepared.request.parameters.job row.input i) e
  pqTurn : ∀ row ∈ r.scripts.pq.records, ∀ call ∈ row.calls,
    Resources.PQFrames.Fields call → PQReply live b.pq id call.header call.event
  oldTurn : ∀ jobs, OldScript.plan prepared = .ok jobs → ∀ j ∈ jobs, ∀ row ∈ r.old.records,
    OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash primitives j row →
    ∀ i e, row.events[i]? = some e →
      FramedPrimitive live b.legacy (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e

private theorem script_drive {live call plan events result} (path : VM.Runs plan events result)
    (prior : Array VM.Event) (service : ScriptReplies live call prior.size events) :
    Service live (ScriptTrace.drive call plan prior) (prior.toList ++ events,result) := by
  induction path generalizing prior with
  | done =>
    intro s hs
    exact At.pure ⟨by simp,hs⟩
  | attempt _ ih =>
    intro s hs
    rw [ScriptTrace.drive]
    simpa only [Array.toList_push,List.append_assoc,List.singleton_append] using
      ih (prior.push _) (by simpa only [Array.size_push,ScriptReplies] using service) s hs
  | hash _ _ ih =>
    intro s hs
    rw [ScriptTrace.drive]
    apply (service.1 s hs).bind
    rintro _ u ⟨rfl,hu⟩
    simpa only [Array.toList_push,List.append_assoc,List.singleton_append] using
      ih (prior.push _) (by simpa only [Array.size_push] using service.2) u hu
  | verify _ _ ih =>
    intro s hs
    rw [ScriptTrace.drive]
    apply (service.1 s hs).bind
    rintro _ u ⟨rfl,hu⟩
    simpa only [Array.toList_push,List.append_assoc,List.singleton_append] using
      ih (prior.push _) (by simpa only [Array.size_push] using service.2) u hu

private def pushObservation (state : Array Json × Nat) (j : Json) : Array Json × Nat :=
  let next := state.2 + bytes j
  (NU8Framing.observe state.2 next state.1 j,next)

private theorem fits_retain {cap used j} (fits : cap = 0 ∨ used + bytes j ≤ cap) :
    NU8Framing.retain cap used j = some (used + bytes j) := by
  rcases fits with rfl | fits
  · simp [NU8Framing.retain,NU8Framing.debit,bytes]
  · unfold NU8Framing.retain NU8Framing.debit
    exact ite_eq_right (fun h => (Nat.not_lt_of_ge fits) h.2)

def legacyObservation (r : Legacy.Record) := V7LegacyProbe.render r (.ok ())
def pqObservation (r : PQ.Record) := V7PQ.render r none
private def oldBytes (r : OldScript.Record) := bytes (NU8OldScript.observation r.events)

private theorem quota_exact {cap used : Nat} {rows : List Json} (initial : cap = 0 ∨ used ≤ cap) :
    NU8Framing.retained cap used rows =
      if cap = 0 ∨ used + NU8Framing.bytes 0 rows ≤ cap then
        some (used + NU8Framing.bytes 0 rows) else none := by
  induction rows generalizing used with
  | nil => simp [NU8Framing.retained,NU8Framing.bytes,initial]
  | cons row rest ih =>
    have size : NU8Framing.bytes 0 (row :: rest) = bytes row + NU8Framing.bytes 0 rest := by
      simp [bytes,NU8Framing.bytes]
    by_cases next : cap = 0 ∨ used + bytes row ≤ cap
    · simp only [NU8Framing.retained,fits_retain next,Option.bind_some,ih next,size,Nat.add_assoc]
    · have nonzero : cap ≠ 0 := fun h => next (.inl h)
      have over : cap < used + bytes row := Nat.lt_of_not_ge (fun h => next (.inr h))
      have allOver : ¬used + (bytes row + NU8Framing.bytes 0 rest) ≤ cap := by omega
      have debit : NU8Framing.retain cap used row = none := by
        unfold NU8Framing.retain NU8Framing.debit
        exact ite_eq_left ⟨nonzero,over⟩
      simp [NU8Framing.retained,debit,size,nonzero,allOver]

/-- At a positive caller quota the old transcript fits exactly when all
reached records fit; zero preserves the automatically sized route. -/
theorem oldQuota_exact (cap : Nat) (old : OldScript.Transcript) :
    NU8Framing.retained cap 0 (old.records.map fun r => NU8OldScript.observation r.events) =
      if cap = 0 ∨ oldNeed old ≤ cap then some (oldNeed old) else none := by
  have full : NU8Framing.bytes 0 (old.records.map fun r => NU8OldScript.observation r.events) =
      oldNeed old := by simp [NU8Framing.bytes,oldNeed,bytes,List.map_map,Function.comp_def]
  rw [quota_exact (.inr (Nat.zero_le _)),full,Nat.zero_add]

private theorem legacy_loop {live backend id job} (rows : List Legacy.Record)
    (turn : ∀ row ∈ rows, Service live (ScriptTrace.drive (NU8LegacyWork.legacyCall backend id job row.input)
      (Legacy.program row.input)) (row.events,.ok ())) (records : Array Legacy.Record)
    (diag : Array Json × Nat) (s : World) (hs : live s) :
    ∃ t, NU8LegacyWork.legacyExec backend id job (rows.map Legacy.Record.input) records diag.1 diag.2 none s =
      .ok (some ⟨records.toList ++ rows,(rows.foldl (fun st r => pushObservation st (legacyObservation r)) diag).1,none⟩) t ∧ live t := by
  induction rows generalizing records diag s with
  | nil => exact ⟨s,by simp [NU8LegacyWork.legacyExec],hs⟩
  | cons row rest ih =>
    obtain ⟨input,events⟩ := row
    obtain ⟨_,u,returned,rfl,hu⟩ := turn ⟨input,events⟩ (by simp) s hs
    obtain ⟨t,reached,ht⟩ := ih (fun row mem => turn row (List.mem_cons_of_mem _ mem))
      (records.push ⟨input,events⟩) (pushObservation diag (legacyObservation ⟨input,events⟩)) u hu
    refine ⟨t,?_,ht⟩
    simp only [List.map_cons,NU8LegacyWork.legacyExec,returned]
    rw [fits_retain (Or.inl (rfl : V7LegacyProbe.maxBytes = 0))]
    simpa only [pushObservation,legacyObservation,Array.toList_push,List.append_assoc,List.singleton_append,
      List.foldl_cons] using reached

private theorem driver_bind {x : ExceptT ε IO α} {f : α → ExceptT ε IO β} {s t : World} {value : α}
    (ran : x.run s = .ok (.ok value) t) : (x >>= f).run s = (f value).run t := by
  change EST.bind x.run (ExceptT.bindCont f) s = _
  simp only [EST.bind,ran]
  rfl

private theorem pq_drive {live backend id header plan events result} (path : PQ.VM.Runs plan events result)
    (build : header.session.build = backend.identity)
    (replies : ∀ event ∈ events, PQReply live backend id header event) (prior : Array PQ.Receipt) :
    Service live (V7PQ.drive backend id header plan prior).run
      (.ok (prior.toList ++ events.map (V7PQ.receipt header),result)) := by
  induction path generalizing prior with
  | done =>
    intro s hs
    rw [V7PQ.drive]
    simp only [build,beq_self_eq_true,↓reduceIte,List.map_nil,List.append_nil]
    exact ⟨_,s,rfl,rfl,hs⟩
  | @hash next tail result site double input output width _ ih =>
    intro s hs
    have supplied := replies _ List.mem_cons_self
    have turn : Service live (V7PQ.hashEffect backend id header site double input).run (.ok output) := by
      intro w hw
      cases mode : backend.mode.localHash with
      | false =>
        simp only [PQReply, mode, Bool.false_eq_true, ↓reduceIte] at supplied
        obtain ⟨bound,value,boundAt,valueAt,available⟩ := supplied
        obtain ⟨_,u,read,rfl,hu⟩ := available w hw
        refine ⟨_,u,?_,rfl,hu⟩
        simp only [V7PQ.hashEffect,mode,Bool.false_eq_true,↓reduceIte,boundAt,driver_bind read,valueAt,
          width,beq_self_eq_true]
        rfl
      | true =>
        simp only [PQReply,mode,↓reduceIte] at supplied
        refine ⟨_,w,?_,rfl,hw⟩
        simp only [V7PQ.hashEffect,mode,↓reduceIte,supplied]
        rfl
    obtain ⟨_,u,read,rfl,hu⟩ := turn s hs
    obtain ⟨a,t,done,eq,ht⟩ := ih (fun event mem => replies event (List.mem_cons_of_mem _ mem))
      (prior.push (V7PQ.receipt header (.hash site double input output))) u hu
    refine ⟨a,t,?_,by simpa only [Array.toList_push,List.map_cons,List.append_assoc,List.singleton_append] using eq,ht⟩
    rw [V7PQ.drive]
    simp only [build,beq_self_eq_true,↓reduceIte,driver_bind read]
    exact done
  | @verify next tail result site key signature accepted _ ih =>
    intro s hs
    have supplied := replies _ List.mem_cons_self
    have turn : Service live (V7PQ.verifyEffect backend id header site key signature).run (.ok accepted) := by
      intro w hw
      cases mode : backend.mode with
      | native =>
        simp only [PQReply,mode] at supplied
        obtain ⟨bound,boundAt,available⟩ := supplied
        obtain ⟨_,u,read,rfl,hu⟩ := available w hw
        refine ⟨_,u,?_,rfl,hu⟩
        simp only [V7PQ.verifyEffect,mode,boundAt,driver_bind read]
        rfl
      | localBonsai identity =>
        simp only [PQReply,mode] at supplied
        obtain ⟨bound,boundAt,acceptedAt⟩ := supplied
        refine ⟨_,w,?_,rfl,hw⟩
        simp only [V7PQ.verifyEffect,mode,boundAt,acceptedAt]
        rfl
      | «local» identity =>
        simp only [PQReply,mode] at supplied
        refine ⟨_,w,?_,rfl,hw⟩
        simp only [V7PQ.verifyEffect,mode,supplied]
        rfl
    obtain ⟨_,u,read,rfl,hu⟩ := turn s hs
    obtain ⟨a,t,done,eq,ht⟩ := ih (fun event mem => replies event (List.mem_cons_of_mem _ mem))
      (prior.push (V7PQ.receipt header (.verify site key signature accepted))) u hu
    refine ⟨a,t,?_,by simpa only [Array.toList_push,List.map_cons,List.append_assoc,List.singleton_append] using eq,ht⟩
    rw [V7PQ.drive]
    simp only [build,beq_self_eq_true,↓reduceIte,driver_bind read]
    exact done

private theorem pq_emit (row : PQ.Record) (count : Nat) (records : Array PQ.Record)
    (diag : Array Json × Nat) (s : World) :
    let next := pushObservation diag (pqObservation row)
    (NU8ParallelSerial.emit row.input (records,diag.1,diag.2,none) (row.body,row.calls,.ok count,none)).run s =
      .ok (.ok (.yield (records.push row,next.1,next.2,none))) s := by
  have keep : NU8Framing.retain V7PQ.maxBytes diag.2 (pqObservation row) =
      some (pushObservation diag (pqObservation row)).2 :=
    fits_retain (Or.inl (rfl : V7PQ.maxBytes = 0))
  rcases row with ⟨input,body,calls⟩
  unfold NU8ParallelSerial.emit
  change (match NU8Framing.retain V7PQ.maxBytes diag.2 (pqObservation ⟨input,body,calls⟩) with
    | some next => pure (.yield (records.push ⟨input,body,calls⟩,
        NU8Framing.observe diag.2 next diag.1 (pqObservation ⟨input,body,calls⟩),next,none))
    | none => throw "limit" >>= fun _ : Unit => pure (.yield (records,diag.1,diag.2,none)) :
    V7PQ.Driver (ForInStep NU8PQWork.State)).run s = _
  simp only [pushObservation] at keep ⊢
  rw [keep]
  rfl

private theorem pq_step {live backend id session} {row : PQ.Record}
    (source : PQRecordSource session row)
    (turn : ∀ opened count, PQ.VM.parse row.input.script row.input.commitment = .ok opened →
      PQ.VM.Runs (PQ.program row.input opened) row.events (.ok count) →
      Service live (NU8ParallelVM.drivePQ backend id session row.input opened) (.ok (row.calls,.ok count)))
    (records : Array PQ.Record) (diag : Array Json × Nat) (s : World) (hs : live s) :
    let next := pushObservation diag (pqObservation row)
    ∃ t, (NU8PQWork.step backend id session row.input (records,diag.1,diag.2,none)).run s =
      .ok (.ok (.yield (records.push row,next.1,next.2,none))) t ∧ live t := by
  obtain ⟨opened,count,parsed,body,_,run⟩ := source.execution_complete
  obtain ⟨_,t,reached,rfl,ht⟩ := turn opened count parsed run s hs
  refine ⟨t,?_,ht⟩
  have payload : (NU8ParallelSerial.payload backend id session row.input).run s =
      .ok (.ok (some opened.body.data,row.calls,.ok count,none)) t := by
    unfold NU8ParallelSerial.payload
    rw [parsed]
    change (V7PQ.drive backend id (PQ.header session row.input opened.body.data) (PQ.program row.input opened)
      >>= _).run s = _
    rw [driver_bind reached]
    rfl
  rw [NU8ParallelSerial.step_factor,NU8ParallelSerial.run_bind,payload]
  rw [← body]
  exact pq_emit row count records diag t

private theorem pq_loop {live backend id session} (rows : List PQ.Record)
    (source : ∀ row ∈ rows, PQRecordSource session row)
    (turn : ∀ row ∈ rows, ∀ opened count, PQ.VM.parse row.input.script row.input.commitment = .ok opened →
      PQ.VM.Runs (PQ.program row.input opened) row.events (.ok count) →
      Service live (NU8ParallelVM.drivePQ backend id session row.input opened) (.ok (row.calls,.ok count)))
    (records : Array PQ.Record) (diag : Array Json × Nat) (s : World) (hs : live s) :
    let final := rows.foldl (fun st r => pushObservation st (pqObservation r)) diag
    ∃ t, (NU8PQWork.iterate backend id session (rows.map PQ.Record.input) (records,diag.1,diag.2,none)).run s =
      .ok (.ok (records ++ rows.toArray,final.1,final.2,none)) t ∧ live t := by
  induction rows generalizing records diag s with
  | nil => exact ⟨s,by rfl,hs⟩
  | cons row rest ih =>
    obtain ⟨u,reached,hu⟩ := pq_step (source row (by simp)) (turn row (by simp)) records diag s hs
    obtain ⟨t,done,ht⟩ := ih (fun row mem => source row (List.mem_cons_of_mem _ mem))
      (fun row mem => turn row (List.mem_cons_of_mem _ mem)) (records.push row)
      (pushObservation diag (pqObservation row)) u hu
    refine ⟨t,?_,ht⟩
    have same : records.push row ++ rest.toArray = records ++ (row :: rest).toArray := by
      apply Array.toList_inj.mp
      simp
    simp only [List.map_cons,NU8PQWork.iterate,List.forIn_cons,driver_bind reached,← same,List.foldl_cons]
    exact done

private theorem old_loop {live backend identity p cap hash prim jobs rows}
    (covered : OldScript.Covered hash prim jobs rows)
    (turn : ∀ j ∈ jobs, ∀ row ∈ rows, OldScript.InputSource hash prim j row →
      Service live (ScriptTrace.drive (NU8LegacyWork.oldCall backend identity p.request.parameters.job j)
        (OldScript.program j)) (row.events,.ok ()))
    (records : List OldScript.Record) (used : Nat)
    (quota : cap = 0 ∨ used + (rows.map oldBytes).sum ≤ cap) (s : World) (hs : live s) :
    ∃ t, NU8LegacyWork.oldExec backend identity p cap jobs records used s =
      .ok (.ok ⟨Legacy.binding p.flight.context.profile p.request,records.reverse ++ rows⟩) t ∧ live t := by
  induction covered generalizing records used s with
  | nil => exact ⟨s,by simp [NU8LegacyWork.oldExec],hs⟩
  | @cons j row jobs rows source _ ih =>
    obtain ⟨_,u,reached,rfl,hu⟩ := turn j (by simp) row (by simp) source s hs
    have room : cap = 0 ∨ used + oldBytes row ≤ cap := quota.imp_right (by simp only [List.map_cons,List.sum_cons]; omega)
    have rest : cap = 0 ∨ (used + oldBytes row) + (rows.map oldBytes).sum ≤ cap :=
      quota.imp_right (by simp only [List.map_cons,List.sum_cons,Nat.add_assoc]; exact id)
    obtain ⟨t,done,ht⟩ := ih (fun j jmem row rmem =>
      turn j (List.mem_cons_of_mem _ jmem) row (List.mem_cons_of_mem _ rmem)) (row :: records)
      (used + oldBytes row) rest u hu
    obtain ⟨owner,input,_,_,_⟩ := source
    refine ⟨t,?_,ht⟩
    simp only [NU8LegacyWork.oldExec,reached]
    rw [fits_retain room]
    have same : (⟨j.occurrence,j.input,row.events⟩ : OldScript.Record) = row := by cases row; simp_all
    simpa only [same,oldBytes,List.reverse_cons,List.append_assoc,List.singleton_append] using done

private theorem entered {x : IO α} {f : α → IO β} {s out t}
    (ran : (x >>= f) s = .ok out t) : ∃ a w, x s = .ok a w ∧ f a w = .ok out t := by
  change EST.bind x f s = _ at ran
  cases h : x s with
  | error => simp [EST.bind,h] at ran
  | ok a w => exact ⟨a,w,rfl,by simpa only [EST.bind,h] using ran⟩

private theorem drive_guard {profile : Zcash.Validation.Historical.ScriptLocal.Profile}
    {call : Nat → VM.Event → IO VM.Event}
    (hash : ∀ n site alg input s reply t, call n (.hash site alg input .empty) s = .ok reply t →
      Legacy.scriptEventCheck profile reply = true)
    (verify : ∀ n trial s reply t, call n (.verify trial .empty false) s = .ok reply t →
      Legacy.scriptEventCheck profile reply = true)
    (plan : VM.Plan Unit) (prior : Array VM.Event) (good : prior.toList.all (Legacy.scriptEventCheck profile) = true)
    {s t events result} (ran : ScriptTrace.drive call plan prior s = .ok (events,result) t) :
    events.all (Legacy.scriptEventCheck profile) = true := by
  induction plan generalizing prior s with
  | done r =>
    rw [ScriptTrace.drive] at ran
    cases ran
    exact good
  | attempt candidate next ih =>
    rw [ScriptTrace.drive] at ran
    exact ih _ (by simp [good,Legacy.scriptEventCheck]) ran
  | hash site alg input next ih =>
    rw [ScriptTrace.drive] at ran
    obtain ⟨reply,u,issued,ran⟩ := entered ran
    have guard := hash _ _ _ _ _ _ _ issued
    cases reply with
    | hash _ _ _ output => exact ih output _ (by simp [good,guard]) ran
    | attempt | verify => cases ran
  | verify trial next ih =>
    rw [ScriptTrace.drive] at ran
    obtain ⟨reply,u,issued,ran⟩ := entered ran
    have guard := verify _ _ _ _ _ issued
    cases reply with
    | verify _ _ result => exact ih result _ (by simp [good,guard]) ran
    | attempt | hash => cases ran

private theorem covered_row {hash prim jobs rows} (covered : OldScript.Covered hash prim jobs rows)
    {r : OldScript.Record} (mem : r ∈ rows) : ∃ j ∈ jobs, OldScript.InputSource hash prim j r := by
  induction covered with
  | nil => simp at mem
  | @cons j row jobs rows source _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨j,List.mem_cons_self,source⟩
    · obtain ⟨j',job,input⟩ := ih later
      exact ⟨j',List.mem_cons_of_mem _ job,input⟩

private theorem covered_pair {hash prim jobs rows} (covered : OldScript.Covered hash prim jobs rows)
    {j : OldScript.Job} {r : OldScript.Record} (mem : (j,r) ∈ jobs.zip rows) :
    OldScript.InputSource hash prim j r := by
  induction covered with
  | nil => simp at mem
  | @cons first row jobs rows source _ ih =>
    rcases List.mem_cons.mp mem with equal | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
      exact source
    · exact ih later

variable {live : World → Prop} {b : NU8PolicyProviders.Backends} {id : String}
  {origin : Json} {prepared : Policy.Prepared} {r : Answers}

private theorem legacy_service {backend : ScriptBackend.Backend} {call}
    (ctx : Contexts id origin prepared r) (mem : row ∈ r.scripts.legacy.records)
    (source : Legacy.Execution row (.ok ()))
    (turn : ∀ i e, row.events[i]? = some e →
      FramedPrimitive live backend (V7LegacyProbe.eventContext id prepared.request.parameters.job row.input i) e)
    (lift : ∀ i pending reply, Service live
      (NU8LegacyWork.legacyCall backend id prepared.request.parameters.job row.input i pending) reply →
      Service live (call i pending) reply) :
    Service live (ScriptTrace.drive call (Legacy.program row.input)) (row.events,.ok ()) := by
  have path : VM.Runs (Legacy.program row.input) row.events (.ok ()) := (VM.execute_iff ..).mpr source.1
  have framed := legacy_frames ctx mem source
  have supplied := script_replies (start := 0)
    (call := call)
    (context := V7LegacyProbe.eventContext id prepared.request.parameters.job row.input)
    (events := row.events) (by
      intro i e atEvent
      have ordinal := Resources.ScriptCoordinates.event_ordinal source.1 atEvent
      have fit := ctx.legacy row mem i ordinal
      have member := List.mem_of_getElem? atEvent
      have primitive := turn i e atEvent
      simp only [Nat.zero_add]
      cases e with
      | attempt => trivial
      | hash =>
        obtain ⟨_,issued⟩ := NU8ScriptSourceCapacity.legacy_hash (backend := backend) source member fit
        exact fun room => lift i _ _ (by simpa only [issued] using primitive.hash_service room)
      | verify =>
        obtain ⟨_,same,issued⟩ := NU8ScriptSourceCapacity.legacy_verify (backend := backend) source member fit
        exact fun room => lift i _ _ (by simpa only [issued,← same] using primitive.verify_service room))
    (by simpa only [EventsFit,Nat.zero_add] using framed)
  simpa only [Array.toList_empty,List.nil_append] using script_drive path #[] supplied

private theorem old_service {backend : ScriptBackend.Backend} {call prim}
    (ctx : Contexts id origin prepared r) (planned : OldScript.plan prepared = .ok jobs) (job : j ∈ jobs)
    (source : OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash prim j row)
    (turn : ∀ i e, row.events[i]? = some e →
      FramedPrimitive live backend (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e)
    (lift : ∀ i pending reply, Service live
      (NU8LegacyWork.oldCall backend origin prepared.request.parameters.job j i pending) reply →
      Service live (call i pending) reply) :
    Service live (ScriptTrace.drive call (OldScript.program j)) (row.events,.ok ()) := by
  have path : VM.Runs (OldScript.program j) row.events (.ok ()) :=
    (VM.execute_iff ..).mpr (by simpa only [OldScript.Job.signing_bytes] using source.2.2.1)
  have framed := old_frames ctx planned job source
  have supplied := script_replies (start := 0)
    (call := call)
    (context := NU8OldScript.eventContext origin prepared.request.parameters.job j)
    (events := row.events) (by
      intro i e atEvent
      have ordinal := Resources.ScriptCoordinates.event_ordinal source.2.2.1 atEvent
      have fit := ctx.old jobs planned j job i ordinal
      have member := List.mem_of_getElem? atEvent
      have primitive := turn i e atEvent
      simp only [Nat.zero_add]
      cases e with
      | attempt => trivial
      | hash =>
        obtain ⟨_,issued⟩ := NU8ScriptSourceCapacity.old_hash (backend := backend) source member fit
        exact fun room => lift i _ _ (by simpa only [issued] using primitive.hash_service room)
      | verify =>
        have wire := (OldScript.planRows_sound planned).wire j job
        obtain ⟨_,issued⟩ := NU8ScriptSourceCapacity.old_verify (backend := backend) wire source member fit
        exact fun room => lift i _ _ (by simpa only [issued] using primitive.verify_service room))
    (by simpa only [EventsFit,Nat.zero_add] using framed)
  simpa only [Array.toList_empty,List.nil_append] using script_drive path #[] supplied

private theorem Turns.legacyService (h : Turns live b id origin prepared r)
    (ctx : Contexts id origin prepared r) (row : Legacy.Record) (mem : row ∈ r.scripts.legacy.records) :
    Service live (ScriptTrace.drive (NU8LegacyWork.legacyCall b.legacy id prepared.request.parameters.job row.input)
      (Legacy.program row.input)) (row.events,.ok ()) :=
  legacy_service ctx mem (h.modern.legacyRun row mem) (h.legacyTurn row mem) (fun _ _ _ h => h)

private theorem Turns.oldService (h : Turns live b id origin prepared r) (ctx : Contexts id origin prepared r)
    (jobs : List OldScript.Job) (planned : OldScript.plan prepared = .ok jobs)
    (j : OldScript.Job) (job : j ∈ jobs) (row : OldScript.Record) (mem : row ∈ r.old.records)
    (source : OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash h.primitives j row) :
    Service live (ScriptTrace.drive (NU8LegacyWork.oldCall b.legacy origin prepared.request.parameters.job j)
      (OldScript.program j)) (row.events,.ok ()) :=
  old_service ctx planned job source (h.oldTurn jobs planned j job row mem source) (fun _ _ _ h => h)

private theorem calls_header {header : PQ.Header} {calls : List PQ.Receipt}
    (h : ∀ c ∈ calls, c.header = header) :
    (calls.map PQ.Receipt.event).map (V7PQ.receipt header) = calls := by
  induction calls with
  | nil => rfl
  | cons c tail ih =>
    obtain ⟨header',event⟩ := c
    have same : header' = header := h _ List.mem_cons_self
    subst header'
    simp only [List.map_cons,V7PQ.receipt,List.cons.injEq,true_and]
    exact ih fun c mem => h c (List.mem_cons_of_mem _ mem)

private theorem pq_service {backend : V7PQ.Backend} {session : PQ.Session} {row : PQ.Record}
    (source : PQRecordSource session row) (build : session.build = backend.identity)
    (turn : ∀ call ∈ row.calls, Resources.PQFrames.Fields call → PQReply live backend id call.header call.event)
    (opened : PQ.VM.Input) (count : Nat)
    (parsed : PQ.VM.parse row.input.script row.input.commitment = .ok opened)
    (run : PQ.VM.Runs (PQ.program row.input opened) row.events (.ok count)) :
    Service live (NU8ParallelVM.drivePQ backend id session row.input opened)
      (.ok (row.calls,.ok count)) := by
  obtain ⟨original,_,openedAt,_,header,_⟩ := source.execution_complete
  have same := Except.ok.inj (openedAt.symm.trans parsed)
  subst original
  have calls : row.events.map (V7PQ.receipt (PQ.header session row.input opened.body.data)) =
      row.calls := calls_header header
  have replies : ∀ event ∈ row.events,
      PQReply live backend id (PQ.header session row.input opened.body.data) event := by
    intro event hit
    let call := V7PQ.receipt (PQ.header session row.input opened.body.data) event
    have member : call ∈ row.calls := by
      rw [← calls]
      exact List.mem_map_of_mem hit
    exact turn call member (Resources.PQFrames.receipt_payload source member)
  simpa only [NU8ParallelVM.drivePQ,Array.toList_empty,List.nil_append,calls] using
    pq_drive run build replies #[]

private theorem Turns.pqService (h : Turns live b id origin prepared r)
    (row : PQ.Record) (mem : row ∈ r.scripts.pq.records) :
    ∀ opened count, PQ.VM.parse row.input.script row.input.commitment = .ok opened →
      PQ.VM.Runs (PQ.program row.input opened) row.events (.ok count) →
      Service live (NU8ParallelVM.drivePQ b.pq id r.scripts.pq.session row.input opened)
        (.ok (row.calls,.ok count)) :=
  pq_service (h.modern.pqRun row mem) (congrArg PQ.Session.build h.modern.pqScope) (h.pqTurn row mem)

private theorem Turns.guard (h : Turns live b id origin prepared r) (ctx : Contexts id origin prepared r)
    {entry} (hs : live entry) :
    Transparent.scriptCheck b.legacy.script r.scripts r.old = true := by
  unfold Transparent.scriptCheck Legacy.scriptCheck
  have legacy : r.scripts.legacy.records.all (fun r => r.events.all (Legacy.scriptEventCheck b.legacy.script)) = true := by
    apply List.all_eq_true.mpr
    intro row member
    obtain ⟨_,_,ran,rfl,_⟩ := h.legacyService ctx row member entry hs
    refine drive_guard ?_ ?_ _ #[] rfl ran
    · intro _ _ _ _ _ _ _ issued
      exact (NU8LegacyWork.legacy_hash h.association issued).choose_spec.2.2
    · intro _ _ _ _ _ issued
      exact (NU8LegacyWork.legacy_verify h.association issued).choose_spec.2
  obtain ⟨_,jobs,rows,covered⟩ := h.historical.coverage
  have planned : OldScript.plan prepared = .ok jobs := rows_complete rows
  have old : r.old.records.all (fun r => r.events.all (Legacy.scriptEventCheck b.legacy.script)) = true := by
    apply List.all_eq_true.mpr
    intro row member
    obtain ⟨j,job,source⟩ := covered_row covered member
    obtain ⟨_,_,ran,rfl,_⟩ := h.oldService ctx jobs planned j job row member source entry hs
    refine drive_guard ?_ ?_ _ #[] rfl ran
    · intro _ _ _ _ _ _ _ issued
      exact (NU8LegacyWork.old_hash h.association issued).choose_spec.2.2
    · intro _ _ _ _ _ issued
      obtain ⟨_,_,_,_,_,passed⟩ := NU8LegacyWork.old_verify h.association issued
      exact passed
  simp [legacy,old]

private def legacyAttempt (rows : List Legacy.Record) : V7LegacyProbe.Attempt :=
  ⟨rows,(rows.foldl (fun st r => pushObservation st (legacyObservation r)) (#[],0)).1,none⟩

private def pqAttempt (rows : List PQ.Record) : V7PQ.Attempt :=
  ⟨rows,(rows.foldl (fun st r => pushObservation st (pqObservation r)) (#[],0)).1,none⟩

private def collected (b : NU8PolicyProviders.Backends) (id : String) (origin : Json)
    (prepared : Policy.Prepared) (r : Answers) : NU8Transparent.Collected :=
  NU8ParallelSerial.oldFinish b id origin
    (NU8ParallelSerial.modernFinish b prepared
      (legacyAttempt r.scripts.legacy.records) (pqAttempt r.scripts.pq.records)) r.old

private theorem Turns.serial_call (h : Turns live b id origin prepared r) (ctx : Contexts id origin prepared r) {cap s}
    (adequate : cap = 0 ∨ oldNeed r.old ≤ cap) (hs : live s) :
    At (NU8Transparent.collect b id origin prepared cap) s
      (fun out t => out = .ok (collected b id origin prepared r) ∧ live t) := by
  obtain ⟨_,u,reset,hu⟩ := h.clearFailure s hs
  obtain ⟨v,legacy,hv⟩ := legacy_loop r.scripts.legacy.records (h.legacyService ctx) #[] (#[],0) u hu
  have legacyCollect : V7LegacyProbe.collect b.legacy id prepared.request.parameters.job prepared.proposal u =
      .ok (some (legacyAttempt r.scripts.legacy.records)) v := by
    rw [← NU8LegacyWork.legacyFor_collect,NU8LegacyWork.legacyFor_eq_exec,← h.modern.legacyOrder]
    simpa [legacyAttempt] using legacy
  obtain ⟨w,pq,hw⟩ := pq_loop r.scripts.pq.records h.modern.pqRun h.pqService #[] (#[],0) v hv
  have pqCollect : (V7PQ.collect b.pq id (NU8ParallelSerial.session b prepared) prepared.proposal).run v =
      .ok (.ok (pqAttempt r.scripts.pq.records)) w := by
    rw [NU8PQWork.collect_factor,← h.modern.pqOrder]
    have sessionEq : NU8ParallelSerial.session b prepared = r.scripts.pq.session := h.modern.pqScope.symm
    rw [sessionEq,pq]
    simp [NU8PQWork.finish,pqAttempt]
  obtain ⟨_,x,resetOld,hx⟩ := h.clearFailure w hw
  obtain ⟨scope,jobs,rows,covered⟩ := h.historical.coverage
  have plan : OldScript.plan prepared = .ok jobs := rows_complete rows
  have room : cap = 0 ∨ (r.old.records.map oldBytes).sum ≤ cap := adequate
  obtain ⟨t,old,ht⟩ := old_loop covered (h.oldService ctx jobs plan) [] 0
    (by simpa only [Nat.zero_add] using room) x hx
  have oldCollect : NU8OldScript.collect b.legacy origin prepared cap x = .ok (.ok r.old) t := by
    rw [← NU8LegacyWork.oldFor_collect _ _ _ _ _ plan,NU8LegacyWork.oldFor_eq_exec]
    rw [old,← scope]
    rfl
  refine ⟨_,t,?_,rfl,ht⟩
  rw [NU8ParallelSerial.transparent_factor,NU8ParallelSerial.modern_factor]
  dsimp only [NU8ParallelSerial.afterReset]
  change b.legacy.takeFailure s = _ at reset
  change b.legacy.takeFailure w = _ at resetOld
  rw [reset]
  simp only [NU8ParallelSerial.observedLegacy,legacyCollect,NU8ParallelSerial.normalize,
    NU8ParallelSerial.legacyResult,NU8ParallelSerial.forward,NU8ParallelSerial.observedPQ,pqCollect,
    NU8ParallelSerial.pqResult,Except.mapError,resetOld,NU8ParallelSerial.observedOld,oldCollect,
    NU8ParallelSerial.oldResult]
  rfl

open NU8ParallelVM (Outcome Sample Prefix retainedPrefix retain_serial_bytes)
open NU8ParallelResults (vm_prefix entry_marked entry_value)

open NU8ParallelScriptOwnership (LocalTask positive invoke_sample)

/-- Availability of the controller and worker worlds, before any result is
known. Only a matching issued handle and wait attest to a worker world. -/
structure Wave (live : World → Prop) (pool : NU8ParallelPool.Pool) (family : String)
    (jobs : List J) (site : J → Nat × Nat) (task : J → IO (Sample α ε)) (cap : Nat) where
  ready : J → World → Prop
  starts : NU8ParallelScriptOwnership.Starts pool family site (fun j => NU8ParallelVM.invoke (task j)) cap ready
  runs : ∀ s, live s →
    At (NU8ParallelPool.run pool family jobs site (fun j => NU8ParallelVM.invoke (task j)) cap)
      s (fun _ t => live t)

abbrev legacyPosition (j : Legacy.Job) : Nat × Nat := (j.occurrence,j.context.inputIndex)
abbrev pqPosition (j : PQ.Job) : Nat × Nat := (j.occurrence,j.index)
abbrev oldPosition (j : OldScript.Job) : Nat × Nat := (j.occurrence,j.input)

/-- Pool availability, ownership, and individual reached primitive turns.
The local meter/backend are those allocated by the actual callback, never
the serial collector's backend or another worker's provider session. -/
structure Waves (live : World → Prop) (pool : NU8ParallelPool.Pool) (b : NU8PolicyProviders.Backends)
    (id : String) (origin : Json) (prepared : Policy.Prepared) (r : Answers) (cap : Nat) where
  legacy : Wave live pool "legacy" (Legacy.jobs prepared.proposal) legacyPosition
    (fun j => NU8ParallelVM.legacySample b.legacy.path id prepared.request.parameters.job j b.legacy.script)
    V7LegacyProbe.maxBytes
  legacyOwner : ∀ j, LocalTask b.legacy.path b.legacy.script (legacy.ready j)
  legacyTurn : ∀ row ∈ r.scripts.legacy.records, ∀ backend observed,
    (legacyOwner row.input).Opened backend observed → ∀ i e, row.events[i]? = some e →
    FramedPrimitive ((legacyOwner row.input).owned backend observed) backend
      (V7LegacyProbe.eventContext id prepared.request.parameters.job row.input i) e
  pq : Wave live pool "pq" (PQ.jobs prepared.proposal) pqPosition
    (NU8ParallelVM.pqSample b.pq id (NU8ParallelScriptIO.session b prepared)) V7PQ.maxBytes
  pqTurn : ∀ row ∈ r.scripts.pq.records, ∀ call ∈ row.calls, Resources.PQFrames.Fields call →
    PQReply (pq.ready row.input) b.pq id call.header call.event
  old : ∀ jobs, OldScript.plan prepared = .ok jobs →
    Wave live pool "old" jobs oldPosition
      (fun j => NU8ParallelVM.oldSample b.legacy.path origin prepared.request.parameters.job j b.legacy.script) cap
  oldOwner : ∀ jobs (plan : OldScript.plan prepared = .ok jobs) j,
    LocalTask b.legacy.path b.legacy.script ((old jobs plan).ready j)
  oldTurn : ∀ jobs (plan : OldScript.plan prepared = .ok jobs), ∀ j row, (j,row) ∈ jobs.zip r.old.records →
    ∀ backend observed, (oldOwner jobs plan j).Opened backend observed →
    ∀ i e, row.events[i]? = some e →
    FramedPrimitive ((oldOwner jobs plan j).owned backend observed) backend
      (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e

private theorem all_retained {cap : Nat} {quota : NU8Transparent.CollectFailure}
    {observe : α → Json} (rows : List α) (kept : Prefix α ε)
    (clear : kept.failure = none)
    (fits : cap = 0 ∨ kept.used + (rows.map (bytes ∘ observe)).sum ≤ cap) :
    let final := rows.foldl (fun st r => pushObservation st (observe r)) (kept.observations,kept.used)
    retainedPrefix cap quota kept (rows.map (positive observe)) =
      .ok ⟨kept.records ++ rows.toArray,final.1,final.2,none⟩ := by
  induction rows generalizing kept with
  | nil =>
    cases kept
    simp_all [retainedPrefix]
  | cons row rest ih =>
    have step : cap = 0 ∨ kept.used + bytes (observe row) ≤ cap :=
      fits.imp_right (by simp only [List.map_cons,List.sum_cons,Function.comp_apply]; omega)
    have tail : cap = 0 ∨ kept.used + bytes (observe row) + (rest.map (bytes ∘ observe)).sum ≤ cap :=
      fits.imp_right (by simp only [List.map_cons,List.sum_cons,Function.comp_apply,Nat.add_assoc]; exact id)
    have same : kept.records.push row ++ rest.toArray = kept.records ++ (row :: rest).toArray := by
      apply Array.toList_inj.mp
      simp
    simp only [positive,List.map_cons,retainedPrefix,retain_serial_bytes,fits_retain step,
      Option.isSome_none,Bool.false_eq_true,↓reduceIte,List.foldl_cons,pushObservation]
    rw [← same]
    exact ih _ rfl tail

private theorem Wave.replies {pool family jobs site task cap observe live} {rows : List α}
    (h : Wave (J := J) (α := α) (ε := ε) live pool family jobs site task cap)
    (width : 0 < pool.plan.owner.limits.workers)
    (size : rows.length = jobs.length) (operations : α → Nat)
    (worker : ∀ (i : Nat) j row, jobs[i]? = some j → rows[i]? = some row →
      ∀ s, h.ready j s → At (task j) s (fun x _ => x = (positive observe row,operations row)))
    (s : World) (hs : live s) :
    At (NU8ParallelPool.run pool family jobs site (fun j => NU8ParallelVM.invoke (task j)) cap) s
      (fun a t => a = .ok (NU8ParallelResults.serial cap 0
        (rows.map fun row => NU8ParallelVM.entry (positive observe row,operations row))) ∧ live t) := by
  obtain ⟨out,t,run,ht⟩ := h.runs s hs
  let entries := rows.map (fun row => NU8ParallelVM.entry (ε := ε) (positive observe row,operations row))
  have joined := NU8ParallelScriptOwnership.run_source (expected := entries) h.starts width
    (by simpa only [entries,List.length_map] using size) (by
      intro i j e job hit before ready
      simp only [entries,List.getElem?_map] at hit
      cases found : rows[i]? with
      | none => simp [found] at hit
      | some row =>
        have same := Option.some.inj (show some _ = some e by simpa only [found,Option.map_some] using hit)
        subst e
        exact invoke_sample (worker i j row job found before ready)) run
  exact ⟨out,t,run,joined,ht⟩

private theorem Wave.family_ready {pool family jobs site task cap observe live} {rows : List α}
    (h : Wave (J := J) (α := α) (ε := ε) live pool family jobs site task cap)
    (width : 0 < pool.plan.owner.limits.workers)
    (size : rows.length = jobs.length) (operations : α → Nat)
    (worker : ∀ (i : Nat) j row, jobs[i]? = some j → rows[i]? = some row →
      ∀ s, h.ready j s → At (task j) s (fun x _ => x = (positive observe row,operations row)))
    (quota : NU8Transparent.CollectFailure) (fold : Prefix α ε → β)
    (fits : cap = 0 ∨ (rows.map (bytes ∘ observe)).sum ≤ cap)
    (s : World) (hs : live s) :
    let diag := rows.foldl (fun st r => pushObservation st (observe r)) (#[],0)
    At (NU8ParallelVM.family pool family cap jobs site (fun j => NU8ParallelVM.invoke (task j))
      (fun xs => (retainedPrefix cap quota {} xs).map fold)).run s
      (fun a t => a = .ok (fold ⟨rows.toArray,diag.1,diag.2,none⟩) ∧ live t) := by
  obtain ⟨_,t,run,rfl,ht⟩ := h.replies width size operations worker s hs
  let entries := rows.map (fun row => NU8ParallelVM.entry (ε := ε) (positive observe row,operations row))
  have marks : ∀ e ∈ entries, NU8ParallelResults.Marked e := by
    intro e mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact entry_marked _
  let diag := rows.foldl (fun st r => pushObservation st (observe r)) (#[],0)
  have reduced : (retainedPrefix cap quota {} (NU8ParallelResults.serial cap 0 entries)).map fold =
      .ok (fold ⟨rows.toArray,diag.1,diag.2,none⟩) := by
    rw [vm_prefix _ _ _ _ marks]
    simp only [entries,List.map_map,Function.comp_def,entry_value]
    rw [all_retained (kept := {}) rows rfl (by simpa only [Nat.zero_add] using fits)]
    change Except.ok (fold ⟨#[] ++ rows.toArray,diag.1,diag.2,none⟩) = _
    rw [Array.empty_append]
  refine ⟨_,t,?_,rfl,ht⟩
  change EST.bind (NU8ParallelPool.run pool family jobs site (fun j => NU8ParallelVM.invoke (task j)) cap) _ s = _
  simp only [EST.bind,run]
  exact congrArg (fun a => EST.Out.ok a t) reduced

/-- Only the locally owned primitive meanings are compared during readback.
No requirement is imposed on the implementation of a residual operation. -/
structure ProfileMatches (prim : VM.Primitives) (profile : Zcash.Validation.Historical.ScriptLocal.Profile) : Prop where
  hash : ∀ f, profile.hash = some f → prim.hash = f
  verify : ∀ f, profile.verify = some f → prim.verify = f

private theorem ProfileMatches.trace {prim profile} {plan : VM.Plan Unit} {events result}
    (profileLaw : ProfileMatches prim profile)
    (executed : VM.Runs plan events result) (truth : ∀ e ∈ events, VM.Meaning prim e) :
    events.all (Legacy.scriptEventCheck profile) = true := by
  induction executed with
  | done => rfl
  | attempt _ ih =>
    simp [Legacy.scriptEventCheck,ih (fun e mem => truth e (List.mem_cons_of_mem _ mem))]
  | hash _ _ ih =>
    have tail := ih (fun e mem => truth e (List.mem_cons_of_mem _ mem))
    have head := truth _ List.mem_cons_self
    cases owned : profile.hash with
    | none => simp [Legacy.scriptEventCheck,owned,tail]
    | some f =>
      have same := profileLaw.hash f owned
      simp [Legacy.scriptEventCheck,VM.Meaning,owned,tail,same] at head ⊢
      exact head
  | verify width _ ih =>
    have tail := ih (fun e mem => truth e (List.mem_cons_of_mem _ mem))
    have head := truth _ List.mem_cons_self
    cases owned : profile.verify with
    | none => simp [Legacy.scriptEventCheck,owned,tail]
    | some f =>
      have same := profileLaw.verify f owned
      simp [Legacy.scriptEventCheck,VM.Meaning,owned,width,tail,same] at head ⊢
      exact head

/-- Parallel readback uses the same source executions and the selected
primitive meanings, without postulating a successful readback guard. -/
structure WaveSource (b : NU8PolicyProviders.Backends) (prepared : Policy.Prepared) (r : Answers) where
  modern : ModernInputs prepared b.pq.identity r.scripts
  primitives : VM.Primitives
  legacyTruth : Legacy.Truthful primitives r.scripts.legacy.records
  historical : OldSource Zcash.Primitives.Blake2b256.Model.hash primitives prepared r.old
  profile : ProfileMatches primitives b.legacy.script

private theorem WaveSource.guard (h : WaveSource b prepared r) :
    Transparent.scriptCheck b.legacy.script r.scripts r.old = true := by
  have legacy : r.scripts.legacy.records.all (fun r => r.events.all (Legacy.scriptEventCheck b.legacy.script)) = true := by
    apply List.all_eq_true.mpr
    intro row mem
    have path : VM.Runs (Legacy.program row.input) row.events (.ok ()) :=
      (VM.execute_iff ..).mpr (h.modern.legacyRun row mem).1
    exact h.profile.trace path (h.legacyTruth row mem)
  obtain ⟨_,jobs,_,covered⟩ := h.historical.coverage
  have old : r.old.records.all (fun r => r.events.all (Legacy.scriptEventCheck b.legacy.script)) = true := by
    apply List.all_eq_true.mpr
    intro row mem
    obtain ⟨j,_,source⟩ := covered_row covered mem
    have path : VM.Runs (OldScript.program j) row.events (.ok ()) :=
      (VM.execute_iff ..).mpr (by simpa only [OldScript.Job.signing_bytes] using source.2.2.1)
    exact h.profile.trace path source.2.2.2.1
  simp [Transparent.scriptCheck,Legacy.scriptCheck,legacy,old]

private theorem input_at {pick : X → J} {rows : List X} {jobs : List J} {i : Nat} {j row}
    (ordered : rows.map pick = jobs) (atJob : jobs[i]? = some j) (atRow : rows[i]? = some row) :
    pick row = j := by
  rw [← ordered,List.getElem?_map,atRow] at atJob
  exact Option.some.inj atJob

private theorem covered_length {hash prim jobs rows} (covered : OldScript.Covered hash prim jobs rows) :
    rows.length = jobs.length := by
  induction covered <;> simp_all

private theorem old_worker {path profile ready jobs j row prim s}
    (ctx : Contexts id origin prepared r) (planned : OldScript.plan prepared = .ok jobs)
    (job : j ∈ jobs) (source : OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash prim j row)
    (owner : LocalTask path profile ready)
    (turn : ∀ backend observed, owner.Opened backend observed → ∀ i e, row.events[i]? = some e →
      FramedPrimitive (owner.owned backend observed) backend
        (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e)
    (hs : ready s) :
    At (NU8ParallelVM.oldSample path origin prepared.request.parameters.job j profile) s
      (fun x _ => x = (positive (fun r => NU8OldScript.observation r.events) row,row.events.length)) := by
  have same : (⟨j.occurrence,j.input,row.events⟩ : OldScript.Record) = row := by
    obtain ⟨occurrence,input,_,_,_⟩ := source
    cases row
    simp_all
  have provided := NU8ParallelScriptOwnership.old_sample owner
    (events := row.events) (fun backend observed opened =>
      old_service ctx planned job source (turn backend observed opened) (fun _ _ _ service => owner.mark_then service)) hs
  simpa only [same] using provided

/-- The issued singleton reaches the real old-format driver and joins the
source sample. No collection outcome or quota success is assumed. The
caller's actual transcript quota is enforced by `NU8ParallelVM.oldPrefix`. -/
theorem old_singleton {path profile pool cap j row prim}
    (ctx : Contexts id origin prepared r) (planned : OldScript.plan prepared = .ok [j])
    (source : OldScript.InputSource Zcash.Primitives.Blake2b256.Model.hash prim j row)
    (wave : Wave live pool "old" [j] oldPosition
      (fun j => NU8ParallelVM.oldSample path origin prepared.request.parameters.job j profile) cap)
    (owner : LocalTask path profile (wave.ready j))
    (turn : ∀ backend observed, owner.Opened backend observed → ∀ i e, row.events[i]? = some e →
      FramedPrimitive (owner.owned backend observed) backend
        (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e)
    (width : 0 < pool.plan.owner.limits.workers) {s} (hs : live s) :
    At (NU8ParallelPool.run pool "old" [j] oldPosition
      (fun j => NU8ParallelVM.oldTask path origin prepared.request.parameters.job j profile) cap) s
        (fun out t => out = .ok [positive (fun r => NU8OldScript.observation r.events) row] ∧ live t) := by
  have sent := wave.replies (rows := [row]) (observe := fun r => NU8OldScript.observation r.events)
    width rfl (fun r => r.events.length) (by
      intro i job answer atJob atRow before ready
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp atJob
      have zero : i = 0 := by simpa using hi
      subst i
      obtain rfl := Option.some.inj atJob
      obtain rfl := Option.some.inj atRow
      exact old_worker ctx planned List.mem_cons_self source owner turn ready) s hs
  unfold NU8ParallelVM.oldTask
  simpa only [List.map_cons,List.map_nil,NU8ParallelResults.serial,entry_value,ite_self] using sent

/-- The production reducer retains that singleton precisely when the
requested quota fits, including the zero (source-sized) quota. -/
theorem old_singleton_prefix (binding : Legacy.Binding) (row : OldScript.Record) (cap : Nat) :
    NU8ParallelVM.oldPrefix binding cap [positive (fun r => NU8OldScript.observation r.events) row] =
      if cap = 0 ∨ oldNeed ⟨binding,[row]⟩ ≤ cap then .ok ⟨binding,[row]⟩
      else .error (.oldResource "script resource: old-script transcript limit") := by
  have size : oldNeed ⟨binding,[row]⟩ = bytes (NU8OldScript.observation row.events) := by
    simp only [oldNeed,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [size]
  by_cases room : cap = 0 ∨ bytes (NU8OldScript.observation row.events) ≤ cap
  · simp only [room,↓reduceIte]
    have keep := fits_retain (used := 0) (by simpa only [Nat.zero_add] using room)
    simp only [NU8ParallelVM.oldPrefix,retainedPrefix,positive,retain_serial_bytes,keep,
      Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    rfl
  · simp only [room,↓reduceIte]
    have refuse : NU8Framing.retain cap 0 (NU8OldScript.observation row.events) = none := by
      unfold NU8Framing.retain NU8Framing.debit
      apply ite_eq_left
      refine ⟨fun h => room (.inl h),?_⟩
      exact Nat.lt_of_not_ge (fun h => room (.inr (by simpa only [Nat.zero_add,bytes] using h)))
    simp only [NU8ParallelVM.oldPrefix,retainedPrefix,positive,retain_serial_bytes,refuse,Except.map]

private theorem old_family {path profile pool cap jobs}
    (ctx : Contexts id origin prepared r)
    (planned : OldScript.plan prepared = .ok jobs)
    (covered : OldScript.Covered Zcash.Primitives.Blake2b256.Model.hash prim jobs r.old.records)
    (scope : r.old.scope = Legacy.binding prepared.flight.context.profile prepared.request)
    (wave : Wave live pool "old" jobs oldPosition
      (fun j => NU8ParallelVM.oldSample path origin prepared.request.parameters.job j profile) cap)
    (owner : ∀ j, LocalTask path profile (wave.ready j))
    (turn : ∀ j row, (j,row) ∈ jobs.zip r.old.records →
      ∀ backend observed, (owner j).Opened backend observed →
      ∀ i e, row.events[i]? = some e →
        FramedPrimitive ((owner j).owned backend observed) backend
          (NU8OldScript.eventContext origin prepared.request.parameters.job j i) e)
    (width : 0 < pool.plan.owner.limits.workers) (capFit : cap = 0 ∨ oldNeed r.old ≤ cap) {s} (hs : live s) :
    At (NU8ParallelVM.family pool "old" cap jobs NU8ParallelVM.oldSite
      (fun j => NU8ParallelVM.oldTask path origin prepared.request.parameters.job j profile)
      (NU8ParallelVM.oldPrefix (Legacy.binding prepared.flight.context.profile prepared.request) cap)).run
      s (fun out t => out = .ok r.old ∧ live t) := by
  have work := wave.family_ready width (covered_length covered) (fun row => row.events.length)
    (observe := fun row => NU8OldScript.observation row.events) (by
      intro i j row atJob atRow u hu
      have member : (j,row) ∈ jobs.zip r.old.records := by
        exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨atJob,atRow⟩)
      exact old_worker ctx planned (List.of_mem_zip member).1 (covered_pair covered member)
        (owner j) (turn j row member) hu)
    (.oldResource "script resource: old-script transcript limit")
    (fun p => (⟨Legacy.binding prepared.flight.context.profile prepared.request,p.records.toList⟩ : OldScript.Transcript))
    (by simpa only [oldNeed,Function.comp_def] using capFit) s hs
  have output : (⟨Legacy.binding prepared.flight.context.profile prepared.request,
      r.old.records.toArray.toList⟩ : OldScript.Transcript) = r.old := by simp [← scope]
  exact work.weaken (fun _ _ ⟨eq,ht⟩ => ⟨eq.trans (congrArg Except.ok output),ht⟩)

private theorem Waves.call {pool cap} (h : Waves live pool b id origin prepared r cap)
    (source : WaveSource b prepared r) (ctx : Contexts id origin prepared r)
    (width : 0 < pool.plan.owner.limits.workers)
    (capFit : cap = 0 ∨ oldNeed r.old ≤ cap) {s} (hs : live s) :
    At (NU8ParallelVM.collect pool b id origin prepared cap) s
      (fun out t => out = .ok (collected b id origin prepared r) ∧ live t) := by
  obtain ⟨_,u,legacy,rfl,hu⟩ := h.legacy.family_ready width
    (by simpa only [List.length_map] using congrArg List.length source.modern.legacyOrder)
    (fun row => row.events.length) (observe := legacyObservation) (by
      intro i j row atJob atRow w hw
      have eq := input_at source.modern.legacyOrder atJob atRow
      subst j
      have mem := List.mem_of_getElem? atRow
      exact NU8ParallelScriptOwnership.legacy_sample (h.legacyOwner row.input)
        (fun backend observed opened => legacy_service ctx mem (source.modern.legacyRun row mem)
          (h.legacyTurn row mem backend observed opened) (fun _ _ _ service =>
            (h.legacyOwner row.input).mark_then service)) hw)
    (.operational "script resource: legacy transcript limit")
    (fun p => (⟨p.records.toList,p.observations,p.failure⟩ : V7LegacyProbe.Attempt))
    (.inl rfl) s hs
  obtain ⟨_,v,pq,rfl,hv⟩ := h.pq.family_ready width
    (by simpa only [List.length_map] using congrArg List.length source.modern.pqOrder)
    (fun row => row.calls.length) (observe := pqObservation) (by
      intro i j row atJob atRow w hw
      have eq := input_at source.modern.pqOrder atJob atRow
      subst j
      have mem := List.mem_of_getElem? atRow
      have executed : PQRecordSource (NU8ParallelScriptIO.session b prepared) row := by
        change PQRecordSource ⟨Legacy.binding prepared.flight.context.profile prepared.request,b.pq.identity⟩ row
        rw [← source.modern.pqScope]
        exact source.modern.pqRun row mem
      obtain ⟨opened,count,parsed,body,_,run⟩ := executed.execution_complete
      have provided := NU8ParallelScriptOwnership.pq_sample parsed
        (pq_service executed rfl (h.pqTurn row mem) opened count parsed run) hw
      have same : (⟨row.input,some opened.body.data,row.calls⟩ : PQ.Record) = row := by
        cases row
        simp_all
      have observed : (fun r => V7PQ.render r none) = pqObservation := rfl
      rw [observed,same] at provided
      exact provided)
    (NU8ParallelVM.pqError "limit")
    (fun p => (⟨p.records.toList,p.observations,p.failure⟩ : V7PQ.Attempt)) (.inl rfl) u hu
  obtain ⟨scope,jobs,rows,covered⟩ := source.historical.coverage
  have planned : OldScript.plan prepared = .ok jobs := rows_complete rows
  obtain ⟨_,t,o,rfl,ht⟩ := old_family ctx planned covered scope (h.old jobs planned) (h.oldOwner jobs planned)
    (h.oldTurn jobs planned) width capFit hv
  have l : (NU8ParallelVM.family pool "legacy" V7LegacyProbe.maxBytes (Legacy.jobs prepared.proposal)
      NU8ParallelVM.legacySite (fun j => NU8ParallelVM.legacyTask b.legacy.path id prepared.request.parameters.job j b.legacy.script)
      NU8ParallelVM.legacyPrefix).run s =
      .ok (.ok (legacyAttempt r.scripts.legacy.records)) u := by
    have output : (⟨r.scripts.legacy.records.toArray.toList,
        (r.scripts.legacy.records.foldl (fun st r => pushObservation st (legacyObservation r)) (#[],0)).1,
        none⟩ : V7LegacyProbe.Attempt) = legacyAttempt r.scripts.legacy.records := by simp [legacyAttempt]
    rw [output] at legacy
    unfold NU8ParallelVM.legacySite NU8ParallelVM.legacyTask NU8ParallelVM.legacyPrefix
    exact legacy
  have q : (NU8ParallelVM.family pool "pq" V7PQ.maxBytes (PQ.jobs prepared.proposal) NU8ParallelVM.pqSite
      (NU8ParallelVM.pqTask b.pq id (NU8ParallelScriptIO.session b prepared)) NU8ParallelVM.pqPrefix).run u =
      .ok (.ok (pqAttempt r.scripts.pq.records)) v := by
    have output : (⟨r.scripts.pq.records.toArray.toList,
        (r.scripts.pq.records.foldl (fun st r => pushObservation st (pqObservation r)) (#[],0)).1,
        none⟩ : V7PQ.Attempt) = pqAttempt r.scripts.pq.records := by simp [pqAttempt]
    rw [output] at pq
    unfold NU8ParallelVM.pqSite NU8ParallelVM.pqTask NU8ParallelVM.pqPrefix
    exact pq
  refine ⟨_,t,?_,rfl,ht⟩
  unfold NU8ParallelVM.collect
  dsimp only
  rw [driver_bind l,driver_bind q,planned]
  change ((pure jobs : ExceptT NU8Transparent.CollectFailure IO (List OldScript.Job)) >>= _).run v = _
  rw [driver_bind (rfl : (pure jobs : ExceptT NU8Transparent.CollectFailure IO (List OldScript.Job)).run v =
    .ok (.ok jobs) v),driver_bind o]
  rfl

/-- Dispatch follows the selected mode. Parallel availability is only
required for the pool and quota actually reached by this invocation. -/
inductive Selected (live : World → Prop) (a : Setup) (p : NU8Acceptance.Providers)
    (session : Nat) (c : Economics.Candidate) (plan : MixedShielded.Plan)
    (r : Answers) (entry : World) (coins : Report.Document) where
  | serial (mode : p.workers = none)
      (turns : Turns live p.scripts (collectorId session c) (collectorOrigin session c) c.prepared r)
  | parallel (mode : p.workers.isSome = true) (source : WaveSource p.scripts c.prepared r)
      (waves : ∀ pool cap s, ScriptsAt a p session c plan entry (some pool) coins cap s →
        Waves live pool p.scripts (collectorId session c) (collectorOrigin session c) c.prepared r cap)

structure Inputs (live : World → Prop) (a : Setup) (p : NU8Acceptance.Providers)
    (_check : Action) (session : Nat) (c : Economics.Candidate) (plan : MixedShielded.Plan)
    (r : Answers) (entry : World) (coins : Report.Document) where
  selected : Selected live a p session c plan r entry coins
  quota : Quota a p session c plan r entry coins

theorem pool_positive {plan pool s t}
    (made : NU8ParallelPool.create plan s = .ok pool t) : 0 < pool.plan.owner.limits.workers := by
  unfold NU8ParallelPool.create at made
  split at made
  · rename_i allowed
    obtain ⟨_,_,_,made⟩ := entered made
    obtain ⟨_,_,_,made⟩ := entered made
    obtain ⟨_,_,_,made⟩ := entered made
    cases made
    simp at allowed
    exact allowed.1
  · cases made

private theorem collected_rows (h : ModernInputs prepared b.pq.identity r.scripts) :
    (collected b id origin prepared r).answers = r.scripts := by
  change (⟨⟨Legacy.binding prepared.flight.context.profile prepared.request,r.scripts.legacy.records⟩,
    ⟨NU8ParallelScriptIO.session b prepared,r.scripts.pq.records⟩⟩ : Policy.Answers) = r.scripts
  have sessionEq : r.scripts.pq.session = NU8ParallelScriptIO.session b prepared := h.pqScope
  rw [← sessionEq,← h.legacyScope]

variable {a p check session c plan entry coins}

/-- Assemble the exact observations from the serial turns or the reached
parallel waves. The typed output is fixed even across different worlds. -/
def Inputs.supplied (h : Inputs live a p check session c plan r entry coins) (hs : live entry)
    (frames : Contexts (collectorId session c) (collectorOrigin session c) c.prepared r) :
    Supplied live a p check session c plan r entry coins := by
  let scripts := collected p.scripts (collectorId session c) (collectorOrigin session c) c.prepared r
  cases h.selected with
  | serial mode turns =>
    refine ⟨scripts,⟨collected_rows turns.modern,rfl⟩,?_,turns.guard frames hs⟩
    intro pool cap s reached hLive
    have picked : pool = none := by
      obtain ⟨_,_,opened,_,_⟩ := reached.reached
      cases opened with
      | serial _ => rfl
      | parallel yes _ _ => rw [mode] at yes; cases yes
    subst pool
    exact turns.serial_call frames (h.quota none cap s reached) hLive
  | parallel mode source waves =>
    refine ⟨scripts,⟨collected_rows source.modern,rfl⟩,?_,source.guard⟩
    intro pool cap s reached hLive
    cases pool with
    | none =>
      obtain ⟨_,_,opened,_,_⟩ := reached.reached
      cases opened with
      | serial no => simp [no] at mode
    | some pool =>
      have width : 0 < pool.plan.owner.limits.workers := by
        obtain ⟨_,_,opened,_,_⟩ := reached.reached
        cases opened with
        | parallel _ _ made => exact pool_positive made
      exact (waves pool cap s reached).call source frames width (h.quota (some pool) cap s reached) hLive

open NU8AttemptCapacity (BatchSetup BatchPoolAt BatchScriptAt batchScript)

/-- The enabled worker uses its already allocated batch plan when dispatching
the same script families. Mode and quota are read at that actual entry. -/
inductive BatchSelected (live : World → Prop) (config : BatchSetup) (p : NU8Acceptance.Providers)
    (bp : Parallel.Plan) (r : Answers) (entry : World) (coins : Report.Document) where
  | serial (mode : p.workers = none)
      (turns : Turns live p.scripts (collectorId bp.owner.session bp.owner.candidate)
        (collectorOrigin bp.owner.session bp.owner.candidate) bp.owner.candidate.prepared r)
  | parallel (mode : p.workers.isSome = true) (source : WaveSource p.scripts bp.owner.candidate.prepared r)
      (waves : ∀ pool cap s, BatchScriptAt config p bp entry (some pool) coins cap s →
        Waves live pool p.scripts (collectorId bp.owner.session bp.owner.candidate)
          (collectorOrigin bp.owner.session bp.owner.candidate) bp.owner.candidate.prepared r cap)

structure BatchInputs (live : World → Prop) (config : BatchSetup) (p : NU8Acceptance.Providers)
    (bp : Parallel.Plan) (r : Answers) (entry : World) (coins : Report.Document) where
  selected : BatchSelected live config p bp r entry coins
  quota : ∀ pool cap s, BatchScriptAt config p bp entry pool coins cap s → cap = 0 ∨ oldNeed r.old ≤ cap

def BatchInputs.scripts (p : NU8Acceptance.Providers) (bp : Parallel.Plan) (r : Answers) :
    NU8Transparent.Collected :=
  collected p.scripts (collectorId bp.owner.session bp.owner.candidate)
    (collectorOrigin bp.owner.session bp.owner.candidate) bp.owner.candidate.prepared r

theorem BatchInputs.rows {live config p bp r entry coins}
    (h : BatchInputs live config p bp r entry coins) :
    (BatchInputs.scripts p bp r).answers = r.scripts ∧ (BatchInputs.scripts p bp r).old = r.old := by
  cases h.selected with
  | serial _ turns => exact ⟨collected_rows turns.modern,rfl⟩
  | parallel _ source _ => exact ⟨collected_rows source.modern,rfl⟩

theorem BatchInputs.guard {live config p bp r entry coins}
    (h : BatchInputs live config p bp r entry coins) (hs : live entry)
    (frames : Contexts (collectorId bp.owner.session bp.owner.candidate)
      (collectorOrigin bp.owner.session bp.owner.candidate) bp.owner.candidate.prepared r) :
    Transparent.scriptCheck p.scripts.legacy.script r.scripts r.old = true := by
  cases h.selected with
  | serial _ turns => exact turns.guard frames hs
  | parallel _ source _ => exact source.guard

theorem BatchInputs.delivery {live config p bp r entry coins}
    (h : BatchInputs live config p bp r entry coins)
    (frames : Contexts (collectorId bp.owner.session bp.owner.candidate)
      (collectorOrigin bp.owner.session bp.owner.candidate) bp.owner.candidate.prepared r) :
    ∀ pool cap s, BatchScriptAt config p bp entry pool coins cap s → live s →
      At (batchScript p bp pool cap) s (fun out t => out = .ok (BatchInputs.scripts p bp r) ∧ live t) := by
  intro pool cap s reached hs
  obtain ⟨_,_,opened,_,_⟩ := reached.reached
  cases h.selected with
  | serial mode turns =>
    cases opened with
    | serial _ => exact turns.serial_call frames (h.quota none cap s reached) hs
    | parallel selected _ => simp [mode] at selected
  | parallel mode source waves =>
    cases opened with
    | serial selected => simp [selected] at mode
    | parallel _ started =>
      exact (waves _ cap s reached).call source frames (pool_positive started) (h.quota _ cap s reached) hs

end Zcash.Runtime.NU8ScriptSupply
