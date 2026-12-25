module

import all Zcash.Runtime.V7LegacyDriver
import all Zcash.Runtime.V7PQDriver
import all Zcash.Runtime.NU8OldScript
import all Zcash.Runtime.NU8LegacyWork
import all Init.System.ST
import Zcash.Runtime.NU8PQDrive
public import Zcash.Runtime.NU8LegacyWork
public import Zcash.Runtime.NU8ParallelPool
public import Zcash.Runtime.NU8Transparent

public section

namespace Zcash.Runtime.NU8ParallelVM

open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance
open Zcash.Pools.Transparent.Script Zcash.Runtime.Historical
open Zcash.Experimental.NU8.Authorization
open NU8Transparent (CollectFailure Collected)

abbrev Report (ε : Type) := Option (Nat × Nat × ε)

structure Completed (α ε : Type) where
  record : α
  observation : Json
  bytes : Nat
  bytes_eq : bytes = (NU8Compact.render observation).utf8ByteSize
  failure : Report ε

abbrev Outcome (α ε : Type) := Except CollectFailure (Completed α ε)

structure Prefix (α ε : Type) where
  records : Array α := #[]
  observations : Array Json := #[]
  used : Nat := 0
  failure : Report ε := none

/-- A provider failure has no serial record. Otherwise the serial byte test
comes before recording either success or the final VM negative. -/
def retain (capacity : Nat) (quota : CollectFailure) (kept : Prefix α ε)
    (outcome : Outcome α ε) : Except CollectFailure (ForInStep (Prefix α ε)) :=
  match outcome with
  | .error e => .error e
  | .ok row =>
    match NU8Framing.debit capacity kept.used row.bytes with
    | none => .error quota
    | some used =>
      let next := ⟨kept.records.push row.record, kept.observations.push row.observation, used, row.failure⟩
      if row.failure.isSome then .ok (.done next) else .ok (.yield next)

theorem retain_serial_bytes (capacity : Nat) (quota : CollectFailure)
    (kept : Prefix α ε) (row : Completed α ε) :
    retain capacity quota kept (.ok row) =
      match NU8Framing.retain capacity kept.used row.observation with
      | none => .error quota
      | some used =>
        let next := ⟨kept.records.push row.record, kept.observations.push row.observation, used, row.failure⟩
        if row.failure.isSome then .ok (.done next) else .ok (.yield next) := by
  simp only [retain, NU8Framing.retain, row.bytes_eq]
  rfl

def retainedPrefix (capacity : Nat) (quota : CollectFailure) :
    Prefix α ε → List (Outcome α ε) → Except CollectFailure (Prefix α ε)
  | kept, [] => .ok kept
  | kept, outcome :: rest =>
    match retain capacity quota kept outcome with
    | .error e => .error e
    | .ok (.done final) => .ok final
    | .ok (.yield next) => retainedPrefix capacity quota next rest

/-- Each constructor advances exactly one canonical input, with no error,
quota refusal, or negative between the initial and final prefix. -/
inductive Advances (capacity : Nat) (quota : CollectFailure) :
    Prefix α ε → List (Outcome α ε) → Prefix α ε → Prop where
  | nil : Advances capacity quota p [] p
  | cons (step : retain capacity quota p r = .ok (.yield next))
      (tail : Advances capacity quota next rs final) : Advances capacity quota p (r :: rs) final

theorem retainedPrefix_append {p next : Prefix α ε} (h : Advances capacity quota p reached next)
    (rest : List (Outcome α ε)) :
    retainedPrefix capacity quota p (reached ++ rest) = retainedPrefix capacity quota next rest := by
  induction h with
  | nil => rfl
  | cons step _ ih => simpa only [List.cons_append, retainedPrefix, step] using ih

/-- The first terminating value determines the result, regardless of the
contents of the drained speculative tail. This covers provider failures,
byte-limit refusals, and retained semantic negatives. -/
theorem firstStop {p next : Prefix α ε} (h : Advances capacity quota p earlier next)
    (stop : ∀ s, retain capacity quota next first ≠ .ok (.yield s))
    (speculative : List (Outcome α ε)) :
    retainedPrefix capacity quota p (earlier ++ first :: speculative) =
      retainedPrefix capacity quota p (earlier ++ [first]) := by
  rw [retainedPrefix_append h, retainedPrefix_append h]
  cases hs : retain capacity quota next first with
  | error e => simp only [retainedPrefix, hs]
  | ok step =>
    cases step with
    | done s => simp only [retainedPrefix, hs]
    | yield s => exact (stop s hs).elim

/-- An earlier provider or resource failure is returned directly, never
replaced by the verdict of a later completed VM. -/
theorem firstFailure {p next : Prefix α ε} (h : Advances capacity quota p earlier next)
    (failure : retain capacity quota next first = .error cause) (rest : List (Outcome α ε)) :
    retainedPrefix capacity quota p (earlier ++ first :: rest) = .error cause := by
  rw [retainedPrefix_append h]
  simp only [retainedPrefix, failure]

abbrev Sample (α ε : Type) := Outcome α ε × Nat

private def completed (record : α) (observation : Json) (operations : Nat)
    (failure : Report ε) : Sample α ε :=
  (.ok ⟨record, observation, (NU8Compact.render observation).utf8ByteSize, rfl, failure⟩, operations)

private def failed (e : CollectFailure) (operations : Nat := 0) : Sample α ε := (.error e, operations)

/-- The worker supplies an input outcome and observed count, never the
stopping flag or retention debit. An uncaught exception has no transcript. -/
def entry (sample : Sample α ε) : NU8ParallelPool.Entry (Outcome α ε) :=
  match sample with
  | (.ok row, operations) =>
    { value := .ok row, status := if row.failure.isSome then "rejected" else "ok"
      observation := row.observation, operations, stop := row.failure.isSome, retainedBytes := row.bytes }
  | (.error e, operations) =>
    { value := .error e, observation := .null, operations, stop := true
      status := match e with
        | .operational _ | .oldResource _ => "operational"
        | .provider _ | .oldPlan _ => "provider" }

def normalize : Except IO.Error (Sample α ε) → Sample α ε
  | .ok row => row
  | .error _ => failed (.operational "parallel worker")

def invoke (work : IO (Sample α ε)) : IO (NU8ParallelPool.Entry (Outcome α ε)) := do
  return entry (normalize (← work.toBaseIO))

private def report (site : Nat × Nat) (verdict : Except ε β) : Report ε :=
  match verdict with
  | .error e => some (site.1, site.2, e)
  | .ok _ => none

private def legacySite (j : Legacy.Job) : Nat × Nat := (j.occurrence, j.context.inputIndex)
private def pqSite (j : PQ.Job) : Nat × Nat := (j.occurrence, j.index)
private def oldSite (j : OldScript.Job) : Nat × Nat := (j.occurrence, j.input)

private def scriptError (backend : ScriptBackend.Backend) (fallback : String) (e : IO.Error) :
    IO CollectFailure := do
  let some fault ← backend.takeFailure | return .provider s!"{fallback}: {e}"
  return match NU8PolicyProviders.scriptFailure fault with
  | .operational detail => .operational detail
  | .provider detail => .provider detail

private def mark (observed : IO.Ref Nat) (n : Nat) : IO Unit := do
  observed.set n

/-- The ordinal gives the number of completed events before an interrupted
call, including local attempts. It cannot change which reply is consumed. -/
private def tracked (observed : IO.Ref Nat) (answer : Nat → VM.Event → IO VM.Event)
    (ordinal : Nat) (event : VM.Event) : IO VM.Event := do
  mark observed ordinal
  answer ordinal event

def driveLegacy (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (input : Legacy.Job) (observed : IO.Ref Nat) :=
  ScriptTrace.drive (tracked observed (V7LegacyProbe.answer backend id job input)) (Legacy.program input)

def driveOld (backend : ScriptBackend.Backend) (identity : Json) (job : Nat)
    (input : OldScript.Job) (observed : IO.Ref Nat) :=
  ScriptTrace.drive (tracked observed (NU8OldScript.answer backend identity job input)) (OldScript.program input)

private theorem tracked_reply {observed answer ordinal event world reply after}
    (ran : tracked observed answer ordinal event world = .ok reply after) :
    ∃ entered, answer ordinal event entered = .ok reply after := by
  change EST.bind (mark observed ordinal) _ world = _ at ran
  cases h : mark observed ordinal world with
  | error e w => simp only [EST.bind, h] at ran; cases ran
  | ok _ w => exact ⟨w, by simpa only [EST.bind, h] using ran⟩

private theorem tracked_associated (observed : IO.Ref Nat) {answer}
    (assoc : NU8ScriptDrive.Associated answer) : NU8ScriptDrive.Associated (tracked observed answer) := by
  constructor
  · intro n s a input world reply after ran
    obtain ⟨entered, read⟩ := tracked_reply ran
    exact assoc.1 n s a input entered reply after read
  · intro n trial world reply after ran
    obtain ⟨entered, read⟩ := tracked_reply ran
    exact assoc.2 n trial entered reply after read

private theorem script_continuation {answer program world events verdict after}
    (assoc : NU8ScriptDrive.Associated answer)
    (ran : ScriptTrace.drive answer program #[] world = .ok (events, verdict) after) :
    VM.Runs program events verdict := by
  obtain ⟨_, trace⟩ := NU8ScriptDrive.trace answer program #[] world
  rw [ran] at trace
  have outcome := trace.outcome assoc
  cases outcome with
  | finished run => simpa only [Array.toList_empty, List.nil_append] using run

/-- The maintained IO driver follows each actual reply, also on the
completed path of a negative legacy VM. Association is a provider premise,
not a premise that the driver picked any given continuation. -/
theorem legacyContinuation {backend id job input observed world events verdict after}
    (assoc : NU8LegacyWork.Associated backend)
    (ran : driveLegacy backend id job input observed world = .ok (events, verdict) after) :
    VM.Runs (Legacy.program input) events verdict :=
  script_continuation (tracked_associated observed (NU8LegacyWork.legacy_associated backend assoc id job input)) ran

theorem oldContinuation {backend identity job input observed world events verdict after}
    (assoc : NU8LegacyWork.Associated backend)
    (ran : driveOld backend identity job input observed world = .ok (events, verdict) after) :
    VM.Runs (OldScript.program input) events verdict :=
  script_continuation (tracked_associated observed (NU8LegacyWork.old_associated backend assoc identity job input)) ran

/-- An isolated lazy pipe and fault slot per input. -/
private def scriptTask (path fallback : String)
    (drive : ScriptBackend.Backend → IO.Ref Nat → IO (List VM.Event × Except VM.Failure Unit))
    (render : List VM.Event → Nat → Except VM.Failure Unit → Sample α ε) :
    IO (Sample α ε) := do
  let observed ← IO.mkRef 0
  let run : IO _ := do
    let backend ← ScriptBackend.Backend.create path
    try
      let (events, verdict) ← drive backend observed
      let count := events.length
      observed.set count
      return render events count verdict
    catch e => return failed (← scriptError backend fallback e) (← observed.get)
    finally backend.stop
  try run catch e => return failed (.provider s!"{fallback}: {e}") (← observed.get)

def legacySample (path id : String) (job : Nat) (input : Legacy.Job) :
    IO (Sample Legacy.Record VM.Failure) :=
  scriptTask path "legacy-provider" (fun b => driveLegacy b id job input)
    fun events count verdict =>
      let record : Legacy.Record := ⟨input, events⟩
      completed record (V7LegacyProbe.render record verdict) count (report (legacySite input) verdict)

private def pqError : String → CollectFailure
  | "limit" => .operational "script resource: PQ representation limit"
  | "timeout" => .operational "script timeout: PQ provider"
  | "capability" => .operational "script capability: PQ provider"
  | e => .provider e

def drivePQ (backend : V7PQ.Backend) (id : String) (session : PQ.Session)
    (input : PQ.Job) (opened : PQ.VM.Input) :=
  (V7PQ.drive backend id (PQ.header session input opened.body.data) (PQ.program input opened)).run

/-- A completed PQ run is the receipt-indexed path of the actual job
program. In particular a nonempty invalid signature selects the real
negative continuation, not a preselected verification inventory. -/
theorem pqContinuation {backend id session input opened world calls verdict after}
    (ran : drivePQ backend id session input opened world = .ok (.ok (calls, verdict)) after) :
    PQ.VM.Runs (PQ.program input opened) (calls.map PQ.Receipt.event) verdict := by
  obtain ⟨events, stop, trace⟩ := NU8PQDrive.driveRun_exists backend id
    (PQ.header session input opened.body.data) (PQ.program input opened) #[] world
  have ⟨path, receipts, _⟩ := NU8PQDrive.driveRun_success trace ran
  simpa [receipts, V7PQ.receipt, Function.comp_def] using path

def pqSample (backend : V7PQ.Backend) (id : String) (session : PQ.Session) (input : PQ.Job) :
    IO (Sample PQ.Record PQ.VM.Failure) := do
  try
    match PQ.VM.parse input.script input.commitment with
    | .error e =>
      let phase := if e == .commitment then "commitment" else "parse"
      let detail := V7PQ.Diagnosis.json ⟨e, phase, none⟩
      let record : PQ.Record := ⟨input, none, []⟩
      return completed record (V7PQ.render record (some detail)) 0 (some (input.occurrence, input.index, e))
    | .ok opened =>
      let body := opened.body.data
      let outcome ← drivePQ backend id session input opened
      match outcome with
      -- This driver does not return a partial trace on exchange failure.
      | .error e => return failed (pqError e)
      | .ok (calls, verdict) =>
        let count := calls.length
        let detail ← match verdict with
          | .ok _ => pure none
          | .error e =>
            let some d := V7PQ.diagnose input opened (calls.map PQ.Receipt.event) e
              | return failed (.provider "driver") count
            pure (some d.json)
        let record : PQ.Record := ⟨input, some body, calls⟩
        return completed record (V7PQ.render record detail) count (report (pqSite input) verdict)
  catch e => return failed (.provider s!"legacy-provider: {e}")

def oldSample (path : String) (identity : Json) (job : Nat) (input : OldScript.Job) :
    IO (Sample OldScript.Record VM.Failure) :=
  scriptTask path "old-script-provider" (fun b => driveOld b identity job input)
    fun events count verdict =>
      let record : OldScript.Record := ⟨input.occurrence, input.input, events⟩
      completed record (NU8OldScript.observation events) count (report (oldSite input) verdict)

def legacyTask (path id : String) (job : Nat) (input : Legacy.Job) :=
  invoke (legacySample path id job input)

def pqTask (backend : V7PQ.Backend) (id : String) (session : PQ.Session) (input : PQ.Job) :=
  invoke (pqSample backend id session input)

def oldTask (path : String) (identity : Json) (job : Nat) (input : OldScript.Job) :=
  invoke (oldSample path identity job input)

def legacyPrefix (outcomes : List (Outcome Legacy.Record VM.Failure)) :
    Except CollectFailure V7LegacyProbe.Attempt :=
  (retainedPrefix V7LegacyProbe.maxBytes (.operational "script resource: legacy transcript limit") {} outcomes)
    |>.map fun p => ⟨p.records.toList, p.observations, p.failure⟩

def pqPrefix (outcomes : List (Outcome PQ.Record PQ.VM.Failure)) :
    Except CollectFailure V7PQ.Attempt :=
  (retainedPrefix V7PQ.maxBytes (pqError "limit") {} outcomes)
    |>.map fun p => ⟨p.records.toList, p.observations, p.failure⟩

def oldPrefix (binding : Legacy.Binding) (capacity : Nat) (outcomes : List (Outcome OldScript.Record VM.Failure)) :
    Except CollectFailure OldScript.Transcript :=
  (retainedPrefix capacity (.oldResource "script resource: old-script transcript limit") {} outcomes)
    |>.map fun p => ⟨binding, p.records.toList⟩

private def family (pool : NU8ParallelPool.Pool) (name : String) (capacity : Nat)
    (jobs : List j) (site : j → Nat × Nat) (work : j → IO (NU8ParallelPool.Entry (Outcome α ε)))
    (fold : List (Outcome α ε) → Except CollectFailure β) : ExceptT CollectFailure IO β :=
  ExceptT.mk do
    match ← NU8ParallelPool.run pool name jobs site work capacity with
    | .error e => return .error (.operational e)
    | .ok outcomes => return fold outcomes

/-- Families drain in serial order. A semantic negative stops its family's
transcript but does not bypass the later collectors: the existing transparent
check, not this scheduler, determines the verdict once all three collect. -/
def collect (pool : NU8ParallelPool.Pool) (backends : NU8PolicyProviders.Backends) (identity : String)
    (sourceIdentity : Json) (p : Policy.Prepared) (oldLimit : Nat) : IO (Except CollectFailure Collected) :=
  (do
    let path := backends.legacy.path
    let job := p.request.parameters.job
    let binding := Legacy.binding p.flight.context.profile p.request
    let session : PQ.Session := ⟨binding, backends.pq.identity⟩
    let legacyAttempt ← family pool "legacy" V7LegacyProbe.maxBytes
      (Legacy.jobs p.proposal) legacySite (legacyTask path identity job) legacyPrefix
    let pqAttempt ← family pool "pq" V7PQ.maxBytes
      (PQ.jobs p.proposal) pqSite (pqTask backends.pq identity session) pqPrefix
    let oldJobs ← match OldScript.plan p with
      | .error e => throw (.oldPlan e)
      | .ok jobs => pure jobs
    let old ← family pool "old" oldLimit oldJobs oldSite (oldTask path sourceIdentity job) (oldPrefix binding oldLimit)
    let legacy : Legacy.Transcript := ⟨binding, legacyAttempt.records⟩
    let pqTranscript : PQ.Transcript := ⟨session, pqAttempt.records⟩
    let observations : NU8PolicyProviders.Collected := ⟨legacy, pqTranscript, legacyAttempt, pqAttempt⟩
    return ⟨identity, sourceIdentity, session.build, ⟨legacy, pqTranscript⟩, old, observations⟩ :
    ExceptT CollectFailure IO Collected).run

end Zcash.Runtime.NU8ParallelVM
