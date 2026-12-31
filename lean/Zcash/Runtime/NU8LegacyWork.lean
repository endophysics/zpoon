module

import all Zcash.Runtime.V7LegacyDriver
import all Zcash.Runtime.NU8OldScript
import all Init.System.ST
import all Zcash.Runtime.NU8ScriptDrive
import all Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Runtime.NU8ScriptDrive
public import Zcash.Runtime.V7LegacyDriver
public import Zcash.Runtime.NU8OldScript
public import Zcash.Runtime.NU8ScriptBackendProofs

public section

namespace Zcash.Runtime.NU8LegacyWork

open Lean Zcash.Pools.Transparent.Script
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Resources
open Zcash.Runtime.Historical

def legacyCall (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (input : Authorization.Legacy.Job) : Nat → VM.Event → IO VM.Event :=
  V7LegacyProbe.answer backend id job input

def oldCall (backend : ScriptBackend.Backend) (identity : Json) (job : Nat)
    (input : Acceptance.OldScript.Job) : Nat → VM.Event → IO VM.Event :=
  NU8OldScript.answer backend identity job input

/-- Only unowned operations need a provider shape/width premise. -/
abbrev Associated := NU8ScriptBackend.ResidualAssociation

theorem legacy_hash {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {id job input n s a bytes world answer nextWorld}
    (reply : legacyCall backend id job input n (.hash s a bytes .empty) world = .ok answer nextWorld) :
    ∃ output, answer = .hash s a bytes output ∧ output.size = a.width ∧
      Authorization.Legacy.scriptEventCheck backend.script answer = true :=
  NU8ScriptBackend.hash_reply assoc reply

/-- The selected message is passed to the actual primitive before the input
resumes. There is no transcript-supplied digest in this step. -/
theorem legacy_verify {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {id job input n trial world answer nextWorld}
    (reply : legacyCall backend id job input n (.verify trial .empty false) world = .ok answer nextWorld) :
    ∃ valid, answer = .verify trial input.message.val valid ∧
      Authorization.Legacy.scriptEventCheck backend.script answer = true :=
  NU8ScriptBackend.verify_reply assoc input.message.property reply

theorem legacy_associated (backend : ScriptBackend.Backend) (assoc : Associated backend)
    (id : String) (job : Nat) (input : Authorization.Legacy.Job) :
    NU8ScriptDrive.Associated (legacyCall backend id job input) := by
  constructor
  · intro n s a bytes world answer nextWorld reply
    obtain ⟨output, same, width, _⟩ := legacy_hash assoc reply
    exact ⟨output, same, width⟩
  · intro n trial world answer nextWorld reply
    obtain ⟨valid, same, _⟩ := legacy_verify assoc reply
    exact ⟨input.message.val, valid, same, input.message.property⟩

private theorem refuse_ne_ok (backend : ScriptBackend.Backend) (kind : ScriptBackend.FailureKind)
    (detail : String) (world nextWorld : NU8ScriptDrive.World) (answer : VM.Event) :
    backend.refuse kind detail world ≠ .ok answer nextWorld := by
  unfold ScriptBackend.Backend.refuse ScriptBackend.failure
  change EST.bind _ _ _ ≠ _
  simp only [EST.bind]
  split
  · change EST.throw _ _ ≠ _
    intro h
    cases h
  · intro h
    cases h

theorem old_hash {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {identity job input n s a bytes world answer nextWorld}
    (reply : oldCall backend identity job input n (.hash s a bytes .empty) world = .ok answer nextWorld) :
    ∃ output, answer = .hash s a bytes output ∧ output.size = a.width ∧
      Authorization.Legacy.scriptEventCheck backend.script answer = true :=
  NU8ScriptBackend.hash_reply assoc reply

/-- An old-format verification has already evaluated its own dynamic demand.
The exact original signing job, previous outputs, trial and event ordinal
are inputs to that successful computation, even when its answer is false. -/
theorem old_verify {backend : ScriptBackend.Backend} (assoc : Associated backend)
    {identity job input n trial world answer nextWorld}
    (reply : oldCall backend identity job input n (.verify trial .empty false) world = .ok answer nextWorld) :
    ∃ digest valid w,
      Zcash.Validation.Historical.ScriptDigest.messageM ScriptBackend.Backend.localBlake job input.occurrence
        input.signing input.previous input.input n trial true world = .ok (.ok (.ready digest)) w ∧
      answer = .verify trial digest.val valid ∧ Authorization.Legacy.scriptEventCheck backend.script answer = true := by
  simp only [oldCall, NU8OldScript.answer] at reply
  change EST.bind _ _ _ = _ at reply
  simp only [EST.bind] at reply
  cases h : Zcash.Validation.Historical.ScriptDigest.messageM ScriptBackend.Backend.localBlake
    job input.occurrence input.signing input.previous input.input n trial true world with
  | error e w => simp only [h] at reply; cases reply
  | ok demand w =>
    simp only [h] at reply
    cases demand with
    | error e =>
      cases e with
      | suffix | message | discrepancy =>
        change EST.throw _ _ = _ at reply
        cases reply
      | zip e =>
        cases e with
        | batch e =>
          cases e <;> first
            | exact False.elim (refuse_ne_ok _ _ _ _ _ _ reply)
            | (change EST.throw _ _ = _ at reply; cases reply)
        | contextV3 | contextV4 | finalCardinality =>
          change EST.throw _ _ = _ at reply
          cases reply
      | schedule e =>
        cases e with
        | batch e =>
          cases e <;> first
            | exact False.elim (refuse_ne_ok _ _ _ _ _ _ reply)
            | (change EST.throw _ _ = _ at reply; cases reply)
        | schedule =>
          change EST.throw _ _ = _ at reply
          cases reply
    | ok demand =>
      cases demand with
      | sha256d bytes =>
        change EST.throw _ _ = _ at reply
        cases reply
      | ready digest =>
        obtain ⟨valid,same,good⟩ := NU8ScriptBackend.verify_reply assoc digest.property reply
        exact ⟨digest,valid,w,rfl,same,good⟩

theorem old_associated (backend : ScriptBackend.Backend) (assoc : Associated backend)
    (identity : Json) (job : Nat) (input : Acceptance.OldScript.Job) :
    NU8ScriptDrive.Associated (oldCall backend identity job input) := by
  constructor
  · intro n s a bytes world answer nextWorld reply
    obtain ⟨output, same, width, _⟩ := old_hash assoc reply
    exact ⟨output, same, width⟩
  · intro n trial world answer nextWorld reply
    obtain ⟨digest, valid, _, _, same, _⟩ := old_verify assoc reply
    exact ⟨digest.val, valid, same, digest.property⟩

/-- An entered legacy job, including an aborted call, has a bounded cost on
exactly the event sequence encountered by the maintained IO driver. -/
theorem legacy_job (prim : VM.Primitives) (backend : ScriptBackend.Backend)
    (assoc : Associated backend) (id : String) (job : Nat)
    (input : Authorization.Legacy.Job) (world : NU8ScriptDrive.World) :
    ∃ es waiting cost,
      NU8ScriptDrive.Trace (legacyCall backend id job input)
        (Authorization.Legacy.program input) #[] world
        (ScriptTrace.drive (legacyCall backend id job input)
          (Authorization.Legacy.program input) #[] world) es ∧
      Collector.LegacyVisit input es waiting cost ∧
      Collector.Below cost (Collector.legacyLimit input) :=
  NU8ScriptDrive.legacy_visit prim _ (legacy_associated backend assoc id job input) input world

/-- An entered old job charges the whole selected signing tree on an
interrupted message, as a conservative local-work envelope. -/
theorem old_job (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    (backend : ScriptBackend.Backend) (assoc : Associated backend)
    (identity : Json) (job : Nat) (input : Acceptance.OldScript.Job)
    (world : NU8ScriptDrive.World) :
    ∃ es waiting cost,
      NU8ScriptDrive.Trace (oldCall backend identity job input)
        (Acceptance.OldScript.program input) #[] world
        (ScriptTrace.drive (oldCall backend identity job input)
          (Acceptance.OldScript.program input) #[] world) es ∧
      Collector.OldVisit input es waiting cost ∧
      Collector.Below cost (Collector.oldLimit input) :=
  NU8ScriptDrive.old_visit prim digest _ (old_associated backend assoc identity job input) input world

inductive LegacyStep (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (input : Authorization.Legacy.Job) (world : NU8ScriptDrive.World) :
    EST.Out IO.Error IO.RealWorld (List VM.Event × Except VM.Failure Unit) → Prop where
  | finished (trace : NU8ScriptDrive.Trace (legacyCall backend id job input)
      (Authorization.Legacy.program input) #[] world (.ok (es, verdict) nextWorld) es)
      (visit : Collector.LegacyVisit input es false cost) :
      LegacyStep backend id job input world (.ok (es, verdict) nextWorld)
  | interrupted (trace : NU8ScriptDrive.Trace (legacyCall backend id job input)
      (Authorization.Legacy.program input) #[] world (.error error nextWorld) es)
      (visit : Collector.LegacyVisit input es true cost) :
      LegacyStep backend id job input world (.error error nextWorld)

theorem legacy_step (prim : VM.Primitives) (backend : ScriptBackend.Backend)
    (assoc : Associated backend) (id job input world) :
    LegacyStep backend id job input world
      (ScriptTrace.drive (legacyCall backend id job input) (Authorization.Legacy.program input) #[] world) := by
  obtain ⟨es, path⟩ := NU8ScriptDrive.trace (legacyCall backend id job input)
    (Authorization.Legacy.program input) #[] world
  generalize eq : ScriptTrace.drive (legacyCall backend id job input)
    (Authorization.Legacy.program input) #[] world = result at path ⊢
  have outcome := path.outcome (legacy_associated backend assoc id job input)
  cases outcome with
  | finished run =>
    simp only [List.nil_append] at path ⊢
    obtain ⟨_, counted, _, _, _⟩ := LegacyWalk.legacy_complete_trace run
    exact .finished path (.finished run counted)
  | interrupted cut pending =>
    obtain ⟨_, counted, _⟩ := LegacyWalk.legacy_pending_trace input prim cut pending
    exact .interrupted path (.suspended counted)

inductive OldStep (backend : ScriptBackend.Backend) (identity : Json) (job : Nat)
    (input : Acceptance.OldScript.Job) (world : NU8ScriptDrive.World) :
    EST.Out IO.Error IO.RealWorld (List VM.Event × Except VM.Failure Unit) → Prop where
  | finished (trace : NU8ScriptDrive.Trace (oldCall backend identity job input)
      (Acceptance.OldScript.program input) #[] world (.ok (es, verdict) nextWorld) es)
      (visit : Collector.OldVisit input es false cost) :
      OldStep backend identity job input world (.ok (es, verdict) nextWorld)
  | interrupted (trace : NU8ScriptDrive.Trace (oldCall backend identity job input)
      (Acceptance.OldScript.program input) #[] world (.error error nextWorld) es)
      (visit : Collector.OldVisit input es true cost) :
      OldStep backend identity job input world (.error error nextWorld)

theorem old_step (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    (backend : ScriptBackend.Backend) (assoc : Associated backend) (identity job input world) :
    OldStep backend identity job input world
      (ScriptTrace.drive (oldCall backend identity job input) (Acceptance.OldScript.program input) #[] world) := by
  obtain ⟨es, path⟩ := NU8ScriptDrive.trace (oldCall backend identity job input)
    (Acceptance.OldScript.program input) #[] world
  generalize eq : ScriptTrace.drive (oldCall backend identity job input)
    (Acceptance.OldScript.program input) #[] world = result at path ⊢
  have outcome := path.outcome (old_associated backend assoc identity job input)
  cases outcome with
  | finished run =>
    simp only [List.nil_append] at path ⊢
    obtain ⟨_, counted, _, _, _⟩ := LegacyWalk.old_complete_trace input digest run
    exact .finished path (.finished run counted)
  | interrupted cut pending =>
    obtain ⟨_, counted, _⟩ := LegacyWalk.old_pending_trace input digest prim cut pending
    cases pending with
    | hash => exact .interrupted path (.suspended counted .hash)
    | verify => exact .interrupted path (.suspended counted .verify)

/-- The ordered local loop: every constructor enters the next inventory job,
threads the real IO world through its driver, and performs the maintained
retention and semantic-stop tests before permitting another entry. -/
inductive LegacyLoop (backend : ScriptBackend.Backend) (id : String) (job : Nat) :
    List Authorization.Legacy.Job → Array Authorization.Legacy.Record → Array Json →
      Nat → Option (Nat × Nat × VM.Failure) → NU8ScriptDrive.World →
      EST.Out IO.Error IO.RealWorld (Option V7LegacyProbe.Attempt) → Collector.Cost → Prop where
  | done : LegacyLoop backend id job [] records observations bytes reported world
      (.ok (some ⟨records.toList, observations, reported⟩) world) Collector.zero
  | interrupted
      (trace : NU8ScriptDrive.Trace (legacyCall backend id job input)
        (Authorization.Legacy.program input) #[] world (.error error nextWorld) es)
      (visit : Collector.LegacyVisit input es true cost) :
      LegacyLoop backend id job (input :: rest) records observations bytes reported world
        (.error error nextWorld) cost
  | refused
      (trace : NU8ScriptDrive.Trace (legacyCall backend id job input)
        (Authorization.Legacy.program input) #[] world (.ok (es, verdict) nextWorld) es)
      (visit : Collector.LegacyVisit input es false cost)
      (refuse : NU8Framing.retain V7LegacyProbe.maxBytes bytes
        (V7LegacyProbe.render ⟨input, es⟩ verdict) = none) :
      LegacyLoop backend id job (input :: rest) records observations bytes reported world
        (.ok none nextWorld) cost
  | semantic
      (trace : NU8ScriptDrive.Trace (legacyCall backend id job input)
        (Authorization.Legacy.program input) #[] world (.ok (es, .error reason) nextWorld) es)
      (visit : Collector.LegacyVisit input es false cost)
      (retain : NU8Framing.retain V7LegacyProbe.maxBytes bytes
        (V7LegacyProbe.render ⟨input, es⟩ (.error reason)) = some nextBytes) :
      LegacyLoop backend id job (input :: rest) records observations bytes reported world
        (.ok (some ⟨(records.push ⟨input, es⟩).toList,
          NU8Framing.observe bytes nextBytes observations (V7LegacyProbe.render ⟨input, es⟩ (.error reason)),
          some (input.occurrence, input.context.inputIndex, reason)⟩) nextWorld) cost
  | next
      (trace : NU8ScriptDrive.Trace (legacyCall backend id job input)
        (Authorization.Legacy.program input) #[] world (.ok (es, .ok ()) nextWorld) es)
      (visit : Collector.LegacyVisit input es false cost)
      (retain : NU8Framing.retain V7LegacyProbe.maxBytes bytes
        (V7LegacyProbe.render ⟨input, es⟩ (.ok ())) = some nextBytes)
      (tail : LegacyLoop backend id job rest (records.push ⟨input, es⟩)
        (NU8Framing.observe bytes nextBytes observations (V7LegacyProbe.render ⟨input, es⟩ (.ok ()))) nextBytes
        reported nextWorld result other) :
      LegacyLoop backend id job (input :: rest) records observations bytes reported world
        result (Collector.add cost other)

private def legacyFor (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (jobs : List Authorization.Legacy.Job) (initialRecords : Array Authorization.Legacy.Record)
    (initialObservations : Array Json) (initialBytes : Nat)
    (initialReported : Option (Nat × Nat × VM.Failure)) : IO (Option V7LegacyProbe.Attempt) := do
  let mut records := initialRecords
  let mut observations := initialObservations
  let mut bytes := initialBytes
  let mut reported := initialReported
  for input in jobs do
    let (events, result) ← ScriptTrace.drive (legacyCall backend id job input)
      (Authorization.Legacy.program input)
    let record : Authorization.Legacy.Record := ⟨input, events⟩
    let observation := V7LegacyProbe.render record result
    let some next := NU8Framing.retain V7LegacyProbe.maxBytes bytes observation | return none
    observations := NU8Framing.observe bytes next observations observation
    bytes := next
    records := records.push record
    if let .error reason := result then
      reported := some (input.occurrence, input.context.inputIndex, reason)
      break
  return some ⟨records.toList, observations, reported⟩

private theorem legacyFor_collect (backend id job out) :
    legacyFor backend id job (Authorization.Legacy.jobs out) #[] #[] 0 none =
      V7LegacyProbe.collect backend id job out := by
  rfl

/-- Proof-side structural erasure of the loop, retaining the actual driver
calls and their IO outcomes. -/
def legacyExec (backend : ScriptBackend.Backend) (id : String) (job : Nat) :
    List Authorization.Legacy.Job → Array Authorization.Legacy.Record → Array Json →
      Nat → Option (Nat × Nat × VM.Failure) → NU8ScriptDrive.World →
      EST.Out IO.Error IO.RealWorld (Option V7LegacyProbe.Attempt)
  | [], records, observations, _, reported, world =>
      .ok (some ⟨records.toList, observations, reported⟩) world
  | input :: rest, records, observations, bytes, reported, world =>
      match ScriptTrace.drive (legacyCall backend id job input) (Authorization.Legacy.program input) #[] world with
      | .error error nextWorld => .error error nextWorld
      | .ok (es, verdict) nextWorld =>
        let record : Authorization.Legacy.Record := ⟨input, es⟩
        let observation := V7LegacyProbe.render record verdict
        match NU8Framing.retain V7LegacyProbe.maxBytes bytes observation with
        | none => .ok none nextWorld
        | some nextBytes =>
          let records := records.push record
          let observations := NU8Framing.observe bytes nextBytes observations observation
          match verdict with
          | .error reason =>
            .ok (some ⟨records.toList, observations,
              some (input.occurrence, input.context.inputIndex, reason)⟩) nextWorld
          | .ok () => legacyExec backend id job rest records observations nextBytes reported nextWorld

private theorem legacyFor_eq_exec (backend id job jobs records observations bytes reported world) :
    legacyFor backend id job jobs records observations bytes reported world =
      legacyExec backend id job jobs records observations bytes reported world := by
  induction jobs generalizing records observations bytes reported world with
  | nil => rfl
  | cons input rest ih =>
    simp only [legacyFor, legacyExec, List.forIn_cons]
    change EST.bind (EST.bind (EST.bind _ _) _) _ _ = _
    simp only [EST.bind]
    cases h : ScriptTrace.drive (legacyCall backend id job input)
      (Authorization.Legacy.program input) #[] world with
    | error e nextWorld => simp only
    | ok pair nextWorld =>
      rcases pair with ⟨es, verdict⟩
      simp only
      cases verdict with
      | error reason =>
        cases keep : NU8Framing.retain V7LegacyProbe.maxBytes bytes
          (V7LegacyProbe.render ⟨input, es⟩ (.error reason)) <;> simp only <;> rfl
      | ok value =>
        cases value
        cases keep : NU8Framing.retain V7LegacyProbe.maxBytes bytes
          (V7LegacyProbe.render ⟨input, es⟩ (.ok ())) with
        | none => simp only; rfl
        | some nextBytes =>
          simp only
          change legacyFor backend id job rest _ _ _ _ _ = _
          exact ih _ _ _ _ _

theorem LegacyLoop.erases {backend id job jobs records observations bytes reported world result cost}
    (run : LegacyLoop backend id job jobs records observations bytes reported world result cost) :
    legacyExec backend id job jobs records observations bytes reported world = result := by
  induction run with
  | done => rfl
  | interrupted trace visit => simp [legacyExec, trace.erases]
  | refused trace visit retain => simp [legacyExec, trace.erases, retain]
  | semantic trace visit retain => simp [legacyExec, trace.erases, retain]
  | next trace visit retain tail ih => simp [legacyExec, trace.erases, retain, ih]

theorem legacyLoop_exists (prim : VM.Primitives) (backend : ScriptBackend.Backend)
    (assoc : Associated backend) (id : String) (job : Nat)
    (jobs : List Authorization.Legacy.Job) (records : Array Authorization.Legacy.Record)
    (observations : Array Json) (bytes : Nat) (reported : Option (Nat × Nat × VM.Failure))
    (world : NU8ScriptDrive.World) :
    ∃ result cost, LegacyLoop backend id job jobs records observations bytes reported world result cost := by
  induction jobs generalizing records observations bytes reported world with
  | nil => exact ⟨_, _, .done⟩
  | cons input rest ih =>
    have step := legacy_step prim backend assoc id job input world
    generalize eq : ScriptTrace.drive (legacyCall backend id job input)
      (Authorization.Legacy.program input) #[] world = result at step
    cases step with
    | interrupted trace visit => exact ⟨_, _, .interrupted trace visit⟩
    | @finished es verdict nextWorld cost trace visit =>
      cases keep : NU8Framing.retain V7LegacyProbe.maxBytes bytes
          (V7LegacyProbe.render ⟨input, es⟩ verdict) with
      | none => exact ⟨_, _, .refused trace visit keep⟩
      | some nextBytes =>
        cases verdict with
        | error reason => exact ⟨_, _, .semantic trace visit keep⟩
        | ok value =>
          cases value
          obtain ⟨_, _, tail⟩ := ih (records.push ⟨input, es⟩)
            (NU8Framing.observe bytes nextBytes observations (V7LegacyProbe.render ⟨input, es⟩ (.ok ())))
            nextBytes reported nextWorld
          exact ⟨_, _, .next trace visit keep tail⟩

theorem legacyLoop_bound (prim : VM.Primitives)
    {backend id job jobs records observations bytes reported world result cost}
    (run : LegacyLoop backend id job jobs records observations bytes reported world result cost) :
    Collector.Below cost (Collector.total Collector.legacyLimit jobs) := by
  induction run with
  | done => exact fun _ => Nat.zero_le _
  | interrupted trace visit =>
    intro i
    exact Nat.le_trans (Collector.legacyBound prim visit i) (Nat.le_add_right ..)
  | refused trace visit retain =>
    intro i
    exact Nat.le_trans (Collector.legacyBound prim visit i) (Nat.le_add_right ..)
  | semantic trace visit retain =>
    intro i
    exact Nat.le_trans (Collector.legacyBound prim visit i) (Nat.le_add_right ..)
  | next trace visit retain tail ih => exact Collector.plus (Collector.legacyBound prim visit) ih

/-- Old-script jobs use the same world-sensitive discipline, but retain the
old transcript format and its own byte guard. -/
inductive OldLoop (backend : ScriptBackend.Backend) (identity : Json)
    (p : Policy.Prepared) (limit : Nat) :
    List Acceptance.OldScript.Job → List Acceptance.OldScript.Record → Nat →
      NU8ScriptDrive.World →
      EST.Out IO.Error IO.RealWorld (Except NU8OldScript.CollectFailure Acceptance.OldScript.Transcript) →
      Collector.Cost → Prop where
  | done : OldLoop backend identity p limit [] records bytes world
      (.ok (.ok ⟨Authorization.Legacy.binding p.flight.context.profile p.request, records.reverse⟩) world)
      Collector.zero
  | interrupted
      (trace : NU8ScriptDrive.Trace (oldCall backend identity p.request.parameters.job input)
        (Acceptance.OldScript.program input) #[] world (.error error nextWorld) es)
      (visit : Collector.OldVisit input es true cost) :
      OldLoop backend identity p limit (input :: rest) records bytes world (.error error nextWorld) cost
  | refused
      (trace : NU8ScriptDrive.Trace (oldCall backend identity p.request.parameters.job input)
        (Acceptance.OldScript.program input) #[] world (.ok (es, verdict) nextWorld) es)
      (visit : Collector.OldVisit input es false cost)
      (refuse : NU8Framing.retain limit bytes (NU8OldScript.observation es) = none) :
      OldLoop backend identity p limit (input :: rest) records bytes world
        (.ok (.error (.resource "old-script transcript limit")) nextWorld) cost
  | semantic
      (trace : NU8ScriptDrive.Trace (oldCall backend identity p.request.parameters.job input)
        (Acceptance.OldScript.program input) #[] world (.ok (es, .error reason) nextWorld) es)
      (visit : Collector.OldVisit input es false cost)
      (retain : NU8Framing.retain limit bytes (NU8OldScript.observation es) = some nextBytes) :
      OldLoop backend identity p limit (input :: rest) records bytes world
        (.ok (.ok ⟨Authorization.Legacy.binding p.flight.context.profile p.request,
          (⟨input.occurrence, input.input, es⟩ :: records).reverse⟩) nextWorld) cost
  | next
      (trace : NU8ScriptDrive.Trace (oldCall backend identity p.request.parameters.job input)
        (Acceptance.OldScript.program input) #[] world (.ok (es, .ok ()) nextWorld) es)
      (visit : Collector.OldVisit input es false cost)
      (retain : NU8Framing.retain limit bytes (NU8OldScript.observation es) = some nextBytes)
      (tail : OldLoop backend identity p limit rest (⟨input.occurrence, input.input, es⟩ :: records)
        nextBytes nextWorld result other) :
      OldLoop backend identity p limit (input :: rest) records bytes world result
        (Collector.add cost other)

private def oldFor (backend : ScriptBackend.Backend) (identity : Json) (p : Policy.Prepared)
    (limit : Nat) (jobs : List Acceptance.OldScript.Job)
    (initialRecords : List Acceptance.OldScript.Record) (initialBytes : Nat) :
    IO (Except NU8OldScript.CollectFailure Acceptance.OldScript.Transcript) := do
  let mut records := initialRecords
  let mut bytes := initialBytes
  for input in jobs do
    let (events, verdict) ← ScriptTrace.drive (oldCall backend identity p.request.parameters.job input)
      (Acceptance.OldScript.program input)
    let some next := NU8Framing.retain limit bytes (NU8OldScript.observation events)
      | return .error (.resource "old-script transcript limit")
    bytes := next
    records := ⟨input.occurrence, input.input, events⟩ :: records
    if let .error _ := verdict then break
  return .ok ⟨Authorization.Legacy.binding p.flight.context.profile p.request, records.reverse⟩

private theorem oldFor_collect (backend identity p limit jobs)
    (plan : Acceptance.OldScript.plan p = .ok jobs) :
    oldFor backend identity p limit jobs [] 0 = NU8OldScript.collect backend identity p limit := by
  simp only [NU8OldScript.collect, plan]
  funext world
  change _ = EST.bind _ _ world
  simp only [EST.bind]
  rfl

def oldExec (backend : ScriptBackend.Backend) (identity : Json) (p : Policy.Prepared)
    (limit : Nat) :
    List Acceptance.OldScript.Job → List Acceptance.OldScript.Record → Nat →
      NU8ScriptDrive.World →
      EST.Out IO.Error IO.RealWorld (Except NU8OldScript.CollectFailure Acceptance.OldScript.Transcript)
  | [], records, _, world =>
      .ok (.ok ⟨Authorization.Legacy.binding p.flight.context.profile p.request, records.reverse⟩) world
  | input :: rest, records, bytes, world =>
      match ScriptTrace.drive (oldCall backend identity p.request.parameters.job input)
          (Acceptance.OldScript.program input) #[] world with
      | .error error nextWorld => .error error nextWorld
      | .ok (es, verdict) nextWorld =>
        match NU8Framing.retain limit bytes (NU8OldScript.observation es) with
        | none => .ok (.error (.resource "old-script transcript limit")) nextWorld
        | some nextBytes =>
          let records := ⟨input.occurrence, input.input, es⟩ :: records
          match verdict with
          | .error _ => .ok (.ok ⟨Authorization.Legacy.binding p.flight.context.profile p.request,
              records.reverse⟩) nextWorld
          | .ok () => oldExec backend identity p limit rest records nextBytes nextWorld

private theorem oldFor_eq_exec (backend identity p limit jobs records bytes world) :
    oldFor backend identity p limit jobs records bytes world =
      oldExec backend identity p limit jobs records bytes world := by
  induction jobs generalizing records bytes world with
  | nil => rfl
  | cons input rest ih =>
    simp only [oldFor, oldExec, List.forIn_cons]
    change EST.bind (EST.bind (EST.bind _ _) _) _ _ = _
    simp only [EST.bind]
    cases h : ScriptTrace.drive (oldCall backend identity p.request.parameters.job input)
      (Acceptance.OldScript.program input) #[] world with
    | error e nextWorld => simp only
    | ok pair nextWorld =>
      rcases pair with ⟨es, verdict⟩
      simp only
      cases verdict with
      | error reason =>
        cases keep : NU8Framing.retain limit bytes (NU8OldScript.observation es) <;>
          simp only <;> rfl
      | ok value =>
        cases value
        cases keep : NU8Framing.retain limit bytes (NU8OldScript.observation es) with
        | none => simp only; rfl
        | some nextBytes =>
          simp only
          change oldFor backend identity p limit rest _ _ _ = _
          exact ih _ _ _

theorem OldLoop.erases {backend identity p limit jobs records bytes world result cost}
    (run : OldLoop backend identity p limit jobs records bytes world result cost) :
    oldExec backend identity p limit jobs records bytes world = result := by
  induction run with
  | done => rfl
  | interrupted trace visit => simp [oldExec, trace.erases]
  | refused trace visit retain => simp [oldExec, trace.erases, retain]
  | semantic trace visit retain => simp [oldExec, trace.erases, retain]
  | next trace visit retain tail ih => simp [oldExec, trace.erases, retain, ih]

theorem oldLoop_exists (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    (backend : ScriptBackend.Backend) (assoc : Associated backend)
    (identity : Json) (p : Policy.Prepared) (limit : Nat)
    (jobs : List Acceptance.OldScript.Job) (records : List Acceptance.OldScript.Record)
    (bytes : Nat) (world : NU8ScriptDrive.World) :
    ∃ result cost, OldLoop backend identity p limit jobs records bytes world result cost := by
  induction jobs generalizing records bytes world with
  | nil => exact ⟨_, _, .done⟩
  | cons input rest ih =>
    have step := old_step prim digest backend assoc identity p.request.parameters.job input world
    generalize eq : ScriptTrace.drive (oldCall backend identity p.request.parameters.job input)
      (Acceptance.OldScript.program input) #[] world = result at step
    cases step with
    | interrupted trace visit => exact ⟨_, _, .interrupted trace visit⟩
    | @finished es verdict nextWorld cost trace visit =>
      cases keep : NU8Framing.retain limit bytes (NU8OldScript.observation es) with
      | none => exact ⟨_, _, .refused trace visit keep⟩
      | some nextBytes =>
        cases verdict with
        | error reason => exact ⟨_, _, .semantic trace visit keep⟩
        | ok value =>
          cases value
          obtain ⟨_, _, tail⟩ := ih (⟨input.occurrence, input.input, es⟩ :: records)
            nextBytes nextWorld
          exact ⟨_, _, .next trace visit keep tail⟩

theorem oldLoop_bound (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    {backend identity p limit jobs records bytes world result cost}
    (run : OldLoop backend identity p limit jobs records bytes world result cost) :
    Collector.Below cost (Collector.total Collector.oldLimit jobs) := by
  induction run with
  | done => exact fun _ => Nat.zero_le _
  | interrupted trace visit =>
    intro i
    exact Nat.le_trans (Collector.oldBound prim digest visit i) (Nat.le_add_right ..)
  | refused trace visit retain =>
    intro i
    exact Nat.le_trans (Collector.oldBound prim digest visit i) (Nat.le_add_right ..)
  | semantic trace visit retain =>
    intro i
    exact Nat.le_trans (Collector.oldBound prim digest visit i) (Nat.le_add_right ..)
  | next trace visit retain tail ih => exact Collector.plus (Collector.oldBound prim digest visit) ih

/-- The measured legacy traversal has exactly the maintained collector's
result, including any exception and post-world. -/
def Legacy (backend : ScriptBackend.Backend) (id : String) (job : Nat)
    (out : Coins.Proposal) (world : NU8ScriptDrive.World) (cost : Collector.Cost) : Prop :=
  LegacyLoop backend id job (Authorization.Legacy.jobs out) #[] #[] 0 none world
    (V7LegacyProbe.collect backend id job out world) cost

theorem legacy_bound (prim : VM.Primitives) (backend : ScriptBackend.Backend)
    (assoc : Associated backend) (id : String) (job : Nat) (out : Coins.Proposal)
    (world : NU8ScriptDrive.World) :
    ∃ cost, Legacy backend id job out world cost ∧
      Collector.Below cost (Collector.total Collector.legacyLimit (Authorization.Legacy.jobs out)) := by
  obtain ⟨result, cost, run⟩ := legacyLoop_exists prim backend assoc id job
    (Authorization.Legacy.jobs out) #[] #[] 0 none world
  have eq : V7LegacyProbe.collect backend id job out world = result :=
    (congrFun (legacyFor_collect backend id job out).symm world).trans
      ((legacyFor_eq_exec backend id job _ _ _ _ _ _).trans run.erases)
  refine ⟨cost, ?_, legacyLoop_bound prim run⟩
  change LegacyLoop backend id job (Authorization.Legacy.jobs out) #[] #[] 0 none world
    (V7LegacyProbe.collect backend id job out world) cost
  exact eq.symm ▸ run

private def completionDigest : Zcash.Primitives.Blake2b256.Digest :=
  Zcash.Primitives.Blake2b256.zero

/-- Failed planning enters no job; otherwise the loop is indexed by the
actual ordered plan and exact collector outcome. -/
def Old (backend : ScriptBackend.Backend) (identity : Json) (p : Policy.Prepared)
    (limit : Nat) (world : NU8ScriptDrive.World) (cost : Collector.Cost) : Prop :=
  match Acceptance.OldScript.plan p with
  | .error e => cost = Collector.zero ∧ NU8OldScript.collect backend identity p limit world =
      .ok (.error (.plan e)) world
  | .ok jobs => OldLoop backend identity p limit jobs [] 0 world
      (NU8OldScript.collect backend identity p limit world) cost

theorem old_bound (prim : VM.Primitives) (backend : ScriptBackend.Backend)
    (assoc : Associated backend) (identity : Json) (p : Policy.Prepared) (limit : Nat)
    (world : NU8ScriptDrive.World) :
    ∃ cost, Old backend identity p limit world cost ∧
      Collector.Below cost (Collector.total Collector.oldLimit (Collector.oldJobs p)) := by
  cases plan : Acceptance.OldScript.plan p with
  | error e =>
    refine ⟨Collector.zero, ?_, ?_⟩
    · simp only [Old, plan]
      constructor
      · trivial
      · simp only [NU8OldScript.collect, plan]
        rfl
    · intro i
      exact Nat.zero_le _
  | ok jobs =>
    obtain ⟨result, cost, run⟩ := oldLoop_exists prim completionDigest backend assoc
      identity p limit jobs [] 0 world
    have eq : NU8OldScript.collect backend identity p limit world = result :=
      (congrFun (oldFor_collect backend identity p limit jobs plan).symm world).trans
        ((oldFor_eq_exec backend identity p limit jobs [] 0 world).trans run.erases)
    refine ⟨cost, ?_, ?_⟩
    · simp only [Old, plan]
      exact eq.symm ▸ run
    · simpa only [Collector.oldJobs, plan] using oldLoop_bound prim completionDigest run

end Zcash.Runtime.NU8LegacyWork
