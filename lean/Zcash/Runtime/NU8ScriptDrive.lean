module

import all Zcash.Runtime.Historical.ScriptTrace
import all Init.System.ST
public import Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Experimental.NU8.Resources.Collector

public section

namespace Zcash.Runtime.NU8ScriptDrive

open Zcash.Pools.Transparent.Script
open Zcash.Runtime.Historical

abbrev World := ST.Internal.Void IO.RealWorld
abbrev Result := EST.Out IO.Error IO.RealWorld (List VM.Event × Except VM.Failure Unit)

/-- The runtime's individual transitions, including the world at every call.
A malformed answer and an exception are terminal; neither is a VM verdict. -/
inductive Trace (call : Nat → VM.Event → IO VM.Event) :
    VM.Plan Unit → Array VM.Event → World → Result → List VM.Event → Prop where
  | done : Trace call (.done result) events world (.ok (events.toList, result) world) []
  | attempt (tail : Trace call next (events.push (.attempt c)) world result es) :
      Trace call (.attempt c next) events world result (.attempt c :: es)
  | hash {next : ByteArray → VM.Plan Unit} (reply : call events.size (.hash site alg input .empty) world =
        .ok (.hash s a i output) nextWorld)
      (tail : Trace call (next output) (events.push (.hash s a i output)) nextWorld result es) :
      Trace call (.hash site alg input next) events world result (.hash s a i output :: es)
  | verify {next : Bool → VM.Plan Unit} (reply : call events.size (.verify trial .empty false) world =
        .ok (.verify t digest valid) nextWorld)
      (tail : Trace call (next valid) (events.push (.verify t digest valid)) nextWorld result es) :
      Trace call (.verify trial next) events world result (.verify t digest valid :: es)
  | hashError {next : ByteArray → VM.Plan Unit} (reply : call events.size (.hash site alg input .empty) world = .error e nextWorld) :
      Trace call (.hash site alg input next) events world (.error e nextWorld) []
  | verifyError {next : Bool → VM.Plan Unit} (reply : call events.size (.verify trial .empty false) world = .error e nextWorld) :
      Trace call (.verify trial next) events world (.error e nextWorld) []
  | hashMalformed {next : ByteArray → VM.Plan Unit} (reply : call events.size (.hash site alg input .empty) world = .ok answer nextWorld)
      (wrong : ∀ s a i o, answer ≠ .hash s a i o) :
      Trace call (.hash site alg input next) events world
        (.error (IO.userError "script-backend protocol: expected hash") nextWorld) []
  | verifyMalformed {next : Bool → VM.Plan Unit} (reply : call events.size (.verify trial .empty false) world = .ok answer nextWorld)
      (wrong : ∀ t d b, answer ≠ .verify t d b) :
      Trace call (.verify trial next) events world
        (.error (IO.userError "script-backend protocol: expected verification") nextWorld) []

/-- Erasing a transition trace yields the maintained driver, including its
exception and final world. -/
theorem Trace.erases {call plan events world result es}
    (trace : Trace call plan events world result es) :
    ScriptTrace.drive call plan events world = result := by
  induction trace with
  | done => rfl
  | attempt tail ih => simpa [ScriptTrace.drive] using ih
  | hash reply tail ih =>
    rw [ScriptTrace.drive]
    change EST.bind _ _ _ = _
    simp [EST.bind, reply, ih]
  | verify reply tail ih =>
    rw [ScriptTrace.drive]
    change EST.bind _ _ _ = _
    simp [EST.bind, reply, ih]
  | hashError reply =>
    rw [ScriptTrace.drive]
    change EST.bind _ _ _ = _
    simp [EST.bind, reply]
  | verifyError reply =>
    rw [ScriptTrace.drive]
    change EST.bind _ _ _ = _
    simp [EST.bind, reply]
  | @hashMalformed site alg input world answer nextWorld events next reply wrong =>
    cases answer <;> try { exfalso; exact wrong _ _ _ _ rfl } <;>
      rw [ScriptTrace.drive] <;> change EST.bind _ _ _ = _ <;>
      simp only [EST.bind, reply] <;> change EST.throw _ _ = _ <;> rfl
  | @verifyMalformed trial world answer nextWorld events next reply wrong =>
    cases answer <;> try { exfalso; exact wrong _ _ _ rfl } <;>
      rw [ScriptTrace.drive] <;> change EST.bind _ _ _ = _ <;>
      simp only [EST.bind, reply] <;> change EST.throw _ _ = _ <;> rfl

/-- Every execution has such a trace, including interrupted calls. -/
theorem exists_trace (call : Nat → VM.Event → IO VM.Event) (plan : VM.Plan Unit)
    (events : Array VM.Event) (world : World) :
    ∃ result es, Trace call plan events world result es := by
  induction plan generalizing events world with
  | done result => exact ⟨_, _, .done⟩
  | attempt candidate next ih =>
    obtain ⟨_, _, tail⟩ := ih (events.push (.attempt candidate)) world
    exact ⟨_, _, .attempt tail⟩
  | hash site alg input next ih =>
    cases reply : call events.size (.hash site alg input .empty) world with
    | error e nextWorld => exact ⟨_, _, .hashError reply⟩
    | ok answer nextWorld =>
      cases answer with
      | attempt c => exact ⟨_, _, .hashMalformed reply (by simp)⟩
      | verify t d b => exact ⟨_, _, .hashMalformed reply (by simp)⟩
      | hash s a i output =>
        obtain ⟨_, _, tail⟩ := ih output (events.push (.hash s a i output)) nextWorld
        exact ⟨_, _, .hash reply tail⟩
  | verify trial next ih =>
    cases reply : call events.size (.verify trial .empty false) world with
    | error e nextWorld => exact ⟨_, _, .verifyError reply⟩
    | ok answer nextWorld =>
      cases answer with
      | attempt c => exact ⟨_, _, .verifyMalformed reply (by simp)⟩
      | hash s a i output => exact ⟨_, _, .verifyMalformed reply (by simp)⟩
      | verify t d b =>
        obtain ⟨_, _, tail⟩ := ih b (events.push (.verify t d b)) nextWorld
        exact ⟨_, _, .verify reply tail⟩

theorem trace (call : Nat → VM.Event → IO VM.Event) (plan : VM.Plan Unit)
    (events : Array VM.Event) (world : World) :
    ∃ es, Trace call plan events world (ScriptTrace.drive call plan events world) es := by
  obtain ⟨_, es, h⟩ := exists_trace call plan events world
  exact ⟨es, h.erases ▸ h⟩

/-- Only response association and widths are required; errors are unrestricted. -/
def Associated (call : Nat → VM.Event → IO VM.Event) : Prop :=
  (∀ n s a input world answer nextWorld,
    call n (.hash s a input .empty) world = .ok answer nextWorld →
    ∃ output, answer = .hash s a input output ∧ output.size = a.width) ∧
  (∀ n trial world answer nextWorld,
    call n (.verify trial .empty false) world = .ok answer nextWorld →
    ∃ digest valid, answer = .verify trial digest valid ∧ digest.size = 32)

open Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Resources

/-- A completed VM path or the precise pending point where IO aborted. -/
inductive Outcome (plan : VM.Plan Unit) (events : Array VM.Event) : Result → List VM.Event → Prop where
  | finished (run : VM.Runs plan suffix verdict) :
      Outcome plan events (.ok (events.toList ++ suffix, verdict) world) suffix
  | interrupted (cut : Authorization.Legacy.Consumed plan pre rest)
      (pending : LegacyWalk.Pending rest) :
      Outcome plan events (.error error world) pre

theorem Trace.outcome {call plan events world result es}
    (assoc : Associated call) (trace : Trace call plan events world result es) :
    Outcome plan events result es := by
  induction trace with
  | done => simpa using (Outcome.finished (events := _) (VM.Runs.done))
  | attempt tail ih =>
    cases ih with
    | finished run => simpa using (Outcome.finished (VM.Runs.attempt run))
    | interrupted cut pending => exact .interrupted (.attempt cut) pending
  | hash reply tail ih =>
    obtain ⟨output, eq, width⟩ := assoc.1 _ _ _ _ _ _ _ reply
    cases eq
    cases ih with
    | finished run => simpa using (Outcome.finished (VM.Runs.hash width run))
    | interrupted cut pending => exact .interrupted (.hash width cut) pending
  | verify reply tail ih =>
    obtain ⟨digest, valid, eq, width⟩ := assoc.2 _ _ _ _ _ reply
    cases eq
    cases ih with
    | finished run => simpa using (Outcome.finished (VM.Runs.verify width run))
    | interrupted cut pending => exact .interrupted (.verify width cut) pending
  | hashError reply => exact .interrupted .nil .hash
  | verifyError reply => exact .interrupted .nil .verify
  | hashMalformed reply wrong =>
    obtain ⟨_, eq, _⟩ := assoc.1 _ _ _ _ _ _ _ reply
    cases eq
    exact False.elim (wrong _ _ _ _ rfl)
  | verifyMalformed reply wrong =>
    obtain ⟨_, _, eq, _⟩ := assoc.2 _ _ _ _ _ reply
    cases eq
    exact False.elim (wrong _ _ _ rfl)

/-- Each entered legacy job has a cost witness for precisely the events
recorded by the IO trace, including an unanswered final request. -/
theorem legacy_visit (prim : VM.Primitives) (call : Nat → VM.Event → IO VM.Event)
    (assoc : Associated call) (j : Authorization.Legacy.Job) (world : World) :
    ∃ es waiting cost,
      Trace call (Authorization.Legacy.program j) #[] world
        (ScriptTrace.drive call (Authorization.Legacy.program j) #[] world) es ∧
      Collector.LegacyVisit j es waiting cost ∧
      Collector.Below cost (Collector.legacyLimit j) := by
  obtain ⟨es, path⟩ := trace call (Authorization.Legacy.program j) #[] world
  generalize eq : ScriptTrace.drive call (Authorization.Legacy.program j) #[] world = result at path ⊢
  have outcome := path.outcome assoc
  cases outcome with
  | finished run =>
    obtain ⟨chunks, counted, _, _, _⟩ := LegacyWalk.legacy_complete_trace run
    have visit := Collector.LegacyVisit.finished run counted
    exact ⟨_, _, _, path, visit, Collector.legacyBound prim visit⟩
  | interrupted cut pending =>
    obtain ⟨_, counted, _⟩ := LegacyWalk.legacy_pending_trace j prim cut pending
    have visit := Collector.LegacyVisit.suspended counted
    exact ⟨_, _, _, path, visit, Collector.legacyBound prim visit⟩

/-- The selected old signing tree is charged at the pending request even
when a provider or digest operation aborts before completing that tree. -/
theorem old_visit (prim : VM.Primitives) (digest : Zcash.Primitives.Blake2b256.Digest)
    (call : Nat → VM.Event → IO VM.Event) (assoc : Associated call)
    (j : Acceptance.OldScript.Job) (world : World) :
    ∃ es waiting cost,
      Trace call (Acceptance.OldScript.program j) #[] world
        (ScriptTrace.drive call (Acceptance.OldScript.program j) #[] world) es ∧
      Collector.OldVisit j es waiting cost ∧
      Collector.Below cost (Collector.oldLimit j) := by
  obtain ⟨es, path⟩ := trace call (Acceptance.OldScript.program j) #[] world
  generalize eq : ScriptTrace.drive call (Acceptance.OldScript.program j) #[] world = result at path ⊢
  have outcome := path.outcome assoc
  cases outcome with
  | finished run =>
    obtain ⟨chunks, counted, _, _, _⟩ := LegacyWalk.old_complete_trace j digest run
    have visit := Collector.OldVisit.finished run counted
    exact ⟨_, _, _, path, visit, Collector.oldBound prim digest visit⟩
  | interrupted cut pending =>
    obtain ⟨_, counted, _⟩ := LegacyWalk.old_pending_trace j digest prim cut pending
    cases pending with
    | hash =>
      have visit := Collector.OldVisit.suspended counted Collector.Request.hash
      exact ⟨_, _, _, path, visit, Collector.oldBound prim digest visit⟩
    | verify =>
      have visit := Collector.OldVisit.suspended counted Collector.Request.verify
      exact ⟨_, _, _, path, visit, Collector.oldBound prim digest visit⟩

end Zcash.Runtime.NU8ScriptDrive
