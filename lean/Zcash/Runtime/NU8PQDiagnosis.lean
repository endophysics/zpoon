module

import all Zcash.Runtime.V7PQDriver
public import Zcash.Experimental.NU8.Resources.PQWalk

public section

namespace Zcash.Runtime.NU8PQDiagnosis

open Zcash.Experimental.NU8.Authorization
open Zcash.Experimental.NU8.Resources
open Zcash.Runtime.V7PQ

private abbrev Output := Option (Diagnosis × List PQ.VM.Event)
private def tick (x : Nat × Output) : Nat × Output := (x.1 + 1, x.2)

/-- The diagnostic pass alone. The count is calls to `VM.advance`, including
an instruction ending in error; framing and finalization are not advances. -/
private def meterLoop (ctx : PQ.VM.Context) (limit : Nat) (body : ByteArray) :
    Nat → Nat → PQ.VM.State → List PQ.VM.Event → Nat × Output
  | fuel, count, s, events =>
    if s.pc == body.size then
      (0, match PQ.VM.finish count s with
        | .done (.error e) => some (⟨e, "final", none⟩, events)
        | _ => none)
    else match fuel with
    | 0 => (0, some (⟨.malformed, "framing", none⟩, events))
    | fuel + 1 =>
      match Zcash.Pools.Transparent.Script.step body s.pc with
      | none => (0, some (⟨.malformed, "framing", none⟩, events))
      | some ins => tick <| Id.run do
        let step := PQ.VM.advance ctx body s ins
        let dispatched := PQ.VM.dispatch (fun _ _ => .done (.ok 0)) limit count ins.start ins.opcode step
        let next (n : Nat) (state : PQ.VM.State) (tail : List PQ.VM.Event) :=
          meterLoop ctx limit body fuel n state tail
        match dispatched with
        | .done (.error e) => return (0, some (⟨e, "instruction", some ins.start⟩, events))
        | .done (.ok _) =>
          match step with
          | .done (.ok state) => return next count state events
          | .check _ sig resume =>
            if !sig.isEmpty then return (0, none) else
            match resume false with
            | .ok state => return next count state events
            | .error _ => return (0, none)
          | _ => return (0, none)
        | .hash _ _ _ _ =>
          match step, events with
          | .hash _ _ resume, .hash _ _ _ output :: tail =>
            let state := resume output
            match PQ.VM.stackFailure state with
            | some e => return (0, some (⟨e, "instruction", some ins.start⟩, tail))
            | none => return next count state tail
          | _, _ => return (0, none)
        | .verify _ _ _ _ =>
          match step, events with
          | .check _ _ resume, .verify _ _ _ accepted :: tail =>
            if !accepted then return (0, some (⟨.verify, "instruction", some ins.start⟩, tail))
            else match resume true with
              | .error e => return (0, some (⟨e, "instruction", some ins.start⟩, tail))
              | .ok state =>
                match PQ.VM.stackFailure state with
                | some e => return (0, some (⟨e, "instruction", some ins.start⟩, tail))
                | none => return next (count + 1) state tail
          | _, _ => return (0, none)

private theorem meterLoop_fst (ctx limit body fuel count s events) :
    (meterLoop ctx limit body fuel count s events).1 ≤ fuel := by
  induction fuel generalizing count s events with
  | zero => simp [meterLoop]; split <;> simp
  | succ fuel ih =>
    simp only [meterLoop]
    split
    · simp
    split
    · simp
    · simp only [tick]
      repeat' first | split | simp_all | omega

private theorem meterLoop_snd (ctx limit body fuel count s events) :
    (meterLoop ctx limit body fuel count s events).2 =
      V7PQ.diagnoseLoop ctx limit body fuel count s events := by
  induction fuel generalizing count s events with
  | zero =>
    simp only [meterLoop, V7PQ.diagnoseLoop]
    split <;> rfl
  | succ fuel ih =>
    simp only [meterLoop, V7PQ.diagnoseLoop]
    repeat' first | (solve | simp_all [tick]) | split
    all_goals try simp_all [tick]

/-- Exact calls to `advance` in the diagnostic loop, including paths that
return `none`. This excludes the separate preceding replay. -/
def loopAdvances (ctx : PQ.VM.Context) (limit : Nat) (body : ByteArray)
    (fuel count : Nat) (s : PQ.VM.State) (events : List PQ.VM.Event) : Nat :=
  (meterLoop ctx limit body fuel count s events).1

theorem loopAdvances_bound (ctx limit body fuel count s events) :
    loopAdvances ctx limit body fuel count s events ≤ fuel :=
  meterLoop_fst ctx limit body fuel count s events

private def project (output : Output) :
    Option (PQ.VM.Failure × String × Option Nat × List PQ.VM.Event) :=
  output.map fun (d, rest) => (d.reason, d.phase, d.pc, rest)

/-- The diagnostic result and remaining replies, projected without exposing the
driver's private diagnostic structure. -/
def loopResult (ctx : PQ.VM.Context) (limit : Nat) (body : ByteArray)
    (fuel count : Nat) (s : PQ.VM.State) (events : List PQ.VM.Event) :
    Option (PQ.VM.Failure × String × Option Nat × List PQ.VM.Event) :=
  project (V7PQ.diagnoseLoop ctx limit body fuel count s events)

def meteredLoopResult (ctx : PQ.VM.Context) (limit : Nat) (body : ByteArray)
    (fuel count : Nat) (s : PQ.VM.State) (events : List PQ.VM.Event) :
    Option (PQ.VM.Failure × String × Option Nat × List PQ.VM.Event) :=
  project (meterLoop ctx limit body fuel count s events).2

/-- The measured execution returns exactly the maintained diagnostic result. -/
theorem loop_result (ctx limit body fuel count s events) :
    meteredLoopResult ctx limit body fuel count s events =
      loopResult ctx limit body fuel count s events := by
  exact congrArg project (meterLoop_snd ctx limit body fuel count s events)

/-- Actual diagnostic-loop work after its replay and entry checks. A failed
replay or entry check does not execute this loop. This does not include work
of the replay itself, parsing, hashing, or allocation. -/
def diagnosisAdvances (job : PQ.Job) (opened : PQ.VM.Input)
    (events : List PQ.VM.Event) (reason : PQ.VM.Failure) : Nat :=
  match PQ.VM.replay (PQ.program job opened) events with
  | some (.error actual) =>
    if actual == reason then
      let body := opened.body.data
      let initial : PQ.VM.State := { stack := (opened.arguments.map PQ.VM.Push.data).reverse }
      if body.size > 10000 then 0
      else match PQ.VM.stackFailure initial with
        | some _ => 0
        | none => loopAdvances ⟨job.lockTime, job.sequence⟩ (PQ.VM.budget job.span.length)
            body body.size 0 initial events
    else 0
  | _ => 0

theorem diagnosisAdvances_bound (job opened events reason) :
    diagnosisAdvances job opened events reason ≤ opened.body.data.size ∧
      diagnosisAdvances job opened events reason ≤ 10000 := by
  unfold diagnosisAdvances
  split
  next actual replay =>
    split
    · dsimp only
      split
      · simp
      next size =>
        split
        · simp
        · have bound := loopAdvances_bound ⟨job.lockTime, job.sequence⟩
            (PQ.VM.budget job.span.length) opened.body.data opened.body.data.size 0
            { stack := (opened.arguments.map PQ.VM.Push.data).reverse } events
          exact ⟨bound, by omega⟩
    · simp
  all_goals simp

/-- Whether the maintained diagnostic operation returned a diagnosis. -/
def diagnosed (job : PQ.Job) (opened : PQ.VM.Input)
    (events : List PQ.VM.Event) (reason : PQ.VM.Failure) : Bool :=
  (V7PQ.diagnose job opened events reason).isSome

/-- The measured diagnostic wrapper follows the maintained replay guard,
entry checks, diagnostic loop and final reason/remaining-replies guard. -/
def meteredDiagnosed (job : PQ.Job) (opened : PQ.VM.Input)
    (events : List PQ.VM.Event) (reason : PQ.VM.Failure) : Bool :=
  let result : Option Diagnosis := do
    match PQ.VM.replay (PQ.program job opened) events with
    | some (.error actual) => guard (actual == reason)
    | _ => none
    let body := opened.body.data
    let initial : PQ.VM.State := { stack := (opened.arguments.map PQ.VM.Push.data).reverse }
    let outcome : Output :=
      if body.size > 10000 then some (⟨.bodySize, "initial", none⟩, events)
      else match PQ.VM.stackFailure initial with
        | some e => some (⟨e, "initial", none⟩, events)
        | none => (meterLoop ⟨job.lockTime, job.sequence⟩ (PQ.VM.budget job.span.length)
            body body.size 0 initial events).2
    let (d, remaining) ← outcome
    guard (d.reason == reason && remaining.isEmpty)
    return d
  result.isSome

theorem diagnosed_refines (job opened events reason) :
    meteredDiagnosed job opened events reason = diagnosed job opened events reason := by
  simp only [meteredDiagnosed, diagnosed, V7PQ.diagnose, meterLoop_snd]
  rfl

/-- On a successful diagnosis, its initial independent VM replay is a real
completed failing program run, with its own advance count. -/
theorem diagnosis_replay {job opened events reason}
    (completed : diagnosed job opened events reason = true) :
    ∃ actual n, PQWalk.Runs (PQWalk.program job opened) events (.error actual) n ∧
      n ≤ opened.body.data.size ∧ n ≤ 10000 := by
  cases h : PQ.VM.replay (PQ.program job opened) events with
  | none => simp [diagnosed, V7PQ.diagnose, h] at completed
  | some result =>
    cases result with
    | ok n => simp [diagnosed, V7PQ.diagnose, h] at completed
    | error actual =>
      have run := (PQ.VM.replay_iff ..).mp h
      obtain ⟨n, path, bound⟩ := PQWalk.program_run run
      exact ⟨actual, n, path, bound, PQWalk.execute_cap path⟩

end Zcash.Runtime.NU8PQDiagnosis
