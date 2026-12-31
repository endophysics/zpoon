module

public import Zcash.Experimental.NU8.Acceptance.OldScript
public import Zcash.Runtime.Historical.ScriptTrace
public import Zcash.Runtime.NU8ScriptBackend
public import Zcash.Runtime.NU8Framing
meta import Zcash.Experimental.NU8.Acceptance.OldScript
meta import Zcash.Runtime.Historical.ScriptTrace

public section

namespace Zcash.Runtime.NU8OldScript

open Lean Zcash.Experimental.NU8
open Zcash.Experimental.NU8.Acceptance.OldScript
open Zcash.Runtime.Historical
open Zcash.Pools.Transparent.Script

/-- Zero selects the retained typed inventory; a supplied nonzero limit
remains an operational quota, not consensus validity. -/
def maxTranscriptBytes : Nat := 0

def eventContext (identity : Json) (job : Nat) (j : Job) (ordinal : Nat) : Json :=
  Json.mkObj [("source", identity), ("job", toJson job),
    ("transaction", toJson j.occurrence),
    ("version", toJson (Zcash.Validation.Historical.ScriptExecution.version j.signing)),
    ("branch", toJson j.tx.branch), ("input", toJson j.input), ("ordinal", toJson ordinal)]

def answer (backend : ScriptBackend.Backend) (identity : Json) (job : Nat)
    (j : Job) (ordinal : Nat) (event : VM.Event) : IO VM.Event := do
  let context := eventContext identity job j ordinal
  match event with
  | .attempt _ => throw (IO.userError "old-script protocol: unexpected local attempt")
  | .hash .. => NU8ScriptBackend.call backend context event
  | .verify trial .. =>
    match ← Zcash.Validation.Historical.ScriptDigest.messageM ScriptBackend.Backend.localBlake
        job j.occurrence j.signing j.previous j.input ordinal trial with
    | .error (.schedule (.batch .inputLimit)) | .error (.zip (.batch .inputLimit)) =>
      backend.refuse .resource "old-script digest input limit"
    | .error e => throw (IO.userError s!"old-script digest: {reprStr e}")
    | .ok (.ready digest) => NU8ScriptBackend.call backend context (.verify trial digest.val false)
    | .ok (.sha256d _) => throw (IO.userError "non-modern demand for V5/V6 Script")

def observation (events : List VM.Event) : Json :=
  Json.arr (events.toArray.map ScriptBackend.eventJson)

/-- Collect real, dynamically reached VM calls. Digest requests are made for
actual trials, using their original event ordinals and resolved outputs. The
caller must pass this transcript to `OldScript.finish`; collection alone is
not a validation result. Provider exceptions are classified by the caller; a transcript refusal is
returned directly as a typed outcome. -/
inductive CollectFailure where
  | plan (cause : Error)
  | resource (detail : String)

def collect (backend : ScriptBackend.Backend) (identity : Json) (p : Policy.Prepared)
    (limit : Nat := maxTranscriptBytes) :
    IO (Except CollectFailure Transcript) := do
  let jobs ← match plan p with
    | .error e => return .error (.plan e)
    | .ok jobs => pure jobs
  let mut records : List Record := []
  let mut bytes := 0
  for j in jobs do
    let (events, verdict) ← ScriptTrace.drive
      (answer backend identity p.request.parameters.job j) (program j)
    let some next := NU8Framing.retain limit bytes (observation events)
      | return .error (.resource "old-script transcript limit")
    bytes := next
    records := ⟨j.occurrence, j.input, events⟩ :: records
    if let .error _ := verdict then break
  return .ok ⟨Authorization.Legacy.binding p.flight.context.profile p.request, records.reverse⟩

end Zcash.Runtime.NU8OldScript
