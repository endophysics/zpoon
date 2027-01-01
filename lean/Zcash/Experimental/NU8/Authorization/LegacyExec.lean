module

public import Zcash.Experimental.NU8.Authorization.Legacy
public import Zcash.Experimental.NU8.Authorization.Scope
public import Zcash.Pools.Transparent.Script.VM.Exec
public import Zcash.Pools.Transparent.Script.VM.Replay
public import Zcash.Validation.Historical.ScriptLocalExec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Network.Historical Zcash.Pools.Transparent.Script

def program (input : Job) := VM.execute input.context input.unlock input.lock

/-- Only selected owners are checked here. Unlike the preactivation extension
over `ScriptSha`, NU8's verifier-only mode leaves all VM hashes residual. -/
def scriptEventCheck (profile : Zcash.Validation.Historical.ScriptLocal.Profile) : VM.Event → Bool
  | .attempt _ => true
  | .hash _ a input output =>
    match profile.hash with
    | none => true
    | some hash => output == (hash a input).val
  | .verify trial digest valid =>
    match profile.verify with
    | none => true
    | some verify => digest.size == 32 && valid == verify trial.candidate.key trial.der digest

def scriptCheck (profile : Zcash.Validation.Historical.ScriptLocal.Profile) (records : List Record) : Bool :=
  !profile.enabled || records.all fun r => r.events.all (scriptEventCheck profile)

/-- Replay consumes one event at each suspension. Width alone is insufficient:
each verification must have used this input's actual concrete message. -/
def replay (record : Record) : Except VM.Mismatch (Except VM.Failure Unit) :=
  if record.events.all (fun e => match e with
      | .verify _ d _ => decide (d = record.input.message.val)
      | _ => true) then
    VM.replay (program record.input) record.events
  else .error .foreign

structure Coverage where
  proposal : Coins.Proposal
  legacy : List Record

inductive Error where
  | source (cause : Coins.ResolverError)
  | association
  | mismatch (reason : VM.Mismatch)
  | script (occurrence index : Nat) (reason : VM.Failure)
  deriving DecidableEq, Repr

/-- Consume the independently prepared inventory in order. A Script failure
is reportable only at the final supplied record; a successful prefix alone is
not coverage. No record is replayed more than once. -/
def scan : List Job → List Record → Except Error Unit
  | [], [] => .ok ()
  | job :: jobs, record :: records =>
    if record.input = job then
      match replay record with
      | .error reason => .error (.mismatch reason)
      | .ok (.error reason) =>
        if records.isEmpty then
          .error (.script record.input.occurrence record.input.context.inputIndex reason)
        else .error .association
      | .ok (.ok ()) => scan jobs records
    else .error .association
  | _, _ => .error .association

/-- Only use with a locally prepared proposal. `check` is the external
transcript boundary; the native runner uses this same finalizer. -/
def finish (p : Profile) (q : Coins.Request) (out : Coins.Proposal) (t : Transcript) :
    Except Error Coverage :=
  if t.scope = binding p q then
    match scan (jobs out) t.records with
    | .ok () => .ok ⟨out, t.records⟩
    | .error e => .error e
  else .error .association

/-- No partial output, continuation or mutable cache escapes a failed call.
A truthful primitive interpretation is a separate premise, not checked by echo. -/
def check (p : Profile) (q : Coins.Request) (t : Transcript) : Coins.Parent × Except Error Coverage :=
  (q.parent, match (Authorization.submit p q).2 with
    | .error reason => .error (.source reason)
    | .ok out => finish p q out t)

end Zcash.Experimental.NU8.Authorization.Legacy
