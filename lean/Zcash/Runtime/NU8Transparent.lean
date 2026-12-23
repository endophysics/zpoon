module

public import Zcash.Experimental.NU8.Acceptance.Transparent
public import Zcash.Runtime.NU8PolicyProviders
public import Zcash.Runtime.NU8OldScript
meta import Zcash.Experimental.NU8.Acceptance.Transparent
meta import Zcash.Runtime.NU8PolicyProviders
meta import Zcash.Runtime.NU8OldScript

public section

namespace Zcash.Runtime.NU8Transparent

open Lean Zcash.Experimental.NU8 Zcash.Experimental.NU8.Acceptance

inductive CollectFailure where
  | provider (detail : String)
  | oldPlan (cause : OldScript.Error)

/-- The identity, typed transcripts and the genuine provider observations are
retained together. Collection does not assert primitive truth or acceptance. -/
structure Collected where
  identity : String
  sourceIdentity : Json
  build : Authorization.PQ.Build
  answers : Policy.Answers
  old : OldScript.Transcript
  observations : NU8PolicyProviders.Collected

/-- All three consumers receive the same prepared request and proposal. -/
def collect (backends : NU8PolicyProviders.Backends) (identity : String)
    (sourceIdentity : Json) (p : Policy.Prepared) : IO (Except CollectFailure Collected) := do
  let result ← NU8PolicyProviders.collect backends identity p.flight.context.profile p.request p.proposal
  let observations ← match result with
    | .error e => return .error (.provider e)
    | .ok value => pure value
  try
    let old ← NU8OldScript.collect backends.legacy sourceIdentity p
    match old with
    | .error e => return .error (.oldPlan e)
    | .ok old => return .ok ⟨identity, sourceIdentity, backends.pq.identity,
        ⟨observations.legacy, observations.pq⟩, old, observations⟩
  catch e => return .error (.provider s!"old-script-provider: {e}")

def check (p : Policy.Prepared) (c : Collected) : Except Transparent.Failure Policy.PolicyChecked :=
  Transparent.check p c.build c.answers c.old

end Zcash.Runtime.NU8Transparent
