module

public import Zcash.Experimental.NU8.Policy.Exec
public import Zcash.Experimental.NU8.Acceptance.OldScript

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.Transparent

open Zcash.Primitives Zcash.Experimental.NU8 Zcash.Experimental.NU8.Authorization
open Zcash.Pools.Transparent.Script

/-- Meanings of individual calls, not an oracle for either program. -/
structure Meaning where
  script : VM.Primitives
  pq : PQ.Adapter
  bonsai : PQ.Bonsai.Hashes
  sha : Zcash.Primitives.Sha256.Interpretation

def CallMeaning (a : Meaning) (build : PQ.Build) (r : PQ.Record) (c : PQ.Receipt) : Prop :=
  match c.event with
  | .hash _ double input output =>
    output = (if double then a.pq.sha256 build (a.pq.sha256 build input).val
      else a.pq.sha256 build input).val
  | .verify _ key signature accepted =>
    accepted = a.pq.verify build key r.input.message.val PQ.context signature

inductive Failure where
  | consensusPolicy (cause : Policy.Failure)
  | consensusScript (occurrence input : Nat) (cause : VM.Failure)
  | providerPolicy (cause : Policy.Failure)
  | providerOld (cause : OldScript.Error)
  | capability (cause : Policy.Failure)

/-- Association errors and unavailable implementations are not consensus refusals. -/
def policyFailure (e : Policy.Failure) : Failure :=
  match e with
  | .authorization "association" => .providerPolicy e
  | .authorization "unsupported" => .capability e
  | _ => .consensusPolicy e

def oldFailure (e : OldScript.Error) : Failure :=
  match e with
  | .script occurrence input cause => .consensusScript occurrence input cause
  | _ => .providerOld e

/-- Both consumers use the same prepared proposal; neither resolves again. -/
def check (p : Policy.Prepared) (build : PQ.Build) (answers : Policy.Answers)
    (old : OldScript.Transcript) : Except Failure Policy.PolicyChecked := do
  let result ← (Policy.finish p build answers).mapError policyFailure
  let _ ← (OldScript.finish Zcash.Primitives.Blake2b256.Model.hash p old).mapError oldFailure
  return result

end Zcash.Experimental.NU8.Acceptance.Transparent
