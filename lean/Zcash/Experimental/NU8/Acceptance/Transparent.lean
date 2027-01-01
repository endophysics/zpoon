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
  | .authorization .association
  | .authorization (.legacyAssociation _)
  | .authorization (.pqAssociation _)
  | .resource .association | .resource .interval => .providerPolicy e
  | .authorization .unsupported => .capability e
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

open Zcash.Validation.Historical

def scriptCheck (profile : ScriptLocal.Profile) (answers : Policy.Answers)
    (old : OldScript.Transcript) : Bool :=
  Legacy.scriptCheck profile answers.legacy.records &&
    (!profile.enabled || old.records.all fun r => r.events.all (Legacy.scriptEventCheck profile))

/-- `Policy.finish` establishes an associated V7 prefix on these exits: a
V7 refusal with its exact prefix, or complete V7 replay before PQ or charging.
A policy association error already reports the same failure as bad readback
and need not establish that any record was reached. -/
def readbackLegacy : Failure → Bool
  | .consensusPolicy (.authorization (.legacyScript ..))
  | .consensusPolicy (.authorization (.pqScript ..))
  | .capability (.authorization .unsupported)
  | .providerPolicy (.resource _)
  | .consensusPolicy (.resource _) => true
  | _ => false

/-- Check only transcripts reached and associated by the ordinary consumer.
A failure in PQ or charging must not hide a preceding bad V7 answer; neither
exit has reached the old Script consumer. -/
def guardResult (profile : ScriptLocal.Profile) (answers : Policy.Answers) (old : OldScript.Transcript) :
    Except Failure Policy.PolicyChecked → Except Failure Policy.PolicyChecked
  | .error (.consensusScript j i e) =>
    if scriptCheck profile answers old then .error (.consensusScript j i e)
    else .error (.providerOld .association)
  | .error e =>
    if readbackLegacy e && !Legacy.scriptCheck profile answers.legacy.records then
      .error (.providerPolicy (.authorization .association))
    else .error e
  | .ok r =>
    if scriptCheck profile answers old then .ok r
    else .error (.providerPolicy (.authorization .association))

def checkLocal (profile : ScriptLocal.Profile) (p : Policy.Prepared) (build : PQ.Build)
    (answers : Policy.Answers) (old : OldScript.Transcript) : Except Failure Policy.PolicyChecked :=
  guardResult profile answers old (check p build answers old)

end Zcash.Experimental.NU8.Acceptance.Transparent
