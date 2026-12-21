module

public import Zcash.Experimental.NU8.Policy.Proofs
public import Zcash.Experimental.NU8.Acceptance.OldScriptProofs
public import Zcash.Experimental.NU8.Authorization.PQ.Proofs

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

/-- These premises concern exactly the returned events and the selected build. -/
structure Truthful (a : Meaning) (build : PQ.Build) (answers : Policy.Answers)
    (old : OldScript.Transcript) : Prop where
  legacy : Legacy.Truthful a.script answers.legacy.records
  historical : OldScript.Truthful a.script old
  pq : ∀ r ∈ answers.pq.records, ∀ c ∈ r.calls, CallMeaning a build r c
  refinement : PQ.Refines a.pq build a.bonsai a.sha

/-- Independent execution and receipt meanings at the same resolved proposal.
Resource bounds are stated on the actual records and original cursor. -/
structure Source (sha : Zcash.Primitives.Sha256.Interpretation) (q : Policy.Request)
    (a : Meaning) (build : PQ.Build) (answers : Policy.Answers)
    (old : OldScript.Transcript) (p : Policy.Prepared) (r : Policy.PolicyChecked) : Prop where
  prepared : Policy.PreparedFrom sha q p
  context : r.context = p.flight.context
  fingerprint : r.fingerprint = p.block.fingerprint
  header : r.headerId = p.block.headerId
  legacy : Legacy.Authorized p.flight.context.profile p.request answers.legacy
    ⟨p.proposal, answers.legacy.records⟩
  legacyMeaning : Legacy.Truthful a.script answers.legacy.records
  old : OldScript.Source Zcash.Primitives.Blake2b256.Model.hash a.script p old
  pqDomain : PQ.supported p.proposal = true
  pqSession : answers.pq.session = ⟨Legacy.binding p.flight.context.profile p.request, build⟩
  pqExecution : ∀ row ∈ answers.pq.records, PQ.Execution answers.pq.session row
  pqMeaning : ∀ row ∈ answers.pq.records, ∀ c ∈ row.calls, CallMeaning a build row c
  bonsai : ∀ row ∈ answers.pq.records, ∀ c ∈ row.calls, ∀ site key signature accepted,
    c.event = .verify site key signature accepted →
    (accepted = true ↔ PQ.Bonsai.Valid a.bonsai key row.input.message.val PQ.context signature)
  jobs : answers.pq.records.map PQ.Record.input = PQ.jobs p.proposal
  intervals : PQ.Within q.input.cursor.position q.input.cursor.limit (answers.pq.records.map PQ.Record.resource)
  original : ∀ x ∈ answers.pq.records, x.input.script = x.input.span.extract q.input.cursor.bytes
  perInput : ∀ x ∈ answers.pq.records,
    x.resource.dynamic ≤ x.resource.span.length / 7812 ∧ x.resource.dynamic ≤ 20 ∧
    ∃ body, x.body = some body ∧
      x.resource.sigops = min (PQ.VM.checks body) (PQ.VM.budget x.input.span.length)
  charges : r.charges = ⟨p.flight.legacy, (p.proposal.rows.map Policy.p2shRow).sum,
    (answers.pq.records.map fun x => x.resource.sigops).sum,
    (answers.pq.records.map fun x => x.resource.dynamic).sum,
    (answers.pq.records.map fun x => x.input.span.length).sum⟩
  total : r.charges.total ≤ 20000
  dynamicCovered : r.charges.dynamic ≤ r.charges.covered / 7812
  covered : r.charges.covered ≤ q.input.cursor.remaining
  dynamicBytes : r.charges.dynamic ≤ q.input.cursor.remaining / 7812
  dynamicMax : r.charges.dynamic ≤ 256
  generation : answers.legacy.scope.job = q.input.job ∧ answers.pq.session.scope.job = q.input.job ∧
    answers.pq.session.build = build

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

theorem check_sound {sha q p a build answers old r}
    (prepared : Policy.PreparedFrom sha q p) (truth : Truthful a build answers old)
    (ok : check p build answers old = .ok r) : Source sha q a build answers old p r := by
  cases finished : Policy.finish p build answers with
  | error e => simp [check, finished, Except.mapError, bind, Except.bind] at ok
  | ok result =>
    cases historical : OldScript.finish Blake2b256.Model.hash p old with
    | error e => simp [check, finished, historical, Except.mapError, bind, Except.bind] at ok
    | ok unit =>
      cases unit
      have same : result = r := by
        simpa [check, finished, historical, Except.mapError, bind, Except.bind, pure, Except.pure] using ok
      subst result
      have completed := Policy.finish_sound prepared finished
      obtain ⟨legacy, pq, jobs, intervals, original, charges, total, dynamicCovered, covered,
        dynamicBytes, dynamicMax⟩ := completed.resources
      refine ⟨prepared, completed.context, completed.fingerprint, completed.header,
        legacy, truth.legacy, OldScript.finish_sound _ _ _ _ truth.historical historical,
        pq.domain, pq.session, pq.execution, truth.pq, ?_, jobs, intervals, original, ?_, charges, total, dynamicCovered, covered,
        dynamicBytes, dynamicMax, completed.generation⟩
      · intro row member c present site key signature accepted event
        have meaning := truth.pq row member c present
        simp only [CallMeaning, event] at meaning
        change accepted = a.pq.verify build key row.input.message.val PQ.context signature at meaning
        rw [meaning]
        exact truth.refinement.verify key row.input.message.val PQ.context signature
      · intro x member
        exact (pq.execution x member).cost

end Zcash.Experimental.NU8.Acceptance.Transparent
