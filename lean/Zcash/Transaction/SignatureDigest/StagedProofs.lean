module

public import Zcash.Primitives.Blake2b256.Batch.Proofs
public import Zcash.Transaction.SignatureDigest.Staged

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.Staged

open Zcash.Primitives.Blake2b256

private theorem componentRequest_inputs (job occurrence : Nat) (context : Context) (plan : Plan) :
    (componentRequests job occurrence context plan).map
      Batch.Request.input =
    plan.componentMessages.map fun message => message.2.2 := by
  simp [componentRequests, Batch.plan,
    Batch.request]

private theorem componentRequest_digests (hash : Interpretation)
    (job occurrence : Nat) (context : Context) (plan : Plan) :
    (componentRequests job occurrence context plan).map
      (fun request => hash request.personalization request.input) =
    plan.componentMessages.map fun message => hash message.2.1 message.2.2 := by
  apply List.ext_getElem?
  intro index
  simp only [componentRequests, Batch.plan,
    List.getElem?_map, Option.map_map]
  cases plan.componentMessages[index]? <;> rfl

/-- The component request constructor preserves every payload for the provider
limit check; its administrative metadata cannot affect that limit. -/
theorem componentRequests_within (job occurrence : Nat) (context : Context) (plan : Plan)
    {limit : Nat} (within : Batch.WithinLimit
      (plan.componentMessages.map fun message => message.2.2) limit) :
    Batch.planWithin (componentRequests job occurrence context plan) limit =
      .ok (componentRequests job occurrence context plan) :=
  Batch.planWithin_ok _ (by
    simpa [componentRequest_inputs] using within)

/-- Truthful replies for both exact stages produce the pure two-stage plan
result. The component and final request limits are explicit operational
hypotheses, separate from source grammar and version-specific digest semantics. -/
theorem runPlanM_truthful {contextError : Type} (hash : Interpretation)
    (exchange : List Batch.Request →
      List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (exchange requests))
    (job occurrence : Nat) (context : Context) (plan : Plan)
    {limit : Nat} (within : WithinLimit hash plan limit) (final : ByteArray)
    (assembled : plan.finalMessage
      (plan.componentMessages.map fun message => hash message.2.1 message.2.2) = some final) :
    runPlanM (m := Id) (contextError := contextError) exchange job occurrence context plan limit =
      .ok (hash plan.finalPerson final) := by
  have componentsWithin := componentRequests_within job occurrence context plan within.1
  have componentsChecked :
      Batch.check (componentRequests job occurrence context plan)
        (exchangeNonemptyM (m := Id) exchange (componentRequests job occurrence context plan)) =
      .ok (plan.componentMessages.map fun message => hash message.2.1 message.2.2) := by
    rw [← componentRequest_digests hash job occurrence context plan]
    cases requests : componentRequests job occurrence context plan with
    | nil =>
      change Batch.check [] [] = .ok []
      rfl
    | cons request requests =>
      simpa [requests, exchangeNonemptyM] using
        Batch.check_truthful
          (truth (componentRequests job occurrence context plan))
  have finalWithin : final.size ≤ min limit Batch.maxInputBytes := by
    simpa [assembled] using within.2
  have finalRequestWithin : Batch.WithinLimit
      ([finalRequest job occurrence context plan final].map Batch.Request.input) limit := by
    intro input member
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    subst input
    exact finalWithin
  have finalPlanned := Batch.planWithin_ok
    [finalRequest job occurrence context plan final] finalRequestWithin
  have finalChecked : Batch.check
      [finalRequest job occurrence context plan final]
      (exchange [finalRequest job occurrence context plan final]) =
      .ok [hash plan.finalPerson final] := by
    simpa [finalRequest, Batch.request] using
      Batch.check_truthful
        (truth [finalRequest job occurrence context plan final])
  unfold runPlanM
  dsimp only
  rw [componentsWithin]
  simp only
  change
    (match Batch.check
        (componentRequests job occurrence context plan)
        (exchangeNonemptyM (m := Id) exchange (componentRequests job occurrence context plan)) with
    | .error error => (Except.error (.batch error) : Except (Error contextError) Digest)
    | .ok digests =>
      match plan.finalMessage digests with
      | none => (Except.error .finalCardinality : Except (Error contextError) Digest)
      | some message =>
        match Batch.planWithin [finalRequest job occurrence context plan message] limit with
        | .error error => (Except.error (.batch error) : Except (Error contextError) Digest)
        | .ok requests =>
          match Batch.check requests (exchange requests) with
          | .error error => (Except.error (.batch error) : Except (Error contextError) Digest)
          | .ok [digest] => Except.ok digest
          | .ok _ => (Except.error .finalCardinality : Except (Error contextError) Digest)) =
      Except.ok (hash plan.finalPerson final)
  rw [componentsChecked]
  simp only
  rw [assembled]
  simp only
  rw [finalPlanned]
  simp only
  rw [finalChecked]

/-- Ideal completion is a successful truthful completion of the same staged
algorithm, not a separate direct evaluator. -/
theorem runPlanM_ideal {contextError : Type} (hash : Interpretation) (job occurrence : Nat)
    (context : Context) (plan : Plan) {limit : Nat}
    (within : WithinLimit hash plan limit) (final : ByteArray)
    (assembled : plan.finalMessage
      (plan.componentMessages.map fun message => hash message.2.1 message.2.2) = some final) :
    runPlanM (m := Id) (contextError := contextError) (Batch.ideal hash) job occurrence context plan limit =
      .ok (hash plan.finalPerson final) :=
  runPlanM_truthful hash (Batch.ideal hash)
    (fun requests => Batch.ideal_truthful hash requests)
    job occurrence context plan within final assembled

end Zcash.Transaction.SignatureDigest.Staged
