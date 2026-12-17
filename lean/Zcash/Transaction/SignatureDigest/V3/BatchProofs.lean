module

public import Zcash.Transaction.SignatureDigest.StagedProofs
public import Zcash.Transaction.SignatureDigest.V3.Batches
public import Zcash.Transaction.SignatureDigest.V3.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Primitives.Blake2b256
open Zcash.Transaction.SignatureDigest.Staged (WithinLimit runPlanM_truthful)

namespace Batches

attribute [local simp] bind pure Except.bind Except.pure

/-- Planning is performed before any transport request; under the same plan
witness, truthful staged evaluation has the stated final primitive result. -/
theorem runM_truthful (hash : Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (truth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful hash requests (exchange requests))
    (job occurrence : Nat) (view : Zcash.Transaction.V3.View) (context : Context) (plan : Plan)
    (planned : Zcash.Transaction.SignatureDigest.V3.plan view context = .ok plan)
    (within : WithinLimit hash plan) (final : ByteArray)
    (assembled : plan.finalMessage
      (plan.componentMessages.map fun message => hash message.2.1 message.2.2) = some final) :
    runM (m := Id) exchange job occurrence view context = .ok (hash plan.finalPerson final) := by
  unfold runM
  rw [planned]
  exact runPlanM_truthful hash exchange truth job occurrence context plan within final assembled


/-- Truthful checked staged execution is the core raw digest calculation. The
successful-plan theorem supplies final-message cardinality internally. -/
theorem runM_truthful_digest (hash : Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (truth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful hash requests (exchange requests))
    (job occurrence : Nat) (view : Zcash.Transaction.V3.View) (context : Context) (plan : Plan)
    (planned : Zcash.Transaction.SignatureDigest.V3.plan view context = .ok plan)
    (within : WithinLimit hash plan) :
    runM (m := Id) exchange job occurrence view context =
      (Zcash.Transaction.SignatureDigest.V3.digest hash view context).mapError Staged.Error.digest := by
  obtain ⟨message, assembled⟩ := plan_finalMessage hash planned
  have staged := runM_truthful hash exchange truth job occurrence view context plan planned within message assembled
  calc
    runM (m := Id) exchange job occurrence view context =
        .ok (hash plan.finalPerson message) := staged
    _ = (Zcash.Transaction.SignatureDigest.V3.digest hash view context).mapError Staged.Error.digest := by
      unfold Zcash.Transaction.SignatureDigest.V3.digest
      rw [planned]
      simp [Except.mapError, assembled]

/-- Ideal completion is a successful instance of the same staged refinement. -/
theorem runM_ideal_digest (hash : Interpretation) (job occurrence : Nat)
    (view : Zcash.Transaction.V3.View) (context : Context) (plan : Plan)
    (planned : Zcash.Transaction.SignatureDigest.V3.plan view context = .ok plan)
    (within : WithinLimit hash plan) :
    runM (m := Id) (Zcash.Primitives.Blake2b256.Batch.ideal hash)
      job occurrence view context =
      (Zcash.Transaction.SignatureDigest.V3.digest hash view context).mapError Staged.Error.digest :=
  runM_truthful_digest hash (Zcash.Primitives.Blake2b256.Batch.ideal hash)
    (fun requests => Zcash.Primitives.Blake2b256.Batch.ideal_truthful hash requests)
    job occurrence view context plan planned within

/-- For a valid original view, checked truthful staged success is equivalent
to the independent ZIP 143 source relation. The exchange here supplies
decoded replies, not a claim about effects of marshalling or subprocesses. -/
theorem runM_truthful_iff (hash : Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (truth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful hash requests (exchange requests))
    (job occurrence : Nat) (view : Zcash.Transaction.V3.View) (context : Context) (plan : Plan)
    (wire : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next)
    (planned : Zcash.Transaction.SignatureDigest.V3.plan view context = .ok plan)
    (within : WithinLimit hash plan) (result : Digest) :
    runM (m := Id) exchange job occurrence view context = .ok result ↔
      DigestSpec hash view context result := by
  rw [runM_truthful_digest hash exchange truth job occurrence view context plan planned within,
    ← digest_iff hash view context wire result]
  cases digest hash view context with
  | error error => simp [Except.mapError]
  | ok observed =>
    change (Except.ok observed : Except Error Digest) = .ok result ↔
      (Except.ok observed : Except Zcash.Transaction.SignatureDigest.V3.Error Digest) = .ok result
    exact ⟨fun h => congrArg Except.ok (Except.ok.inj h), fun h => congrArg Except.ok (Except.ok.inj h)⟩

/-- The ideal exchange returns a source digest without assuming a successful
staged evaluation or a separately supplied final-message witness. -/
theorem runM_ideal_source (hash : Interpretation) (job occurrence : Nat)
    (view : Zcash.Transaction.V3.View) (context : Context) (plan : Plan)
    (wire : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next)
    (planned : Zcash.Transaction.SignatureDigest.V3.plan view context = .ok plan)
    (within : WithinLimit hash plan) :
    ∃ result, DigestSpec hash view context result ∧
      runM (m := Id) (Zcash.Primitives.Blake2b256.Batch.ideal hash)
        job occurrence view context = .ok result := by
  obtain ⟨final, assembled⟩ := plan_finalMessage hash planned
  have truth := Zcash.Primitives.Blake2b256.Batch.ideal_truthful hash
  have computed := runM_truthful hash _ truth job occurrence view context plan planned within final assembled
  exact ⟨_, (runM_truthful_iff hash _ truth job occurrence view context plan wire planned within _).mp computed,
    computed⟩

/-- The raw V3 context is valid and every plan selected for it meets the
primitive input limits. This keeps staged exact-decoding completeness
independent of a caller-supplied execution result. -/
def ExactContextWithin (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) : Prop :=
  ContextValid view context ∧ ∀ planned,
    Zcash.Transaction.SignatureDigest.V3.plan view context = .ok planned →
      WithinLimit hash planned

private theorem exactContextWithin_plan (hash : Interpretation)
    (view : Zcash.Transaction.V3.View) (context : Context)
    (ready : ExactContextWithin hash view context) :
    ∃ planned, Zcash.Transaction.SignatureDigest.V3.plan view context = .ok planned ∧
      WithinLimit hash planned := by
  obtain ⟨planned, plannedOk⟩ :=
    (plan_context_iff view context).mpr ready.1
  exact ⟨planned, plannedOk, ready.2 planned plannedOk⟩

/-- Truthful staged exact decoding is equivalent to the independently
specified whole source interval and ZIP 143 digest. The readiness premise
states raw-context validity and applicable operational limits, rather than a
successful staged execution or final-message cardinality. -/
theorem decodeExact_truthful_iff (hash : Interpretation)
    (exchange : List Zcash.Primitives.Blake2b256.Batch.Request →
      List Zcash.Primitives.Blake2b256.Batch.Reply)
    (truth : ∀ requests, Zcash.Primitives.Blake2b256.Batch.Truthful hash requests (exchange requests))
    (job occurrence : Nat) (cursor : Zcash.Encoding.Fields.Cursor) (context : Context)
    (view : Zcash.Transaction.V3.View) (result : Digest)
    (ready : ExactContextWithin hash view context) :
    decodeExact exchange job occurrence cursor context = .ok (result, view) ↔
      Zcash.Transaction.V3.ViewWireSpec cursor view
        { cursor with position := cursor.limit } ∧
        DigestSpec hash view context result := by
  obtain ⟨planned, plannedOk, within⟩ := exactContextWithin_plan hash view context ready
  constructor
  · intro computed
    cases decoded : Zcash.Transaction.V3.decodeExact cursor with
    | error error =>
      simp [decodeExact, decodeExactM, decoded] at computed
    | ok actual =>
      cases ran : runM (m := Id) exchange job occurrence actual context with
      | error error =>
        simp [decodeExact, decodeExactM, decoded, ran] at computed
      | ok observed =>
        have same : observed = result ∧ actual = view := by
          simpa [decodeExact, decodeExactM, decoded, ran] using computed
        obtain ⟨observedEq, actualEq⟩ := same
        subst observed
        subst actual
        have wire := (Zcash.Transaction.V3.decodeExact_view_iff cursor view).mp decoded
        exact ⟨wire, (runM_truthful_iff hash exchange truth job occurrence view context planned
          (exactWire_at_view wire) plannedOk within result).mp ran⟩
  · rintro ⟨wire, specified⟩
    have decoded := (Zcash.Transaction.V3.decodeExact_view_iff cursor view).mpr wire
    have ran := (runM_truthful_iff hash exchange truth job occurrence view context planned
      (exactWire_at_view wire) plannedOk within result).mpr specified
    simp [decodeExact, decodeExactM, decoded, ran]

/-- The ideal provider completes exact staged decoding from the independent
whole-source grammar and raw context/limit readiness. -/
theorem decodeExact_ideal (hash : Interpretation) (job occurrence : Nat)
    (cursor : Zcash.Encoding.Fields.Cursor) (context : Context)
    (view : Zcash.Transaction.V3.View)
    (wire : Zcash.Transaction.V3.ViewWireSpec cursor view
      { cursor with position := cursor.limit })
    (ready : ExactContextWithin hash view context) :
    ∃ result, DigestSpec hash view context result ∧
      decodeExact (Zcash.Primitives.Blake2b256.Batch.ideal hash) job occurrence cursor context =
        .ok (result, view) := by
  obtain ⟨planned, plannedOk, within⟩ := exactContextWithin_plan hash view context ready
  obtain ⟨result, specified, ran⟩ := runM_ideal_source hash job occurrence view context planned
    (exactWire_at_view wire) plannedOk within
  refine ⟨result, specified, ?_⟩
  have decoded := (Zcash.Transaction.V3.decodeExact_view_iff cursor view).mpr wire
  simp [decodeExact, decodeExactM, decoded, ran]

end Batches

end Zcash.Transaction.SignatureDigest.V3
