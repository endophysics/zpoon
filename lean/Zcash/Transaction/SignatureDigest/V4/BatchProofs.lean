module

public import Zcash.Transaction.SignatureDigest.StagedProofs
public import Zcash.Transaction.SignatureDigest.V4.Batches
public import Zcash.Transaction.SignatureDigest.V4.Proofs
public import Zcash.Transaction.V4.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V4.Batches

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Blake2b256

attribute [local simp] bind pure Except.bind Except.pure

/-- Readiness consists of independent context validity and the applicable
primitive-input limits for the derived plan. No final result is assumed. -/
def ExactContextWithin (hash : Interpretation) (view : Zcash.Transaction.V4.View)
    (context : Context) (limit : Nat := Batch.maxInputBytes) : Prop :=
  ContextValid view context ∧ ∀ planned, V4.plan view context = .ok planned →
    Staged.WithinLimit hash planned limit

private theorem exactWire_at_view {cursor : Cursor} {view : Zcash.Transaction.V4.View}
    (parsed : Zcash.Transaction.V4.ViewWireSpec cursor view { cursor with position := cursor.limit }) :
    Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next := by
  have endpoint : view.next = { cursor with position := cursor.limit } := by
    simp [Zcash.Transaction.V4.View.next, parsed.1, parsed.2.2.1]
  simpa only [parsed.1, endpoint] using parsed

/-- Correctly associated, truthful primitive replies compute the independent
V4 digest relation for this original view, subject to the selected limits. -/
theorem runM_truthful_iff (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (exchange requests))
    (job occurrence : Nat) (view : Zcash.Transaction.V4.View) (context : Context) (limit : Nat)
    (wire : Zcash.Transaction.V4.ViewWireSpec view.cursor view view.next)
    (ready : ExactContextWithin hash view context limit) (result : Digest) :
    runM (m := Id) exchange job occurrence view context limit = .ok result ↔
      DigestSpec hash view context result := by
  obtain ⟨planned, planOk⟩ := (plan_context_iff view context).mpr ready.1
  obtain ⟨message, assembled⟩ := plan_finalMessage hash planOk
  have staged : runM (m := Id) exchange job occurrence view context limit =
      .ok (hash planned.finalPerson message) := by
    unfold runM
    rw [planOk]
    exact Staged.runPlanM_truthful hash exchange truth job occurrence context planned
      (ready.2 planned planOk) message assembled
  have direct : digest hash view context = .ok (hash planned.finalPerson message) := by
    simp [digest, planOk, assembled]
  rw [← digest_iff hash view context wire result, staged, direct]
  constructor <;> intro ok <;> exact congrArg Except.ok (Except.ok.inj ok)

/-- The actual checked staged endpoint refines both the independent whole
source interval and ZIP 243. `truth` assumes the meaning of primitive replies,
not marshalling, subprocess authenticity, or the correctness of BLAKE2b. -/
theorem decodeExact_truthful_iff (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ requests, Batch.Truthful hash requests (exchange requests))
    (job occurrence : Nat) (cursor : Cursor) (context : Context)
    (view : Zcash.Transaction.V4.View) (result : Digest) (limit : Nat)
    (ready : ExactContextWithin hash view context limit) :
    decodeExact exchange job occurrence cursor context limit = .ok (result, view) ↔
      Zcash.Transaction.V4.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        DigestSpec hash view context result := by
  constructor
  · intro computed
    cases parsed : Zcash.Transaction.V4.decodeExact cursor with
    | error error => simp [decodeExact, decodeExactM, parsed] at computed
    | ok actual =>
      cases calculated : runM (m := Id) exchange job occurrence actual context limit with
      | error error => simp [decodeExact, decodeExactM, parsed, calculated] at computed
      | ok observed =>
        have same : observed = result ∧ actual = view := by
          simpa [decodeExact, decodeExactM, parsed, calculated] using computed
        obtain ⟨resultEq, viewEq⟩ := same
        subst observed
        subst actual
        have wire := (Zcash.Transaction.V4.decodeExact_view_iff cursor view).mp parsed
        exact ⟨wire, (runM_truthful_iff hash exchange truth job occurrence view context limit
          (exactWire_at_view wire) ready result).mp calculated⟩
  · rintro ⟨wire, specifies⟩
    have parsed := (Zcash.Transaction.V4.decodeExact_view_iff cursor view).mpr wire
    have calculated := (runM_truthful_iff hash exchange truth job occurrence view context limit
      (exactWire_at_view wire) ready result).mpr specifies
    simp [decodeExact, decodeExactM, parsed, calculated]

/-- The ideal provider completes the very same staged endpoint. This needs
no execution premise and entails exact interval exhaustion. -/
theorem decodeExact_ideal (hash : Interpretation) (job occurrence : Nat)
    (cursor : Cursor) (context : Context) (view : Zcash.Transaction.V4.View) (limit : Nat)
    (wire : Zcash.Transaction.V4.ViewWireSpec cursor view { cursor with position := cursor.limit })
    (ready : ExactContextWithin hash view context limit) :
    ∃ result, DigestSpec hash view context result ∧
      decodeExact (Batch.ideal hash) job occurrence cursor context limit = .ok (result, view) := by
  obtain ⟨planned, planOk⟩ := (plan_context_iff view context).mpr ready.1
  obtain ⟨message, assembled⟩ := plan_finalMessage hash planOk
  have calculated : runM (m := Id) (Batch.ideal hash) job occurrence view context limit =
      .ok (hash planned.finalPerson message) := by
    unfold runM
    rw [planOk]
    exact Staged.runPlanM_ideal hash job occurrence context planned
      (ready.2 planned planOk) message assembled
  have parsed := (Zcash.Transaction.V4.decodeExact_view_iff cursor view).mpr wire
  have checked : decodeExact (Batch.ideal hash) job occurrence cursor context limit =
      .ok (hash planned.finalPerson message, view) := by
    simp [decodeExact, decodeExactM, parsed, calculated]
  exact ⟨_, ((decodeExact_truthful_iff hash (Batch.ideal hash) (Batch.ideal_truthful hash)
    job occurrence cursor context view _ limit ready).mp checked).2, checked⟩

end Zcash.Transaction.SignatureDigest.V4.Batches
