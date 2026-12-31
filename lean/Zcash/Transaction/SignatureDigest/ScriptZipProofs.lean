module

public import Zcash.Transaction.SignatureDigest.ScriptZipExec
public import Zcash.Transaction.SignatureDigest.StagedProofs
public import Zcash.Transaction.SignatureDigest.V3.BatchProofs
public import Zcash.Transaction.SignatureDigest.V4.BatchProofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.ScriptZip

open Zcash.Primitives.Blake2b256

attribute [local simp] bind pure Except.bind Except.pure

theorem digest_iff (hash : Interpretation) (view : View) (ctx : Context)
    (wire : view.Wire) (d : Digest) :
    digest hash view ctx = .ok d ↔ DigestSpec hash view ctx d := by
  cases view with
  | v3 view =>
    have h := V3.digest_iff hash view ctx wire d
    cases hd : V3.digest hash view ctx <;>
      simp [digest, DigestSpec, hd, Except.mapError] at h ⊢ <;> assumption
  | v4 view =>
    have h := V4.digest_iff hash view ctx wire d
    cases hd : V4.digest hash view ctx <;>
      simp [digest, DigestSpec, hd, Except.mapError] at h ⊢ <;> assumption

private theorem component_digests (hash : Interpretation) (job txIndex signingRequest : Nat)
    (view : View) (ctx : Context) (planned : Plan) :
    (componentRequests job txIndex signingRequest view ctx planned).map
      (fun r => hash r.personalization r.input) =
    planned.componentMessages.map (fun m => hash m.2.1 m.2.2) := by
  simp [componentRequests, Staged.componentRequests, Batch.plan, Batch.request, scopeRequest,
    List.map_map, Function.comp_def]

private theorem component_checked (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) (planned : Plan) :
    Batch.check (componentRequests job txIndex signingRequest view ctx planned)
      (Staged.exchangeNonemptyM (m := Id) exchange
        (componentRequests job txIndex signingRequest view ctx planned)) =
      .ok (planned.componentMessages.map fun m => hash m.2.1 m.2.2) := by
  rw [← component_digests hash job txIndex signingRequest view ctx planned]
  cases requests : componentRequests job txIndex signingRequest view ctx planned with
  | nil => rfl
  | cons r rs =>
    simpa [requests, Staged.exchangeNonemptyM] using
      Batch.check_truthful (truth (componentRequests job txIndex signingRequest view ctx planned))

private theorem final_checked (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) (planned : Plan)
    (message : ByteArray) :
    Batch.check [finalRequest job txIndex signingRequest view ctx planned message]
      (exchange [finalRequest job txIndex signingRequest view ctx planned message]) =
      .ok [hash planned.finalPerson message] := by
  simpa [finalRequest, Staged.finalRequest, Batch.request, scopeRequest] using
    Batch.check_truthful (truth [finalRequest job txIndex signingRequest view ctx planned message])

theorem plan_context_iff (view : View) (ctx : Context) :
    (∃ planned, plan view ctx = .ok planned) ↔ ContextValid view ctx := by
  cases view with
  | v3 v =>
    simp only [plan, ContextValid]
    cases hp : V3.plan v ctx with
    | error e =>
      have invalid : ¬ V3.ContextValid v ctx := by
        intro valid
        obtain ⟨p, h⟩ := (V3.plan_context_iff v ctx).mpr valid
        rw [hp] at h
        cases h
      simp [Except.mapError, invalid]
    | ok p =>
      have valid := (V3.plan_context_iff v ctx).mp ⟨p, hp⟩
      simp [Except.mapError, valid]
  | v4 v =>
    simp only [plan, ContextValid]
    cases hp : V4.plan v ctx with
    | error e =>
      have invalid : ¬ V4.ContextValid v ctx := by
        intro valid
        obtain ⟨p, h⟩ := (V4.plan_context_iff v ctx).mpr valid
        rw [hp] at h
        cases h
      simp [Except.mapError, invalid]
    | ok p =>
      have valid := (V4.plan_context_iff v ctx).mp ⟨p, hp⟩
      simp [Except.mapError, valid]

theorem plan_finalMessage (hash : Interpretation) (view : View) (ctx : Context)
    (planned : Plan) (hp : plan view ctx = .ok planned) :
    ∃ message, planned.finalMessage
      (planned.componentMessages.map fun m => hash m.2.1 m.2.2) = some message := by
  cases view with
  | v3 v =>
    cases h : V3.plan v ctx with
    | error e => simp [plan, h, Except.mapError] at hp
    | ok p =>
      have eq : p = planned := by simpa [plan, h, Except.mapError] using hp
      subst p
      exact V3.plan_finalMessage hash h
  | v4 v =>
    cases h : V4.plan v ctx with
    | error e => simp [plan, h, Except.mapError] at hp
    | ok p =>
      have eq : p = planned := by simpa [plan, h, Except.mapError] using hp
      subst p
      exact V4.plan_finalMessage hash h

theorem runPlanM_truthful (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) (planned : Plan)
    (message : ByteArray)
    (assembled : planned.finalMessage
      (planned.componentMessages.map fun m => hash m.2.1 m.2.2) = some message) :
    runPlanM (m := Id) exchange job txIndex signingRequest view ctx planned =
      .ok (hash planned.finalPerson message) := by
  have checked := component_checked hash exchange truth job txIndex signingRequest view ctx planned
  have final := final_checked hash exchange truth job txIndex signingRequest view ctx planned message
  simp [runPlanM, checked, assembled, final]

theorem digestM_eq (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) :
    digestM (m := Id) exchange job txIndex signingRequest view ctx = digest hash view ctx := by
  have run p (hp : plan view ctx = .ok p) :
      ∃ msg, p.finalMessage (p.componentMessages.map fun m => hash m.2.1 m.2.2) = some msg ∧
        runPlanM (m := Id) exchange job txIndex signingRequest view ctx p =
          .ok (hash p.finalPerson msg) := by
    obtain ⟨msg, assembled⟩ := plan_finalMessage hash view ctx p hp
    exact ⟨msg, assembled, runPlanM_truthful hash exchange truth job txIndex signingRequest
      view ctx p msg assembled⟩
  cases view with
  | v3 v =>
    cases h : V3.plan v ctx with
    | error e => simp [digestM, plan, digest, V3.digest, h, Except.mapError]
    | ok p =>
      obtain ⟨_, assembled, staged⟩ := run p (by simp [plan, h, Except.mapError])
      simp [digestM, plan, digest, V3.digest, h, Except.mapError, assembled, staged]
  | v4 v =>
    cases h : V4.plan v ctx with
    | error e => simp [digestM, plan, digest, V4.digest, h, Except.mapError]
    | ok p =>
      obtain ⟨_, assembled, staged⟩ := run p (by simp [plan, h, Except.mapError])
      simp [digestM, plan, digest, V4.digest, h, Except.mapError, assembled, staged]

theorem digestM_sound (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) (d : Digest)
    (ok : digestM (m := Id) exchange job txIndex signingRequest view ctx = .ok d) :
    digest hash view ctx = .ok d :=
  (digestM_eq hash exchange truth job txIndex signingRequest view ctx).symm.trans ok

/-- Every valid context completes with truthful typed replies. A transport
providing such replies must separately cover the reached request extents. -/
theorem digestM_progress (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context)
    (valid : ContextValid view ctx) :
    ∃ d, digestM (m := Id) exchange job txIndex signingRequest view ctx = .ok d ∧
      digest hash view ctx = .ok d := by
  obtain ⟨planned, hp⟩ := (plan_context_iff view ctx).mpr valid
  obtain ⟨message, assembled⟩ := plan_finalMessage hash view ctx planned hp
  have run := runPlanM_truthful hash exchange truth job txIndex signingRequest view ctx planned
    message assembled
  have complete : digestM (m := Id) exchange job txIndex signingRequest view ctx =
      .ok (hash planned.finalPerson message) := by
    simp [digestM, hp, run]
  exact ⟨_, complete, digestM_sound hash exchange truth _ _ _ _ _ _ complete⟩

theorem digestM_truthful_iff (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context)
    (wire : view.Wire) (d : Digest) :
    digestM (m := Id) exchange job txIndex signingRequest view ctx = .ok d ↔
      DigestSpec hash view ctx d := by
  rw [digestM_eq hash exchange truth job txIndex signingRequest view ctx, digest_iff hash view ctx wire d]

/-- Scoping does not alter, omit, duplicate, or reorder the owner's stage,
personalization, and preimage schedule. -/
theorem componentRequests_messages (job txIndex signingRequest : Nat) (view : View)
    (ctx : Context) (planned : Plan) :
    (componentRequests job txIndex signingRequest view ctx planned).map
      (fun r => (r.stage, r.personalization, r.input)) = planned.componentMessages := by
  simpa [componentRequests, scopeRequest, List.map_map, Function.comp_def,
    Staged.componentRequests] using
    Batch.plan_messages job txIndex ctx.targetIndex planned.componentMessages

/-- Component request scoping preserves the transaction and trial identity,
including the originally selected transparent-input index. -/
theorem componentRequests_scope (job txIndex signingRequest : Nat) (view : View)
    (ctx : Context) (planned : Plan) (r : Batch.Request)
    (member : r ∈ componentRequests job txIndex signingRequest view ctx planned) :
    r.job = job ∧ r.occurrence = txIndex ∧ r.index = ctx.targetIndex ∧
      r.signingRequest = some signingRequest ∧ r.version = some view.version := by
  simp only [componentRequests, List.mem_map] at member
  obtain ⟨original, originalMember, rfl⟩ := member
  simp only [Staged.componentRequests, Batch.plan, List.mem_map] at originalMember
  obtain ⟨message, _, rfl⟩ := originalMember
  simp [scopeRequest, Batch.request]

theorem finalRequest_scope (job txIndex signingRequest : Nat) (view : View)
    (ctx : Context) (planned : Plan) (message : ByteArray) :
    let r := finalRequest job txIndex signingRequest view ctx planned message
    r.job = job ∧ r.occurrence = txIndex ∧ r.index = ctx.targetIndex ∧
      r.signingRequest = some signingRequest ∧ r.version = some view.version ∧
      r.input = message := by
  simp [finalRequest, scopeRequest, Staged.finalRequest, Batch.request]

end Zcash.Transaction.SignatureDigest.ScriptZip
