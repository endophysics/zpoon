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

private theorem component_inputs (job txIndex signingRequest : Nat)
    (view : View) (ctx : Context) (planned : Plan) :
    (componentRequests job txIndex signingRequest view ctx planned).map Batch.Request.input =
    planned.componentMessages.map (fun m => m.2.2) := by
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

private theorem runPlanM_sound (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) (planned : Plan) (d : Digest)
    (ok : runPlanM (m := Id) exchange job txIndex signingRequest view ctx planned = .ok d) :
    ∃ message, planned.finalMessage
      (planned.componentMessages.map fun m => hash m.2.1 m.2.2) = some message ∧
      hash planned.finalPerson message = d := by
  have checked := component_checked hash exchange truth job txIndex signingRequest view ctx planned
  unfold runPlanM at ok
  dsimp only at ok
  cases h : Batch.planWithin (componentRequests job txIndex signingRequest view ctx planned) with
  | error e => simp [h] at ok
  | ok requests =>
    have req : requests = componentRequests job txIndex signingRequest view ctx planned := by
      unfold Batch.planWithin at h
      dsimp only at h
      split at h <;> simp_all
    subst requests
    rw [h] at ok
    change (match Batch.check (componentRequests job txIndex signingRequest view ctx planned)
        (Staged.exchangeNonemptyM (m := Id) exchange
          (componentRequests job txIndex signingRequest view ctx planned)) with
      | .error error => (Except.error (.batch error) : Except Error Digest)
      | .ok digests =>
        match planned.finalMessage digests with
        | none => .error .finalCardinality
        | some message =>
          match Batch.planWithin [finalRequest job txIndex signingRequest view ctx planned message] with
          | .error error => .error (.batch error)
          | .ok requests =>
            match Batch.check requests (exchange requests) with
            | .error error => .error (.batch error)
            | .ok [digest] => .ok digest
            | .ok _ => .error .finalCardinality) = .ok d at ok
    rw [checked] at ok
    simp only at ok
    cases assembled : planned.finalMessage
        (planned.componentMessages.map fun m => hash m.2.1 m.2.2) with
    | none => simp [assembled] at ok
    | some message =>
      rw [assembled] at ok
      simp only at ok
      cases hf : Batch.planWithin [finalRequest job txIndex signingRequest view ctx planned message] with
      | error e => simp [hf] at ok
      | ok requests =>
        have req : requests = [finalRequest job txIndex signingRequest view ctx planned message] := by
          unfold Batch.planWithin at hf
          dsimp only at hf
          split at hf <;> simp_all
        subst requests
        rw [hf] at ok
        dsimp only at ok
        rw [final_checked hash exchange truth job txIndex signingRequest view ctx planned message] at ok
        exact ⟨message, rfl, by simpa using ok⟩

theorem digestM_sound (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context) (d : Digest)
    (ok : digestM (m := Id) exchange job txIndex signingRequest view ctx = .ok d) :
    digest hash view ctx = .ok d := by
  cases view with
  | v3 v =>
    cases hp : V3.plan v ctx with
    | error e => simp [digestM, plan, hp, Except.mapError] at ok
    | ok p =>
      have run : runPlanM (m := Id) exchange job txIndex signingRequest (.v3 v) ctx p = .ok d := by
        simpa [digestM, plan, hp, Except.mapError] using ok
      obtain ⟨message, assembled, result⟩ := runPlanM_sound hash exchange truth _ _ _ _ _ _ _ run
      simp [digest, V3.digest, hp, assembled, result, Except.mapError]
  | v4 v =>
    cases hp : V4.plan v ctx with
    | error e => simp [digestM, plan, hp, Except.mapError] at ok
    | ok p =>
      have run : runPlanM (m := Id) exchange job txIndex signingRequest (.v4 v) ctx p = .ok d := by
        simpa [digestM, plan, hp, Except.mapError] using ok
      obtain ⟨message, assembled, result⟩ := runPlanM_sound hash exchange truth _ _ _ _ _ _ _ run
      simp [digest, V4.digest, hp, assembled, result, Except.mapError]

/-- Resource readiness is separate from representability and from primitive
truthfulness; it imposes no successful-execution assumption. -/
def Ready (hash : Interpretation) (view : View) (ctx : Context) : Prop :=
  ContextValid view ctx ∧ ∀ planned, plan view ctx = .ok planned →
    Staged.WithinLimit hash planned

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
    (within : Staged.WithinLimit hash planned) (message : ByteArray)
    (assembled : planned.finalMessage
      (planned.componentMessages.map fun m => hash m.2.1 m.2.2) = some message) :
    runPlanM (m := Id) exchange job txIndex signingRequest view ctx planned =
      .ok (hash planned.finalPerson message) := by
  have withinComponents : Batch.WithinLimit
      ((componentRequests job txIndex signingRequest view ctx planned).map Batch.Request.input) := by
    simpa [component_inputs] using within.1
  have cp := Batch.planWithin_ok _ withinComponents
  have checked := component_checked hash exchange truth job txIndex signingRequest view ctx planned
  have finalBound : message.size ≤ min Batch.maxInputBytes Batch.maxInputBytes := by
    simpa [assembled] using within.2
  have finalWithin : Batch.WithinLimit
      ([finalRequest job txIndex signingRequest view ctx planned message].map Batch.Request.input) := by
    intro input member
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    subst input
    simpa [finalRequest, Staged.finalRequest, Batch.request, scopeRequest] using finalBound
  have fp := Batch.planWithin_ok _ finalWithin
  unfold runPlanM
  dsimp only
  rw [cp]
  change (match Batch.check (componentRequests job txIndex signingRequest view ctx planned)
      (Staged.exchangeNonemptyM (m := Id) exchange
        (componentRequests job txIndex signingRequest view ctx planned)) with
    | .error error => (Except.error (.batch error) : Except Error Digest)
    | .ok digests =>
      match planned.finalMessage digests with
      | none => .error .finalCardinality
      | some message =>
        match Batch.planWithin [finalRequest job txIndex signingRequest view ctx planned message] with
        | .error error => .error (.batch error)
        | .ok requests =>
          match Batch.check requests (exchange requests) with
          | .error error => .error (.batch error)
          | .ok [digest] => .ok digest
          | .ok _ => .error .finalCardinality) = .ok (hash planned.finalPerson message)
  rw [checked]
  dsimp only
  rw [assembled]
  dsimp only
  rw [fp]
  dsimp only
  rw [final_checked hash exchange truth job txIndex signingRequest view ctx planned message]

/-- Every valid, resource-bounded context completes with truthful primitives. -/
theorem digestM_progress (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context)
    (ready : Ready hash view ctx) :
    ∃ d, digestM (m := Id) exchange job txIndex signingRequest view ctx = .ok d ∧
      digest hash view ctx = .ok d := by
  obtain ⟨planned, hp⟩ := (plan_context_iff view ctx).mpr ready.1
  obtain ⟨message, assembled⟩ := plan_finalMessage hash view ctx planned hp
  have run := runPlanM_truthful hash exchange truth job txIndex signingRequest view ctx planned
    (ready.2 planned hp) message assembled
  have complete : digestM (m := Id) exchange job txIndex signingRequest view ctx =
      .ok (hash planned.finalPerson message) := by
    simp [digestM, hp, run]
  exact ⟨_, complete, digestM_sound hash exchange truth _ _ _ _ _ _ complete⟩

theorem digestM_truthful_iff (hash : Interpretation)
    (exchange : List Batch.Request → List Batch.Reply)
    (truth : ∀ req, Batch.Truthful hash req (exchange req))
    (job txIndex signingRequest : Nat) (view : View) (ctx : Context)
    (wire : view.Wire) (ready : Ready hash view ctx) (d : Digest) :
    digestM (m := Id) exchange job txIndex signingRequest view ctx = .ok d ↔
      DigestSpec hash view ctx d := by
  obtain ⟨observed, run, pureRun⟩ := digestM_progress hash exchange truth job txIndex signingRequest view ctx ready
  rw [← digest_iff hash view ctx wire d, run, pureRun]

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
