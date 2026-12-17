module

public import Zcash.Transaction.SignatureDigest.V3.ComponentProofs
public import Zcash.Transaction.V3.Proofs

@[expose] public section

namespace Zcash.Transaction.SignatureDigest.V3

open Zcash.Encoding.Fields
open Zcash.Primitives.Blake2b256
attribute [local simp] bind pure Except.bind Except.pure

private def canonicalPlan (view : Zcash.Transaction.V3.View) (context : Context) : Plan :=
  ⟨componentMessages view context, assembleFinalMessage view context, finalPersonalization context.branchId⟩

private theorem target_ok_iff (view : Zcash.Transaction.V3.View) (context : Context) :
    checkTarget view context = .ok () ↔
      match context.target with
      | .noTransparentInput => True
      | .transparent index scriptCode amount =>
        index < view.inputs.length ∧ scriptCode.size ≤ maxCompactSize64 ∧ I64InRange amount := by
  cases target : context.target with
  | noTransparentInput => simp [checkTarget, target]
  | transparent index scriptCode amount =>
    cases found : view.inputs[index]? with
    | none =>
      have outside := Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp found)
      simp [checkTarget, target, outside]
    | some input =>
      have inside := (List.getElem?_eq_some_iff.mp found).choose
      by_cases script : scriptCode.size ≤ maxCompactSize64 <;> by_cases value : I64InRange amount <;>
        simp [checkTarget, target, inside, script, value]

private theorem joinAuthorization_ok_iff (view : Zcash.Transaction.V3.View) :
    checkJoinSplitAuthorization view = .ok () ↔
      view.joinSplits.isEmpty = true ∨ view.authorization.isSome := by
  cases joins : view.joinSplits.isEmpty <;> cases auth : view.authorization <;>
    simp [checkJoinSplitAuthorization, joins, auth]

private theorem plan_ok_iff (view : Zcash.Transaction.V3.View) (context : Context) (planned : Plan) :
    plan view context = .ok planned ↔ ContextValid view context ∧ planned = canonicalPlan view context := by
  have checks : ContextValid view context ↔
      checkJoinSplitAuthorization view = .ok () ∧ checkTarget view context = .ok () :=
    and_congr (joinAuthorization_ok_iff view).symm (target_ok_iff view context).symm
  rw [checks]
  cases target : checkTarget view context <;> cases auth : checkJoinSplitAuthorization view <;>
    simp [plan, target, auth, canonicalPlan, eq_comm]

/-- The executable chooses a plan exactly for the independently valid raw
context; this does not authenticate the manually supplied view or branch. -/
theorem plan_context_iff (view : Zcash.Transaction.V3.View) (context : Context) :
    (∃ planned, plan view context = .ok planned) ↔ ContextValid view context := by
  constructor
  · rintro ⟨planned, computed⟩
    exact ((plan_ok_iff view context planned).mp computed).1
  · intro valid
    exact ⟨_, (plan_ok_iff view context _).mpr ⟨valid, rfl⟩⟩

private def prevoutDigest (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) : Digest :=
  if anyoneCanPay context.rawHashType then zero else hash prevoutsPersonalization (prevoutsMessage view)

private def sequenceDigest (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) : Digest :=
  if anyoneCanPay context.rawHashType || isNone context.rawHashType || isSingle context.rawHashType then
    zero
  else hash sequencePersonalization (sequenceMessage view)

private def outputDigest (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) : Digest :=
  ((selectedOutputMessage view context).map (hash outputsPersonalization)).getD zero

private def joinSplitDigest (hash : Interpretation) (view : Zcash.Transaction.V3.View) : Digest :=
  if view.joinSplits.isEmpty then zero else hash joinSplitsPersonalization (joinSplitsMessage view)

private theorem active_component_eq_iff (digest : Digest) (hash : ByteArray → Digest)
    (source : ByteArray → Prop) (serialized : ByteArray)
    (exactBytes : ∀ bytes, source bytes ↔ bytes = serialized) :
    (∃ bytes, source bytes ∧ digest = hash bytes) ↔ digest = hash serialized := by
  constructor
  · rintro ⟨bytes, encoded, computed⟩
    rwa [(exactBytes bytes).mp encoded] at computed
  · intro computed
    exact ⟨serialized, (exactBytes _).mpr rfl, computed⟩

private theorem optional_component_eq_iff (digest : Digest) (hash : ByteArray → Digest)
    (source : ByteArray → Prop) (serialized : Option ByteArray)
    (exactBytes : ∀ bytes, serialized = some bytes ↔ source bytes) :
    ((∃ bytes, source bytes ∧ digest = hash bytes) ∨ ((¬ ∃ bytes, source bytes) ∧ digest = zero)) ↔
      digest = (serialized.map hash).getD zero := by
  cases serialized with
  | none =>
    simp [← exactBytes]
  | some message =>
    have present : source message := (exactBytes message).mp rfl
    constructor
    · rintro (⟨bytes, sourceBytes, computed⟩ | ⟨absent, _⟩)
      · rw [← Option.some.inj ((exactBytes bytes).mpr sourceBytes)] at computed
        exact computed
      · exact False.elim (absent ⟨message, present⟩)
    · intro computed
      exact Or.inl ⟨message, present, computed⟩

private theorem component_selection_eq_iff (hash : Interpretation) {view : Zcash.Transaction.V3.View}
    (context : Context) (wire : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next)
    (valid : ContextValid view context) (prevouts sequences outputs joins : Digest) :
    ComponentSelection hash view context prevouts sequences outputs joins ↔
      prevouts = prevoutDigest hash view context ∧ sequences = sequenceDigest hash view context ∧
        outputs = outputDigest hash view context ∧ joins = joinSplitDigest hash view := by
  unfold ComponentSelection prevoutDigest sequenceDigest outputDigest joinSplitDigest
  have p := active_component_eq_iff prevouts (hash prevoutsPersonalization) (PrevoutsMessage view)
    (prevoutsMessage view) (prevoutsMessage_eq_iff view)
  have s := active_component_eq_iff sequences (hash sequencePersonalization) (SequenceMessage view)
    (sequenceMessage view) (sequenceMessage_eq_iff view)
  have o := optional_component_eq_iff outputs (hash outputsPersonalization) (SelectedOutputMessage view context)
    (selectedOutputMessage view context) (selectedOutputMessage_iff wire context)
  have j : (if view.joinSplits.isEmpty then joins = zero else
      ∃ bytes, JoinSplitsMessage view bytes ∧ joins = hash joinSplitsPersonalization bytes) ↔
      joins = (if view.joinSplits.isEmpty then zero else hash joinSplitsPersonalization (joinSplitsMessage view)) := by
    cases empty : view.joinSplits.isEmpty with
    | true => simp
    | false =>
      have hasAuthorization := valid.1.resolve_left (by simp [empty])
      cases authorization : view.authorization with
      | none => simp [authorization] at hasAuthorization
      | some auth =>
        exact active_component_eq_iff joins (hash joinSplitsPersonalization) (JoinSplitsMessage view)
          (joinSplitsMessage view) (joinSplitsMessage_eq_iff authorization)
  rw [o, j]
  split <;> split <;> simp [p, s]

private theorem assemble_components (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) :
    assembleFinalMessage view context
      ((componentMessages view context).map fun entry => hash entry.2.1 entry.2.2) =
      finalMessage view context (prevoutDigest hash view context) (sequenceDigest hash view context)
        (outputDigest hash view context) (joinSplitDigest hash view) := by
  unfold assembleFinalMessage componentMessages prevoutDigest sequenceDigest outputDigest joinSplitDigest
  rw [outputsActive_eq_isSome]
  generalize anyoneCanPay context.rawHashType = acp
  generalize (acp || isNone context.rawHashType || isSingle context.rawHashType) = suppressSequence
  generalize selectedOutputMessage view context = output
  generalize view.joinSplits.isEmpty = emptyJoins
  cases acp <;> cases suppressSequence <;> cases output <;> cases emptyJoins <;> rfl

/-- A successful plan consumes exactly its own active-only component list.
No surplus or missing hash slot is needed to construct the final preimage. -/
theorem plan_finalMessage (hash : Interpretation) {view : Zcash.Transaction.V3.View}
    {context : Context} {planned : Plan} (plannedOk : plan view context = .ok planned) :
    ∃ message, planned.finalMessage
      (planned.componentMessages.map fun component => hash component.2.1 component.2.2) = some message := by
  obtain ⟨valid, rfl⟩ := (plan_ok_iff view context planned).mp plannedOk
  change ∃ message, assembleFinalMessage view context
    ((componentMessages view context).map fun entry => hash entry.2.1 entry.2.2) = some message
  rw [assemble_components]
  cases target : context.target with
  | noTransparentInput => simp [finalMessage, target]
  | transparent inputIndex scriptCode amount =>
    have limits := valid.2
    rw [target] at limits
    cases found : view.inputs[inputIndex]? with
    | none => exact (Nat.not_lt_of_ge (List.getElem?_eq_none_iff.mp found) limits.1).elim
    | some input => simp [finalMessage, target, found]

private theorem digest_planned (hash : Interpretation) (view : Zcash.Transaction.V3.View)
    (context : Context) (valid : ContextValid view context) :
    digest hash view context =
      match finalMessage view context (prevoutDigest hash view context) (sequenceDigest hash view context)
          (outputDigest hash view context) (joinSplitDigest hash view) with
      | none => .error .missingAuthorization
      | some message => .ok (hash (finalPersonalization context.branchId) message) := by
  rw [digest, (plan_ok_iff view context _).mpr ⟨valid, rfl⟩]
  simp [canonicalPlan, assemble_components] <;> rfl

/-- Source/executable equivalence for a valid original V3 view and full raw
context, under the same supplied personalized hash interpretation. -/
theorem digest_iff (hash : Interpretation) (view : Zcash.Transaction.V3.View) (context : Context)
    (wire : Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next) (result : Digest) :
    digest hash view context = .ok result ↔ DigestSpec hash view context result := by
  constructor
  · intro computed
    have valid : ContextValid view context := by
      cases planned : plan view context with
      | error error => simp [digest, planned] at computed
      | ok plan => exact (plan_context_iff view context).mp ⟨plan, planned⟩
    rw [digest_planned hash view context valid] at computed
    let prevouts := prevoutDigest hash view context
    let sequences := sequenceDigest hash view context
    let outputs := outputDigest hash view context
    let joins := joinSplitDigest hash view
    cases encoded : finalMessage view context prevouts sequences outputs joins with
    | none => simp [prevouts, sequences, outputs, joins, encoded] at computed
    | some message =>
      dsimp only [prevouts, sequences, outputs, joins] at encoded
      have resultEq : hash (finalPersonalization context.branchId) message = result := by
        simpa [encoded] using computed
      exact ⟨wire, valid, prevouts, sequences, outputs, joins, finalPersonalization context.branchId, message,
        (component_selection_eq_iff hash context wire valid _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩,
        (finalPersonalization_iff _ _).mp rfl, (finalMessage_iff valid _ _ _ _ _).mp encoded, resultEq.symm⟩
  · rintro ⟨_, valid, prevouts, sequences, outputs, joins, person, message, components, personalized, encoded, resultEq⟩
    obtain ⟨p, s, o, j⟩ := (component_selection_eq_iff hash context wire valid _ _ _ _).mp components
    have computed := (finalMessage_iff valid _ _ _ _ _).mpr encoded
    rw [p, s, o, j] at computed
    rw [digest_planned hash view context valid, computed, (finalPersonalization_iff _ _).mpr personalized, resultEq]

/-- On one valid wire view the same interpretation and raw context cannot
produce two different source digests. -/
theorem digestSpec_deterministic {hash : Interpretation} {view : Zcash.Transaction.V3.View}
    {context : Context} {first second : Digest} (left : DigestSpec hash view context first)
    (right : DigestSpec hash view context second) : first = second := by
  have bridge := digest_iff hash view context left.1
  exact Except.ok.inj ((bridge first).mpr left |>.symm.trans ((bridge second).mpr right))

/-- The exact-interval wire witness is also the wire witness the returned
view carries for view-based digest calculation. -/
theorem exactWire_at_view {cursor : Cursor} {view : Zcash.Transaction.V3.View}
    (wire : Zcash.Transaction.V3.ViewWireSpec cursor view { cursor with position := cursor.limit }) :
    Zcash.Transaction.V3.ViewWireSpec view.cursor view view.next := by
  unfold Zcash.Transaction.V3.View.next
  rw [wire.1, wire.2.2.1]
  exact wire

/-- Exact execution binds both the original cursor extent and the source digest. -/
theorem decodeExact_iff (hash : Interpretation) (cursor : Cursor) (context : Context)
    (result : Digest) (view : Zcash.Transaction.V3.View) :
    decodeExact hash cursor context = .ok (result, view) ↔
      Zcash.Transaction.V3.ViewWireSpec cursor view { cursor with position := cursor.limit } ∧
        DigestSpec hash view context result := by
  constructor
  · intro computed
    cases decoded : Zcash.Transaction.V3.decodeExact cursor with
    | error error => simp [decodeExact, Except.mapError, decoded] at computed
    | ok actual =>
      cases calculated : digest hash actual context with
      | error error => simp [decodeExact, Except.mapError, decoded, calculated] at computed
      | ok observed =>
        have eq : observed = result ∧ actual = view := by
          simpa [decodeExact, Except.mapError, decoded, calculated] using computed
        obtain ⟨observedEq, actualEq⟩ := eq
        subst observed
        subst actual
        have wire := (Zcash.Transaction.V3.decodeExact_view_iff cursor view).mp decoded
        exact ⟨wire, (digest_iff hash view context (exactWire_at_view wire) result).mp calculated⟩
  · rintro ⟨wire, specified⟩
    have decoded := (Zcash.Transaction.V3.decodeExact_view_iff cursor view).mpr wire
    have calculated := (digest_iff hash view context (exactWire_at_view wire) result).mpr specified
    simp [decodeExact, Except.mapError, decoded, calculated]

end Zcash.Transaction.SignatureDigest.V3
