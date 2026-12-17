module

public import Zcash.Primitives.Blake2b256.Batch.Exec

@[expose] public section

namespace Zcash.Primitives.Blake2b256.Batch

private theorem checkLoop_iff (requests : List Request) (replies : List Reply)
    (reversed output : List Digest) :
    checkLoop requests replies reversed = .ok output ↔
      ∃ digests, Checked requests replies digests ∧ reversed.reverse ++ digests = output := by
  induction requests generalizing replies reversed output with
  | nil =>
    cases replies with
    | nil =>
      constructor
      · intro same
        exact ⟨[], .nil, by simpa [checkLoop] using same⟩
      · rintro ⟨_, checked, same⟩
        cases checked
        simpa [checkLoop] using same
    | cons reply replies =>
      constructor
      · simp [checkLoop]
      · rintro ⟨_, checked, _⟩
        cases checked
  | cons request requests ih =>
    cases replies with
    | nil =>
      constructor
      · simp [checkLoop]
      · rintro ⟨_, checked, _⟩
        cases checked
    | cons reply replies =>
      by_cases association : reply.request = request
      · by_cases width : reply.digest.size = 32
        · rw [checkLoop, ite_eq_left association, dite_eq_left width, ih]
          constructor
          · rintro ⟨digests, checked, same⟩
            exact ⟨⟨reply.digest, width⟩ :: digests, .cons association rfl checked,
              by simpa [List.reverse_cons, List.append_assoc] using same⟩
          · rintro ⟨_, checked, same⟩
            cases checked with
            | @cons _ _ head _ _ tail _ bytes rest =>
              have headEq : (⟨reply.digest, width⟩ : Digest) = head := Subtype.ext bytes
              exact ⟨tail, rest, by simpa [headEq, List.reverse_cons, List.append_assoc] using same⟩
        · constructor
          · simp [checkLoop, association, width]
          · rintro ⟨_, checked, _⟩
            cases checked with
            | @cons _ _ head _ _ _ _ bytes _ =>
              exact (width ((congrArg ByteArray.size bytes).trans head.property)).elim
      · constructor
        · simp [checkLoop, association]
        · rintro ⟨_, checked, _⟩
          cases checked with
          | cons same _ _ => exact (association same).elim

/-- Successful checking is exactly complete ordered association with 32-byte
outputs. -/
theorem check_iff (requests : List Request) (replies : List Reply) (digests : List Digest) :
    check requests replies = .ok digests ↔ Checked requests replies digests := by
  simp [check, checkLoop_iff]

/-- Once replies additionally satisfy the primitive interpretation, their
checked results are exactly the ordered interpreted request outputs. -/
theorem check_truthful {hash : Interpretation} {requests : List Request} {replies : List Reply}
    (truth : Truthful hash requests replies) :
    check requests replies = .ok
      (requests.map fun request => hash request.personalization request.input) :=
  (check_iff _ _ _).mpr truth

/-- An ideal in-process provider makes no association or width exception. -/
def ideal (hash : Interpretation) (requests : List Request) : List Reply :=
  requests.map fun request => ⟨request, (hash request.personalization request.input).val⟩

theorem ideal_truthful (hash : Interpretation) (requests : List Request) :
    Truthful hash requests (ideal hash requests) := by
  induction requests with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl rfl ih

theorem check_ideal (hash : Interpretation) (requests : List Request) :
    check requests (ideal hash requests) = .ok
      (requests.map fun request => hash request.personalization request.input) :=
  check_truthful (ideal_truthful hash requests)

/-- The executable limit gate accepts exactly a batch whose request inputs
meet the operational per-message bound. -/
theorem planWithin_ok (requests : List Request) {limit : Nat}
    (within : WithinLimit (requests.map Request.input) limit) :
    planWithin requests limit = .ok requests := by
  have allowed : (requests.all (fun request => decide
      (request.input.size ≤ min limit maxInputBytes))) = true := by
    simpa [WithinLimit, List.all_eq_true] using within
  simp [planWithin, allowed]

theorem plan_messages (job occurrence index : Nat)
    (messages : List (Stage × Personalization × ByteArray)) :
    (plan job occurrence index messages).map
      (fun request => (request.stage, request.personalization, request.input)) = messages := by
  induction messages with
  | nil => rfl
  | cons message messages ih =>
    rcases message with ⟨stage, personalization, input⟩
    change
      (fun request => (request.stage, request.personalization, request.input))
          (request job occurrence index stage personalization input) ::
        (plan job occurrence index messages).map
          (fun request => (request.stage, request.personalization, request.input)) =
      (stage, personalization, input) :: messages
    simp [request, ih]

theorem planPrimitive_messages (job occurrence : Nat)
    (messages : List (Personalization × ByteArray)) :
    (planPrimitive job occurrence messages).map
      (fun request => (request.personalization, request.input)) = messages := by
  apply List.ext_getElem?
  intro index
  simp only [planPrimitive, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  cases messages[index]? <;> rfl

end Zcash.Primitives.Blake2b256.Batch
