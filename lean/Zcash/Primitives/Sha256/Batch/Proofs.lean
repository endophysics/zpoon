import Zcash.Primitives.Sha256.Batch.Exec

namespace Zcash.Primitives.Sha256.Batch

attribute [local simp] bind pure Except.bind Except.pure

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

/-- A successful consumer accepts precisely complete, ordered, correctly
associated replies with 32 bytes per digest. -/
theorem check_iff (requests : List Request) (replies : List Reply) (digests : List Digest) :
    check requests replies = .ok digests ↔ Checked requests replies digests := by
  simp [check, checkLoop_iff]

/-- The extra single-SHA premise makes the checked results the exact ordered
map of the interpretation over the input bytes. -/
theorem check_truthful {sha : Interpretation} {requests : List Request} {replies : List Reply}
    (truth : Truthful sha requests replies) :
    check requests replies = .ok (requests.map fun request => sha request.input) :=
  (check_iff _ _ _).mpr truth

def ideal (sha : Interpretation) (requests : List Request) : List Reply :=
  requests.map fun request => ⟨request, (sha request.input).val⟩

theorem ideal_truthful (sha : Interpretation) (requests : List Request) :
    Truthful sha requests (ideal sha requests) := by
  induction requests with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl rfl ih

theorem plan_inputs (job : Nat) (stage : Stage) (inputs : List ByteArray) :
    (plan job stage inputs).map Request.input = inputs := by
  apply List.ext_getElem?
  intro index
  simp only [plan, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  cases inputs[index]? <;> rfl

theorem planSecond_inputs (job : Nat) (domain : Domain) (first : List Digest) :
    (planSecond job domain first).map Request.input = first.map Subtype.val := by
  apply List.ext_getElem?
  intro index
  simp only [planSecond, List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  cases first[index]? <;> rfl

/-- Finite batches complete using truthful replies whenever the operational
bound holds. This is not a theorem about an external process or its SHA code. -/
theorem runDouble_truthful (sha : Interpretation) (exchange : List Request → List Reply)
    (job : Nat) (domain : Domain) (inputs : List ByteArray)
    (within : WithinLimit inputs) (truth : ∀ requests, Truthful sha requests (exchange requests)) :
    runDouble exchange job domain inputs =
      .ok (inputs.map fun input => (sha (sha input).val).toHash32) := by
  have allowed : (inputs.all (fun input => decide (input.size ≤ maxInputBytes))) = true := by
    simpa [WithinLimit, List.all_eq_true] using within
  have checked (requests : List Request) : check requests (exchange requests) =
      .ok ((requests.map Request.input).map sha) := by
    simpa [List.map_map, Function.comp_def] using check_truthful (truth requests)
  simp [runDouble, runDoubleM, planWithin, allowed, checked, plan_inputs, planSecond_inputs,
    finish, Except.map, List.map_map, Function.comp_def]

theorem runDouble_ideal (sha : Interpretation) (job : Nat) (domain : Domain)
    (inputs : List ByteArray) (within : WithinLimit inputs) :
    runDouble (ideal sha) job domain inputs =
      .ok (inputs.map fun input => (sha (sha input).val).toHash32) :=
  runDouble_truthful sha (ideal sha) job domain inputs within (ideal_truthful sha)

end Zcash.Primitives.Sha256.Batch
