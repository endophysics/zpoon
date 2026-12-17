module

public import Zcash.Primitives.Sha256.Batch.Exec

@[expose] public section

namespace Zcash.Primitives.Sha256.Batch

attribute [local simp] bind pure Except.bind Except.pure

private theorem id_bind (value : α) (next : α → Id β) : value >>= next = next value := rfl

private theorem id_pure (value : α) : (pure value : Id α) = value := rfl

attribute [local simp] id_bind id_pure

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

theorem planIndexed_inputs (job : Nat) (stage : Stage) (inputs : List (Nat × ByteArray)) :
    (planIndexed job stage inputs).map Request.input = inputs.map Prod.snd := by
  induction inputs with
  | nil => rfl
  | cons input inputs _ => simp [planIndexed, request]

private theorem planSecondIndexed_inputs (domain : Domain) (first : List Request)
    (digests : List Digest) (same : first.length = digests.length) :
    (planSecondIndexed domain first digests).map Request.input = digests.map Subtype.val := by
  induction first generalizing digests with
  | nil =>
    cases digests with
    | nil => rfl
    | cons digest digests => simp at same
  | cons request first ih =>
    cases digests with
    | nil => simp at same
    | cons digest digests =>
      change (Zcash.Primitives.Sha256.Batch.request request.job (.second domain) request.index
        digest.val).input :: (planSecondIndexed domain first digests).map Request.input =
        digest.val :: digests.map Subtype.val
      rw [ih digests (by simpa using same)]
      rfl

private theorem planSecondIndexed_length (domain : Domain) (first : List Request)
    (digests : List Digest) (same : first.length = digests.length) :
    (planSecondIndexed domain first digests).length = digests.length := by
  simp only [planSecondIndexed, List.length_map, List.length_zip]
  omega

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

theorem runSingleDigest_truthful (sha : Interpretation) (exchange : List Request → List Reply)
    (job : Nat) (stage : Stage) (index : Nat) (input : ByteArray)
    (within : input.size ≤ maxInputBytes)
    (truth : ∀ requests, Truthful sha requests (exchange requests)) :
    runSingleDigest exchange job stage index input = .ok (sha input) := by
  simp [runSingleDigest, runSingleDigestM, within, planAt, request,
    check_truthful (truth _)]

theorem runSingle_truthful (sha : Interpretation) (exchange : List Request → List Reply)
    (job : Nat) (stage : Stage) (index : Nat) (input : ByteArray)
    (within : input.size ≤ maxInputBytes)
    (truth : ∀ requests, Truthful sha requests (exchange requests)) :
    runSingle exchange job stage index input = .ok (sha input).toHash32 := by
  unfold runSingle runSingleM
  have digest : runSingleDigestM (m := Id) exchange job stage index input = .ok (sha input) :=
    runSingleDigest_truthful sha exchange job stage index input within truth
  rw [digest]
  rfl

theorem runDoubleAt_truthful (sha : Interpretation) (exchange : List Request → List Reply)
    (job : Nat) (domain : Domain) (index : Nat) (input : ByteArray)
    (within : input.size ≤ maxInputBytes)
    (truth : ∀ requests, Truthful sha requests (exchange requests)) :
    runDoubleAt exchange job domain index input =
      .ok ((sha (sha input).val).toHash32) := by
  simp [runDoubleAt, runDoubleAtM, within, planAt, planSecondAt, request, finishOne,
    check_truthful (truth _)]

theorem runSingleDigest_ideal (sha : Interpretation) (job : Nat) (stage : Stage)
    (index : Nat) (input : ByteArray) (within : input.size ≤ maxInputBytes) :
    runSingleDigest (ideal sha) job stage index input = .ok (sha input) :=
  runSingleDigest_truthful sha (ideal sha) job stage index input within (ideal_truthful sha)

theorem runDoubleAt_ideal (sha : Interpretation) (job : Nat) (domain : Domain)
    (index : Nat) (input : ByteArray) (within : input.size ≤ maxInputBytes) :
    runDoubleAt (ideal sha) job domain index input =
      .ok ((sha (sha input).val).toHash32) :=
  runDoubleAt_truthful sha (ideal sha) job domain index input within (ideal_truthful sha)


theorem runDoubleIndexed_truthful (sha : Interpretation) (exchange : List Request → List Reply)
    (job : Nat) (domain : Domain) (inputs : List (Nat × ByteArray))
    (within : IndexedWithinLimit inputs)
    (truth : ∀ requests, Truthful sha requests (exchange requests)) :
    runDoubleIndexed exchange job domain inputs =
      .ok (inputs.map fun input => (sha (sha input.2).val).toHash32) := by
  have allowed : (inputs.all (fun input => decide (input.2.size ≤ maxInputBytes))) = true := by
    simpa [IndexedWithinLimit, List.all_eq_true] using within
  have firstChecked : check (planIndexed job (.first domain) inputs)
      (exchange (planIndexed job (.first domain) inputs)) =
      .ok ((planIndexed job (.first domain) inputs).map fun request => sha request.input) := by
    exact check_truthful (truth _)
  have firstLength : (planIndexed job (.first domain) inputs).length =
      ((planIndexed job (.first domain) inputs).map fun request => sha request.input).length := by
    simp
  have paired : (planSecondIndexed domain (planIndexed job (.first domain) inputs)
      ((planIndexed job (.first domain) inputs).map fun request => sha request.input)).length =
      ((planIndexed job (.first domain) inputs).map fun request => sha request.input).length := by
    exact planSecondIndexed_length domain _ _ firstLength
  have secondChecked : check (planSecondIndexed domain (planIndexed job (.first domain) inputs)
      ((planIndexed job (.first domain) inputs).map fun request => sha request.input))
      (exchange (planSecondIndexed domain (planIndexed job (.first domain) inputs)
        ((planIndexed job (.first domain) inputs).map fun request => sha request.input))) =
      .ok ((planSecondIndexed domain (planIndexed job (.first domain) inputs)
        ((planIndexed job (.first domain) inputs).map fun request => sha request.input)).map
        fun request => sha request.input) := by
    exact check_truthful (truth _)
  have secondInputs : (planSecondIndexed domain (planIndexed job (.first domain) inputs)
      ((planIndexed job (.first domain) inputs).map fun request => sha request.input)).map Request.input =
      ((planIndexed job (.first domain) inputs).map fun request => sha request.input).map
        Subtype.val := by
    exact planSecondIndexed_inputs domain _ _ firstLength
  have firstInputs : (planIndexed job (.first domain) inputs).map Request.input =
      inputs.map Prod.snd := by
    exact planIndexed_inputs job (.first domain) inputs
  unfold runDoubleIndexed runDoubleIndexedM
  dsimp only
  simp only [allowed, ↓reduceIte]
  simp only [id_bind, id_pure]
  change (match check (planIndexed job (.first domain) inputs)
      (exchange (planIndexed job (.first domain) inputs)) with
    | .error error => (Except.error error : Except Error (List Zcash.Types.Hash32))
    | .ok firstDigests =>
      if _ : (planSecondIndexed domain (planIndexed job (.first domain) inputs) firstDigests).length =
          firstDigests.length then
        match check (planSecondIndexed domain (planIndexed job (.first domain) inputs) firstDigests)
          (exchange (planSecondIndexed domain (planIndexed job (.first domain) inputs) firstDigests)) with
        | .error error => (Except.error error : Except Error (List Zcash.Types.Hash32))
        | .ok secondDigests => .ok (finish secondDigests)
      else (Except.error .wrongCardinality : Except Error (List Zcash.Types.Hash32))) =
        .ok (inputs.map fun (input : Nat × ByteArray) => (sha (sha input.2).val).toHash32)
  rw [firstChecked]
  simp only
  rw [dite_eq_left paired, secondChecked]
  simp only
  simp only [finish, Except.ok.injEq]
  calc
    _ = List.map (fun input => (sha input).toHash32)
        ((planSecondIndexed domain (planIndexed job (.first domain) inputs)
          ((planIndexed job (.first domain) inputs).map fun request => sha request.input)).map
          Request.input) := by
        simp only [List.map_map, Function.comp_def]
    _ = List.map (fun input => (sha input).toHash32)
        (((planIndexed job (.first domain) inputs).map fun request => sha request.input).map
          Subtype.val) := by rw [secondInputs]
    _ = List.map (fun input => (sha (sha input.2).val).toHash32) inputs := by
        simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map fun input => (sha (sha input).val).toHash32) firstInputs

theorem runDoubleIndexed_ideal (sha : Interpretation) (job : Nat) (domain : Domain)
    (inputs : List (Nat × ByteArray)) (within : IndexedWithinLimit inputs) :
    runDoubleIndexed (ideal sha) job domain inputs =
      .ok (inputs.map fun input => (sha (sha input.2).val).toHash32) :=
  runDoubleIndexed_truthful sha (ideal sha) job domain inputs within (ideal_truthful sha)

end Zcash.Primitives.Sha256.Batch
