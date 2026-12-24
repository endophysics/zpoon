module

public import Zcash.Primitives.Sha256.Batch.Local
public import Zcash.Primitives.Sha256.Batch.Proofs
public import Zcash.Primitives.Sha256.Proofs

@[expose] public section

namespace Zcash.Primitives.Sha256.Batch

theorem localExchange_truth (requests : List Request) :
    Truthful Model.hash requests (localExchange requests) := by
  change Truthful Model.hash requests (ideal hash requests)
  rw [show hash = Model.hash from funext hash_eq_model]
  exact ideal_truthful _ _

/-- Echo and width checks alone do not suffice. The ordered, complete local
reply vector is the unique truthful transcript, including repeated messages. -/
theorem localExchange_iff (requests : List Request) (replies : List Reply) :
    replies = localExchange requests ↔ Truthful Model.hash requests replies := by
  constructor
  · rintro rfl; exact localExchange_truth _
  · unfold Truthful
    induction requests generalizing replies with
    | nil => intro h; cases h; rfl
    | cons request requests ih =>
      intro h
      cases h with
      | cons echo digest rest =>
        rw [ih _ rest]
        simp only [localExchange, List.map_cons, List.cons.injEq, and_true]
        rw [hash_eq_model, ← digest, ← echo]

theorem standard_input {input : ByteArray} (bound : input.size ≤ maxInputBytes) : Standard input := by
  unfold Standard
  exact Nat.lt_of_le_of_lt bound (by decide : maxInputBytes < 2 ^ 61)

theorem standard_second (first : Digest) : Standard first.val := by
  unfold Standard
  rw [first.property]
  decide

theorem local_fingerprint (job : Nat) (input : ByteArray) (bound : input.size ≤ maxInputBytes) :
    runSingleDigest localExchange job .blockFingerprint 0 input = .ok (Model.hash input) :=
  runSingleDigest_truthful _ _ _ _ _ _ bound localExchange_truth

theorem local_indexed (job : Nat) (domain : Domain) (inputs : List (Nat × ByteArray))
    (bound : IndexedWithinLimit inputs) :
    runDoubleIndexed localExchange job domain inputs =
      .ok (inputs.map fun pair => (Model.hash (Model.hash pair.2).val).toHash32) :=
  runDoubleIndexed_truthful _ _ _ _ _ bound localExchange_truth

theorem local_limit (job : Nat) (domain : Domain) (i : Nat) (input : ByteArray)
    (over : maxInputBytes < input.size) :
    runDoubleAt localExchange job domain i input = .error .inputLimit := by
  simp [runDoubleAt, runDoubleAtM, Nat.not_le.mpr over, pure]

end Zcash.Primitives.Sha256.Batch
