module

public import Zcash.Experimental.NU8.Parallel.SpendBatch.Counting
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Zcash.Experimental.NU8.Parallel.SpendBatch

/-- Little-endian radix-256 packing is a bijection, not a reduction modulo
    a prime or an assumption of uniformity. Each digit represents one byte. -/
def littleEndianDrawEquiv : (n : Nat) → (Fin n → Fin 256) ≃ Fin (256 ^ n)
  | 0 => {
      toFun := fun _ => 0
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => funext fun i => Fin.elim0 i
      right_inv := fun a => Fin.ext (by have := a.isLt; omega) }
  | n + 1 =>
    (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 256)).symm.trans <|
      (Equiv.prodCongr (Equiv.refl _) (littleEndianDrawEquiv n)).trans <|
      (Equiv.prodComm _ _).trans <|
      finProdFinEquiv.trans (finCongr (pow_succ 256 n).symm)

/-- The first byte is the least-significant digit. -/
theorem littleEndianDrawEquiv_succ_val (n : Nat) (bytes : Fin (n + 1) → Fin 256) :
    (littleEndianDrawEquiv (n + 1) bytes).val = (bytes 0).val + 256 *
      (littleEndianDrawEquiv n (fun i => bytes i.succ)).val := by
  rfl

/-- The worker's all-zero byte rejection is precisely the exclusion of
    coefficient zero. Equality of any two byte vectors is likewise
    reflected by `littleEndianDrawEquiv.injective`. -/
theorem littleEndianDrawEquiv_zero_iff (n : Nat) (bytes : Fin n → Fin 256) :
    (littleEndianDrawEquiv n bytes).val = 0 ↔ bytes = fun _ => 0 := by
  have zero : ∀ k, (littleEndianDrawEquiv k (fun _ => 0)).val = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [littleEndianDrawEquiv_succ_val, ih]; decide
  exact ⟨fun eq => (littleEndianDrawEquiv n).injective (Fin.ext (eq.trans (zero n).symm)),
    fun eq => eq ▸ zero n⟩

/-- Pack each 16-byte allocation slot separately, preserving order and
    multiplicity. Distinct slots are independent in the ideal raw space
    because it is a product; no such claim is made after admission. -/
def byteDrawsEquiv (m : Nat) : (Fin m → Fin 16 → Fin 256) ≃ Draws (2 ^ 128) m :=
  Equiv.arrowCongr (Equiv.refl _) (littleEndianDrawEquiv 16)

theorem raw_byte_count (m : Nat) : Nat.card (Fin m → Fin 16 → Fin 256) = (2 ^ 128) ^ m :=
  (Nat.card_congr (byteDrawsEquiv m)).trans (raw_count _ _)

/-- Uniform probability on actual ordered byte vectors equals the model's
    raw uniform probability. This transports the ideal finite law only;
    whether the provider realizes that law is a separate premise. -/
theorem rawProbability_eq_byte_count {m : Nat} (event : Draws (2 ^ 128) m → Prop) :
    rawProbability event =
      (eventCount (fun bytes => event (byteDrawsEquiv m bytes)) : ℚ) /
        (Nat.card (Fin m → Fin 16 → Fin 256) : ℚ) := by
  have mapped := Nat.card_congr ((byteDrawsEquiv m).subtypeEquivOfSubtype (p := event))
  simp only [rawProbability, eventCount, mapped, raw_byte_count, Nat.cast_pow, Nat.cast_ofNat]

end Zcash.Experimental.NU8.Parallel.SpendBatch
