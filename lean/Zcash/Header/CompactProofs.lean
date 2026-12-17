module

public import Zcash.Header.Compact

@[expose] public section

namespace Zcash.Header.Compact

/-- A positive compact target below the U256 bound cannot have an exponent
above 34. This is a consequence of the mathematical target domain, not part
of `SourceCompactTarget`. -/
theorem sourceCompactExponent_le_34 {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    compactExponent bits ≤ 34 := by
  rcases source with ⟨_, _, targetEq, targetPositive, targetBound⟩
  dsimp only [compactTarget] at targetEq
  split at targetEq
  · omega
  · by_cases exponentBound : compactExponent bits ≤ 34
    · exact exponentBound
    · have exponentAtLeast : 35 ≤ compactExponent bits := by omega
      have scaleAtLeast : 32 ≤ compactExponent bits - 3 := by omega
      have mantissaPositive : 0 < compactMantissa bits := by
        by_cases mantissaZero : compactMantissa bits = 0
        · simp [mantissaZero] at targetEq
          omega
        · exact Nat.pos_of_ne_zero mantissaZero
      have powerLowerBound :
          256 ^ 32 ≤ 256 ^ (compactExponent bits - 3) :=
        Nat.pow_le_pow_right (by decide) scaleAtLeast
      have productLowerBound :
          256 ^ 32 ≤ compactMantissa bits * 256 ^ (compactExponent bits - 3) := by
        calc
          256 ^ 32 ≤ compactMantissa bits * 256 ^ 32 :=
            Nat.le_mul_of_pos_left _ mantissaPositive
          _ ≤ compactMantissa bits * 256 ^ (compactExponent bits - 3) :=
            Nat.mul_le_mul_left _ powerLowerBound
      have two256Eq : 2 ^ 256 = 256 ^ 32 := by decide
      have targetLowerBound : 2 ^ 256 ≤ target := by
        rw [two256Eq, ← targetEq]
        exact productLowerBound
      omega

theorem decodeCompact_eq_some_iff (bits target : Nat) :
    decodeCompact bits = some target ↔ SourceCompactTarget bits target := by
  constructor
  · intro decoded
    by_cases outOfField : bits ≥ 2 ^ 32
    · simp [decodeCompact, outOfField] at decoded
    by_cases negative : compactNegative bits = true
    · simp [decodeCompact, outOfField, negative] at decoded
    by_cases exponentTooLarge : compactExponent bits > 34
    · simp [decodeCompact, outOfField, negative, exponentTooLarge] at decoded
    by_cases zeroTarget : compactTarget bits = 0
    · simp [decodeCompact, outOfField, negative, exponentTooLarge, zeroTarget] at decoded
    by_cases overflow : compactTarget bits ≥ 2 ^ 256
    · simp [decodeCompact, outOfField, negative, exponentTooLarge, zeroTarget, overflow] at decoded
    have targetEq : compactTarget bits = target := by
      simpa [decodeCompact, outOfField, negative, exponentTooLarge, zeroTarget, overflow] using decoded
    have nonnegative : compactNegative bits = false := by
      cases sign : compactNegative bits <;> simp_all
    have targetPositive : 0 < target := by
      rw [← targetEq]
      exact Nat.pos_of_ne_zero zeroTarget
    exact ⟨by omega, nonnegative, targetEq, targetPositive, by omega⟩
  · rintro ⟨inField, nonnegative, targetEq, targetPositive, targetBound⟩
    subst target
    have exponentBound := sourceCompactExponent_le_34
      ⟨inField, nonnegative, rfl, targetPositive, targetBound⟩
    have fieldAccepted : ¬ bits ≥ 2 ^ 32 := by omega
    have exponentAccepted : ¬ compactExponent bits > 34 := by omega
    have nonzeroTarget : compactTarget bits ≠ 0 := Nat.ne_of_gt targetPositive
    have noOverflow : ¬ compactTarget bits ≥ 2 ^ 256 := by omega
    simp [decodeCompact, fieldAccepted, nonnegative, exponentAccepted,
      nonzeroTarget, noOverflow]

theorem decodeCompact_eq_none_iff (bits : Nat) :
    decodeCompact bits = none ↔ ¬ ∃ target, SourceCompactTarget bits target := by
  constructor
  · intro decoded ⟨target, source⟩
    have valid := (decodeCompact_eq_some_iff bits target).mpr source
    rw [valid] at decoded
    simp at decoded
  · intro noSource
    cases decoded : decodeCompact bits with
    | none => rfl
    | some target =>
        exfalso
        apply noSource
        exact ⟨target, (decodeCompact_eq_some_iff bits target).mp decoded⟩

theorem canonicalBits_eq_true_iff (bits : Nat) :
    canonicalBits bits = true ↔
      ∃ target, SourceCompactTarget bits target ∧ encodeCompact target = some bits := by
  constructor
  · intro canonical
    cases decoded : decodeCompact bits with
    | none => simp [canonicalBits, decoded] at canonical
    | some target =>
        exact ⟨target, (decodeCompact_eq_some_iff bits target).mp decoded,
          by simpa [canonicalBits, decoded] using canonical⟩
  · rintro ⟨target, source, encoded⟩
    have decoded := (decodeCompact_eq_some_iff bits target).mpr source
    simp [canonicalBits, decoded, encoded]

theorem canonicalizeCompact_eq_reencode {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    canonicalizeCompact bits = encodeCompact target := by
  unfold canonicalizeCompact
  rw [(decodeCompact_eq_some_iff bits target).mpr source]


private theorem pow256_eq_two_pow (exponent : Nat) :
    256 ^ exponent = 2 ^ (8 * exponent) := by
  have twoEight : (256 : Nat) = 2 ^ 8 := by decide
  rw [twoEight]
  exact (Nat.pow_mul 2 8 exponent).symm

private theorem source_target_lt_exponent_bound {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    target < 2 ^ (8 * compactExponent bits - 1) := by
  rcases source with ⟨_, _, targetEq, targetPositive, _⟩
  have mantissaBound : compactMantissa bits < 2 ^ 23 :=
    Nat.mod_lt _ (by decide)
  have exponentPositive : 0 < compactExponent bits := by
    by_cases exponentZero : compactExponent bits = 0
    · have zeroTarget : compactTarget bits = 0 := by
        unfold compactTarget
        simp [exponentZero,
          Nat.div_eq_of_lt (Nat.lt_trans mantissaBound (by decide : 2 ^ 23 < 256 ^ 3))]
      rw [zeroTarget] at targetEq
      omega
    · exact Nat.pos_of_ne_zero exponentZero
  dsimp only [compactTarget] at targetEq
  split at targetEq
  · rw [← targetEq]
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
    calc
      compactMantissa bits < 2 ^ 23 := mantissaBound
      _ = 2 ^ (8 * compactExponent bits - 1) *
          256 ^ (3 - compactExponent bits) := by
        rw [pow256_eq_two_pow, ← Nat.pow_add]
        congr 1
        omega
  · rw [← targetEq]
    have scalePositive : 0 < 256 ^ (compactExponent bits - 3) :=
      Nat.pow_pos (by decide)
    calc
      compactMantissa bits * 256 ^ (compactExponent bits - 3) <
          2 ^ 23 * 256 ^ (compactExponent bits - 3) :=
        (Nat.mul_lt_mul_right scalePositive).mpr mantissaBound
      _ = 2 ^ (8 * compactExponent bits - 1) := by
        rw [pow256_eq_two_pow, ← Nat.pow_add]
        congr 1
        omega

private theorem canonicalExponent_target_bound {target : Nat} (targetPositive : 0 < target) :
    target < 2 ^ (8 * canonicalExponent target - 1) := by
  have remainderBound : (target.log2 + 9) % 8 < 8 :=
    Nat.mod_lt _ (by decide)
  have quotientEq : (target.log2 + 9) % 8 +
      8 * ((target.log2 + 9) / 8) = target.log2 + 9 :=
    Nat.mod_add_div _ _
  have exponentPositive : 0 < canonicalExponent target := by
    unfold canonicalExponent
    omega
  have logBound : target.log2 < 8 * canonicalExponent target - 1 := by
    unfold canonicalExponent
    omega
  exact (Nat.log2_lt (Nat.ne_of_gt targetPositive)).mp logBound

theorem source_canonicalExponent_le {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    canonicalExponent target ≤ compactExponent bits := by
  have targetPositive := source.2.2.2.1
  have targetBound := source_target_lt_exponent_bound source
  have logBound : target.log2 < 8 * compactExponent bits - 1 :=
    (Nat.log2_lt (Nat.ne_of_gt targetPositive)).mpr targetBound
  have remainderBound : (target.log2 + 9) % 8 < 8 :=
    Nat.mod_lt _ (by decide)
  have quotientEq : (target.log2 + 9) % 8 +
      8 * ((target.log2 + 9) / 8) = target.log2 + 9 :=
    Nat.mod_add_div _ _
  unfold canonicalExponent
  omega


private theorem canonicalExponent_lt_256 {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    canonicalExponent target < 256 := by
  rcases source with ⟨_, _, _, targetPositive, targetBound⟩
  have logBound : target.log2 < 256 :=
    (Nat.log2_lt (Nat.ne_of_gt targetPositive)).mpr targetBound
  have remainderBound : (target.log2 + 9) % 8 < 8 :=
    Nat.mod_lt _ (by decide)
  have quotientEq : (target.log2 + 9) % 8 +
      8 * ((target.log2 + 9) / 8) = target.log2 + 9 :=
    Nat.mod_add_div _ _
  unfold canonicalExponent
  omega

private theorem canonicalMantissa_scale_exact {bits target : Nat}
    (source : SourceCompactTarget bits target)
    (large : 3 < canonicalExponent target) :
    canonicalMantissa target * 256 ^ (canonicalExponent target - 3) = target := by
  have canonicalBound := source_canonicalExponent_le source
  rcases source with ⟨_, _, targetEq, _, _⟩
  dsimp only [compactTarget] at targetEq
  split at targetEq
  · omega
  · have scaleOrder :
        canonicalExponent target - 3 ≤ compactExponent bits - 3 := by
      omega
    have scaleDvd :
        256 ^ (canonicalExponent target - 3) ∣
          256 ^ (compactExponent bits - 3) :=
      (Nat.pow_dvd_pow_iff_le_right (by decide)).mpr scaleOrder
    have productDvd :
        256 ^ (canonicalExponent target - 3) ∣
          compactMantissa bits * 256 ^ (compactExponent bits - 3) :=
      Nat.dvd_mul_left_of_dvd scaleDvd _
    have targetDvd : 256 ^ (canonicalExponent target - 3) ∣ target := by
      rw [targetEq] at productDvd
      exact productDvd
    unfold canonicalMantissa
    rw [ite_eq_right (by omega)]
    exact Nat.div_mul_cancel targetDvd

private theorem canonicalMantissa_lt {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    canonicalMantissa target < 2 ^ 23 := by
  have targetPositive := source.2.2.2.1
  have targetBound := canonicalExponent_target_bound targetPositive
  have remainderBound : (target.log2 + 9) % 8 < 8 :=
    Nat.mod_lt _ (by decide)
  have quotientEq : (target.log2 + 9) % 8 +
      8 * ((target.log2 + 9) / 8) = target.log2 + 9 :=
    Nat.mod_add_div _ _
  have exponentPositive : 0 < canonicalExponent target := by
    unfold canonicalExponent
    omega
  by_cases small : canonicalExponent target ≤ 3
  · unfold canonicalMantissa
    rw [ite_eq_left small]
    have scalePositive : 0 < 256 ^ (3 - canonicalExponent target) :=
      Nat.pow_pos (by decide)
    calc
      target * 256 ^ (3 - canonicalExponent target) <
          2 ^ (8 * canonicalExponent target - 1) *
            256 ^ (3 - canonicalExponent target) :=
        (Nat.mul_lt_mul_right scalePositive).mpr targetBound
      _ = 2 ^ 23 := by
        rw [pow256_eq_two_pow, ← Nat.pow_add]
        congr 1
        omega
  · have large : 3 < canonicalExponent target := by omega
    have scalePositive : 0 < 256 ^ (canonicalExponent target - 3) :=
      Nat.pow_pos (by decide)
    have scaleExact := canonicalMantissa_scale_exact source large
    by_cases mantissaBound : canonicalMantissa target < 2 ^ 23
    · exact mantissaBound
    · have mantissaLarge : 2 ^ 23 ≤ canonicalMantissa target := by omega
      have lowerBound :
          2 ^ (8 * canonicalExponent target - 1) ≤
            canonicalMantissa target * 256 ^ (canonicalExponent target - 3) := by
        calc
          2 ^ (8 * canonicalExponent target - 1) =
              2 ^ 23 * 256 ^ (canonicalExponent target - 3) := by
            rw [pow256_eq_two_pow, ← Nat.pow_add]
            congr 1
            omega
          _ ≤ canonicalMantissa target * 256 ^ (canonicalExponent target - 3) :=
            Nat.mul_le_mul_right _ mantissaLarge
      rw [scaleExact] at lowerBound
      omega

private theorem canonicalMantissa_pos {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    0 < canonicalMantissa target := by
  have targetPositive := source.2.2.2.1
  by_cases small : canonicalExponent target ≤ 3
  · unfold canonicalMantissa
    rw [ite_eq_left small]
    exact Nat.mul_pos targetPositive (Nat.pow_pos (by decide))
  · have large : 3 < canonicalExponent target := by omega
    have scaleExact := canonicalMantissa_scale_exact source large
    by_cases zero : canonicalMantissa target = 0
    · simp [zero] at scaleExact
      omega
    · exact Nat.pos_of_ne_zero zero

private def normalizedBits (target : Nat) : Nat :=
  canonicalMantissa target + canonicalExponent target * 2 ^ 24

private theorem normalized_components {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    compactExponent (normalizedBits target) = canonicalExponent target ∧
      compactMantissa (normalizedBits target) = canonicalMantissa target ∧
        compactNegative (normalizedBits target) = false ∧
          normalizedBits target < 2 ^ 32 := by
  have mantissaBound := canonicalMantissa_lt source
  have exponentBound := canonicalExponent_lt_256 source
  have mantissaByteBound : canonicalMantissa target < 2 ^ 24 :=
    Nat.lt_trans mantissaBound (by decide)
  have fieldBound : normalizedBits target < 2 ^ 32 := by
    unfold normalizedBits
    calc
      canonicalMantissa target + canonicalExponent target * 2 ^ 24 <
          2 ^ 24 + canonicalExponent target * 2 ^ 24 :=
        Nat.add_lt_add_right mantissaByteBound _
      _ = (canonicalExponent target + 1) * 2 ^ 24 := by
        simp [Nat.add_mul, Nat.add_comm]
      _ ≤ 256 * 2 ^ 24 :=
        Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ 32 := by decide
  have exponentComponent :
      compactExponent (normalizedBits target) = canonicalExponent target := by
    unfold compactExponent normalizedBits
    rw [Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt mantissaByteBound, Nat.zero_add]
  have byteFactor : 2 ^ 24 = 2 * 2 ^ 23 := by decide
  have halfComponent :
      normalizedBits target / (2 ^ 23) = canonicalExponent target * 2 := by
    unfold normalizedBits
    rw [byteFactor, ← Nat.mul_assoc,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt mantissaBound,
      Nat.zero_add]
  have mantissaComponent :
      compactMantissa (normalizedBits target) = canonicalMantissa target := by
    unfold compactMantissa normalizedBits
    rw [byteFactor, ← Nat.mul_assoc,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt mantissaBound]
  have nonnegative :
      compactNegative (normalizedBits target) = false := by
    unfold compactNegative
    rw [halfComponent]
    simp
  exact ⟨exponentComponent, mantissaComponent, nonnegative, fieldBound⟩

private theorem normalized_target_exact {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    compactTarget (normalizedBits target) = target := by
  have components := normalized_components source
  rcases components with ⟨exponentComponent, mantissaComponent, _, _⟩
  by_cases small : canonicalExponent target ≤ 3
  · dsimp only [compactTarget]
    simp only [exponentComponent, mantissaComponent, ite_eq_left small]
    unfold canonicalMantissa
    rw [ite_eq_left small, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  · have large : 3 < canonicalExponent target := by omega
    have scaleExact := canonicalMantissa_scale_exact source large
    dsimp only [compactTarget]
    simp only [exponentComponent, mantissaComponent, ite_eq_right small]
    exact scaleExact

private theorem normalizedBits_source {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    SourceCompactTarget (normalizedBits target) target := by
  have components := normalized_components source
  exact ⟨components.2.2.2, components.2.2.1,
    normalized_target_exact source, source.2.2.2.1, source.2.2.2.2⟩

private theorem encodeCompact_of_source {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    encodeCompact target = some (normalizedBits target) := by
  have mantissaPositive := canonicalMantissa_pos source
  have mantissaBound := canonicalMantissa_lt source
  have exponentBound := canonicalExponent_lt_256 source
  have targetPositive := source.2.2.2.1
  have targetBound := source.2.2.2.2
  have targetNonzero : target ≠ 0 := Nat.ne_of_gt targetPositive
  have noTargetOverflow : ¬ target ≥ 2 ^ 256 := by omega
  have mantissaNonzero : canonicalMantissa target ≠ 0 :=
    Nat.ne_of_gt mantissaPositive
  have noMantissaOverflow : ¬ canonicalMantissa target ≥ 0x00800000 := by omega
  have noExponentOverflow : ¬ canonicalExponent target ≥ 256 := by omega
  simp [encodeCompact, targetNonzero, noTargetOverflow,
    mantissaNonzero, noMantissaOverflow, noExponentOverflow, normalizedBits]

theorem encodeCompact_exact_of_source {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    ∃ canonical, encodeCompact target = some canonical ∧
      SourceCompactTarget canonical target :=
  ⟨normalizedBits target, encodeCompact_of_source source, normalizedBits_source source⟩

theorem decode_encode_of_representable {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    ∃ canonical, encodeCompact target = some canonical ∧
      decodeCompact canonical = some target ∧ canonicalBits canonical = true := by
  rcases encodeCompact_exact_of_source source with ⟨canonical, encoded, canonicalSource⟩
  exact ⟨canonical, encoded, (decodeCompact_eq_some_iff canonical target).mpr canonicalSource,
    (canonicalBits_eq_true_iff canonical).mpr ⟨target, canonicalSource, encoded⟩⟩

theorem canonicalizeCompact_of_representable {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    ∃ canonical, canonicalizeCompact bits = some canonical ∧
      decodeCompact canonical = some target ∧ canonicalBits canonical = true := by
  rcases decode_encode_of_representable source with
    ⟨canonical, encoded, decoded, isCanonical⟩
  exact ⟨canonical, by rw [canonicalizeCompact_eq_reencode source]; exact encoded,
    decoded, isCanonical⟩

theorem canonicalizeCompact_idempotent_of_representable {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    ∃ canonical, canonicalizeCompact bits = some canonical ∧
      canonicalizeCompact canonical = some canonical := by
  rcases encodeCompact_exact_of_source source with ⟨canonical, encoded, canonicalSource⟩
  exact ⟨canonical, by rw [canonicalizeCompact_eq_reencode source]; exact encoded,
    by rw [canonicalizeCompact_eq_reencode canonicalSource]; exact encoded⟩
theorem workFor_eq_some_iff (bits work : Nat) :
    workFor bits = some work ↔ SourceCompactWork bits work := by
  constructor
  · intro computed
    cases decoded : decodeCompact bits with
    | none => simp [workFor, decoded] at computed
    | some target =>
        have workEq : work = 2 ^ 256 / (target + 1) := by
          simpa [workFor, decoded] using computed.symm
        exact ⟨target, (decodeCompact_eq_some_iff bits target).mp decoded, workEq⟩
  · rintro ⟨target, source, workEq⟩
    have decoded := (decodeCompact_eq_some_iff bits target).mpr source
    simp [workFor, decoded, workEq]

theorem workFor_source_formula {bits target : Nat}
    (source : SourceCompactTarget bits target) :
    workFor bits = some (2 ^ 256 / (target + 1)) :=
  (workFor_eq_some_iff bits (2 ^ 256 / (target + 1))).mpr ⟨target, source, rfl⟩

end Zcash.Header.Compact
