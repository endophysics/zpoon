module

public import Zcash.Primitives.ScriptHash.Sha1

@[expose] public section

namespace Zcash.Primitives.ScriptHash.Sha1

@[simp] theorem lengthBytes_size (size : Nat) : (lengthBytes size).size = 8 := by
  simp [lengthBytes, ByteArray.size]

/-- Readback as a base-256 digit of the bit length (most significant first). -/
theorem lengthBytes_digit (size : Nat) (i : Fin 8) :
    ((lengthBytes size)[i.val]'(by simp)).toNat =
      (size * 8 / 2 ^ (8 * (7 - i.val))) % 256 := by
  simp [lengthBytes, Nat.shiftRight_eq_div_pow, ByteArray.getElem_eq_getElem_data]

/-- RFC 3174 §4: the original bytes, marker, minimal zero run and big-endian size. -/
theorem pad_bytes (m : ByteArray) :
    (pad m).data = m.data ++ #[0x80] ++ Array.replicate ((119 - m.size % 64) % 64) 0 ++
      Array.ofFn (fun i : Fin 8 => UInt8.ofNat (m.size * 8 / 2 ^ (8 * (7 - i.val)))) := by
  have zeros : Padding.paddingZeros 64 8 m.size = (119 - m.size % 64) % 64 := by
    unfold Padding.paddingZeros
    omega
  simp [pad, Padding.pad, zeros, lengthBytes, Nat.shiftRight_eq_div_pow, ByteArray.push]

theorem pad_whole (m : ByteArray) : (pad m).size % 64 = 0 := by
  simp only [ByteArray.size, pad_bytes, Array.size_append, Array.size_replicate, Array.size_ofFn]
  change (m.size + 1 + (119 - m.size % 64) % 64 + 8) % 64 = 0
  omega

theorem standardLength_iff (size : Nat) : StandardLength size ↔ size < 2 ^ 61 := by
  unfold StandardLength
  omega

private theorem schedulePrefix_stable (first : Vector Word 16) (n k i : Nat)
    (small : i < 16 + n) (nk : n ≤ k) :
    (schedulePrefix first k)[i]'(by omega) = (schedulePrefix first n)[i] := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst n
    rfl
  | succ k ih =>
    by_cases h : n = k + 1
    · subst n
      rfl
    · rw [schedulePrefix, Vector.getElem_push_lt (by omega), ih (by omega)]

/-- Schedule entries zero through fifteen are preserved as block words. -/
theorem schedule_first (first : Vector Word 16) (i : Fin 16) : (schedule first)[i.val] = first[i] :=
  schedulePrefix_stable first 0 64 i.val i.isLt (by decide)

/-- RFC 3174 §6.1(a): every later schedule word is the rotated XOR of four earlier words. -/
theorem schedule_later (first : Vector Word 16) (t : Fin 80) (large : 16 ≤ t.val) :
    (schedule first)[t.val] = (((schedule first)[t.val - 3] ^^^ (schedule first)[t.val - 8] ^^^
      (schedule first)[t.val - 14] ^^^ (schedule first)[t.val - 16]).rotateLeft 1) := by
  have ht : 16 + (t.val - 16) = t.val := by omega
  have take (n i : Nat) (hi : i < 16 + n) (hn : n ≤ 64) :
      (schedule first)[i]'(by omega) = (schedulePrefix first n)[i] :=
    schedulePrefix_stable first n 64 i hi hn
  have last (n : Nat) :
      (schedulePrefix first (n + 1))[16 + n]'(by omega) =
        (((schedulePrefix first n)[16 + n - 3] ^^^ (schedulePrefix first n)[16 + n - 8] ^^^
          (schedulePrefix first n)[16 + n - 14] ^^^ (schedulePrefix first n)[16 + n - 16]).rotateLeft 1) := by
    rw [schedulePrefix, Vector.getElem_push_eq]
  rw [take (t.val - 16) (t.val - 3) (by omega) (by omega),
    take (t.val - 16) (t.val - 8) (by omega) (by omega),
    take (t.val - 16) (t.val - 14) (by omega) (by omega),
    take (t.val - 16) (t.val - 16) (by omega) (by omega),
    take (t.val - 16 + 1) t.val (by omega) (by omega)]
  simpa only [ht] using last (t.val - 16)

/-- The output byte at offset `i`: digit `3 - i % 4` of word `i / 4`. -/
theorem digest_digit (s : State) (i : Fin 20) :
    (digest s)[i].toNat = ((#v[s.a, s.b, s.c, s.d, s.e] : Vector Word 5)[i.val / 4]'(by omega)).toNat /
      2 ^ (8 * (3 - i.val % 4)) % 256 := by
  simp [digest, Nat.shiftRight_eq_div_pow]

end Zcash.Primitives.ScriptHash.Sha1
