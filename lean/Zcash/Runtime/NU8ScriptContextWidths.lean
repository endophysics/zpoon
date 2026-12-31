module

import all Init.Data.ByteArray.Basic
import all Zcash.Runtime.WireV7.Transport
public import Zcash.Runtime.WireV7.Transport
public import Zcash.Runtime.NU8Compact
public import Zcash.Types
public import Init.Data.Range.Lemmas
public import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred

@[expose] public section

namespace Zcash.Runtime.NU8ScriptContextWidths

open Lean Zcash.Runtime.NU8Compact

private def ascii (c : Char) : Bool :=
  32 ≤ c.toNat && c.toNat ≤ 126 && c != '"' && c != '\\'

private theorem ascii_digit {c : Char} (digit : c.isDigit = true) : ascii c = true := by
  change (decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57)) = true at digit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at digit
  obtain ⟨low, high⟩ := digit
  have quote : c ≠ '"' := by
    rintro rfl
    exact (by decide : ¬ 48 ≤ ('"').toNat) low
  have escape : c ≠ '\\' := by
    rintro rfl
    exact (by decide : ¬ ('\\').toNat ≤ 57) high
  simp only [ascii, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  exact ⟨⟨⟨by omega, by omega⟩, quote⟩, escape⟩

private theorem plain_of_chars {s : String} (safe : ∀ c ∈ s.toList, ascii c = true) : plain s = true := by
  simpa only [plain, String.all_bool_eq, List.all_eq_true, ascii] using safe

private theorem plain_decimal (n : Nat) : plain (toString n) = true := by
  apply plain_of_chars
  intro c mem
  rw [Nat.toString_eq_repr, Nat.toList_repr] at mem
  exact ascii_digit (Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem)

private theorem plain_append {x y : String} (h : plain x = true) (k : plain y = true) :
    plain (x ++ y) = true := by
  simpa [plain, String.all_bool_eq, String.toList_append] using And.intro h k

private theorem plain_push {s : String} (h : plain s = true) {c : Char} (k : ascii c = true) :
    plain (s.push c) = true := by
  simpa [plain, String.all_bool_eq, String.toList_push, ascii] using And.intro h k

private theorem hexChar (n : Nat) (bound : n < 16) :
    let c := Char.ofNat (if n < 10 then 48 + n else 87 + n)
    ascii c = true ∧ c.utf8Size = 1 := by
  let checked : ∀ i : Fin 16,
      let c := Char.ofNat (if i.val < 10 then 48 + i.val else 87 + i.val)
      ascii c = true ∧ c.utf8Size = 1 := by decide
  exact checked ⟨n, bound⟩

private theorem encodeHex_shape (b : ByteArray) :
    plain (WireV7.Transport.encodeHex b) = true ∧
      (WireV7.Transport.encodeHex b).utf8ByteSize = 2 * b.size := by
  let push := fun (byte : UInt8) (s : String) =>
    (s.push (WireV7.Transport.hexDigit (byte.toNat / 16))).push
      (WireV7.Transport.hexDigit (byte.toNat % 16))
  have recurrence (i : Nat) (h : i ≤ b.size) (s : String) (safe : plain s = true) :
      let out := ByteArray.forIn.loop (m := Id) b (fun u a => .yield (push u a)) i h s
      plain out = true ∧ out.utf8ByteSize = s.utf8ByteSize + 2 * i := by
    induction i generalizing s with
    | zero => exact ⟨safe, by change s.utf8ByteSize = s.utf8ByteSize + 2 * 0; simp⟩
    | succ i ih =>
      rw [ByteArray.forIn.loop]
      let u := b[b.size - 1 - i]'(by omega)
      have small := u.toNat_lt
      have a := hexChar (u.toNat / 16) (by omega)
      have z := hexChar (u.toNat % 16) (by omega)
      have next := ih (by omega) (push u s) (plain_push (plain_push safe a.1) z.1)
      let out := ByteArray.forIn.loop (m := Id) b (fun u a => .yield (push u a)) i (by omega) (push u s)
      change plain out = true ∧ out.utf8ByteSize = s.utf8ByteSize + 2 * (i + 1)
      refine ⟨next.1, ?_⟩
      rw [next.2]
      have growth : (push u s).utf8ByteSize = s.utf8ByteSize + 2 := by
        simp only [push, String.utf8ByteSize_push, WireV7.Transport.hexDigit]
        rw [a.2, z.2]
      rw [growth]
      omega
  obtain ⟨safe, size⟩ := recurrence b.size (Nat.le_refl _) "" (by simp [plain, String.all_bool_eq])
  refine ⟨safe, ?_⟩
  change String.utf8ByteSize (ByteArray.forIn.loop (m := Id) b
    (fun u a => .yield (push u a)) b.size (Nat.le_refl _) "") = _
  simpa only [String.utf8ByteSize_empty, Nat.zero_add] using size

private theorem displayHex_shape (value : Nat) :
    plain (Zcash.Types.Hash32.displayHexNat value) = true ∧
      (Zcash.Types.Hash32.displayHexNat value).utf8ByteSize = 64 := by
  let digit := fun i => (value >>> (4 * (63 - i))) &&& 15
  let push := fun (s : String) i => s.push (Char.ofNat (if digit i < 10 then digit i + 48 else digit i + 87))
  have step (i : Nat) : ascii (Char.ofNat (if digit i < 10 then digit i + 48 else digit i + 87)) = true ∧
      (Char.ofNat (if digit i < 10 then digit i + 48 else digit i + 87)).utf8Size = 1 := by
    have bound : digit i < 16 := Nat.lt_of_le_of_lt (Nat.and_le_right ..) (by decide)
    simpa [Nat.add_comm] using hexChar (digit i) bound
  have loop (xs : List Nat) (s : String) (safe : plain s = true) :
      plain (xs.foldl push s) = true ∧ (xs.foldl push s).utf8ByteSize = s.utf8ByteSize + xs.length := by
    induction xs generalizing s with
    | nil => simpa using safe
    | cons i xs ih =>
      obtain ⟨p, q⟩ := ih (push s i) (plain_push safe (step i).1)
      simp only [List.foldl_cons, List.length_cons]
      refine ⟨p, ?_⟩
      rw [q, show (push s i).utf8ByteSize = s.utf8ByteSize + 1 from
        by rw [show (push s i).utf8ByteSize = _ from String.utf8ByteSize_push, (step i).2]]
      omega
  let out : String := forIn (m := Id) ([:64] : Std.Legacy.Range) "" (fun i s => pure (.yield (push s i)))
  change plain out = true ∧ out.utf8ByteSize = 64
  unfold out
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  change plain (List.foldl push "" (List.range' 0 64)) = true ∧
    (List.foldl push "" (List.range' 0 64)).utf8ByteSize = 64
  simpa only [List.length_range', String.utf8ByteSize_empty, Nat.zero_add] using
    loop (List.range' 0 64) "" (by simp [plain, String.all_bool_eq])

theorem hex_width (b : ByteArray) : stringWidth (WireV7.Transport.encodeHex b) = 2 * b.size + 2 := by
  obtain ⟨safe, width⟩ := encodeHex_shape b
  simp only [stringWidth, safe, ite_true, width]

theorem display_width (h : Zcash.Types.Hash32) : stringWidth h.displayHex = 66 := by
  obtain ⟨safe, width⟩ := displayHex_shape h.toNat
  simp [Zcash.Types.Hash32.displayHex, stringWidth, safe, width]

theorem decimal_width (n : Nat) : stringWidth (toString n) = (toString n).utf8ByteSize + 2 := by
  simp only [stringWidth, plain_decimal, ite_true]

theorem paired_decimal_width (a b : Nat) : stringWidth (toString a ++ ":" ++ toString b) =
    (toString a).utf8ByteSize + (toString b).utf8ByteSize + 3 := by
  have colon : plain ":" = true := by
    simp only [plain, String.all_bool_eq]
    decide
  simp only [stringWidth, plain_append (plain_append (plain_decimal a) colon)
    (plain_decimal b), ite_true, String.utf8ByteSize_append]
  have : ":".utf8ByteSize = 1 := rfl
  omega

end Zcash.Runtime.NU8ScriptContextWidths
