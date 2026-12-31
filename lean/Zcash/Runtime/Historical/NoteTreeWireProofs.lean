module

public import Zcash.Runtime.Historical.NoteTreeWire
import all Zcash.Runtime.Historical.NoteTreeWire
import Init.Data.Nat.ToString
import all Init.Data.Repr
import Init.Data.String.Lemmas
import Init.Data.String.Lemmas.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Zcash.Runtime.Historical.NoteTree.Wire

private theorem digit_size {n : Nat} (h : n < 16) : n.digitChar.utf8Size = 1 := by
  interval_cases n <;> simp only [Nat.digitChar, Nat.reduceEqDiff, ↓reduceIte] <;> decide

private theorem digit_hex {n : Nat} (h : n < 16) : lowerHex n.digitChar = true := by
  interval_cases n <;> simp only [Nat.digitChar, Nat.reduceEqDiff, ↓reduceIte] <;> decide

private theorem literal_sizes :
    "[".utf8ByteSize = 1 ∧ "]".utf8ByteSize = 1 ∧ "\n".utf8ByteSize = 1 ∧
    "{".utf8ByteSize = 1 ∧ "}".utf8ByteSize = 1 ∧ ":".utf8ByteSize = 1 ∧
    ",".utf8ByteSize = 1 ∧ "\"".utf8ByteSize = 1 ∧ "candidate".utf8ByteSize = 9 ∧
    "domain".utf8ByteSize = 6 ∧ "job".utf8ByteSize = 3 ∧ "left".utf8ByteSize = 4 ∧
    "level".utf8ByteSize = 5 ∧ "message".utf8ByteSize = 7 ∧ "parent".utf8ByteSize = 6 ∧
    "phase".utf8ByteSize = 5 ∧ "pool".utf8ByteSize = 4 ∧ "position".utf8ByteSize = 8 ∧
    "rawSha256".utf8ByteSize = 9 ∧ "right".utf8ByteSize = 5 ∧ "round".utf8ByteSize = 5 ∧
    "{\"request\":".utf8ByteSize = 11 ∧ ",\"result\":".utf8ByteSize = 10 ∧
    "}]".utf8ByteSize = 2 ∧ "null".utf8ByteSize = 4 ∧ "null}]".utf8ByteSize = 6 := by decide

private theorem ascii_width (cs : List Char) (h : ∀ c ∈ cs, c.utf8Size = 1) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      h c (by simp), ih (fun d hd => h d (by simp [hd]))]
    simp [Nat.add_comm]

private theorem decimal_width {n k : Nat} (positive : 0 < k) (bound : n < 10 ^ k) :
    n.repr.utf8ByteSize ≤ k := by
  rw [Nat.repr_eq_ofList_toDigits, ascii_width]
  · exact (Nat.length_toDigits_le_iff (by decide : 1 < 10) positive).mpr bound
  · intro c member
    have hc := Char.isDigit_iff_toNat.mp (Nat.isDigit_of_mem_toDigits (by decide) (by decide) member)
    apply Char.utf8Size_eq_one_iff.mpr
    change c.toNat ≤ 127
    have hi : c.toNat ≤ 57 := hc.2
    omega

private theorem hash_width_aux (width value : Nat) (out : String) :
    (displayHash.go width value out).utf8ByteSize = out.utf8ByteSize + width := by
  induction width generalizing out with
  | zero => simp [displayHash.go]
  | succ width ih =>
    rw [displayHash.go, ih, String.utf8ByteSize_push, digit_size (Nat.mod_lt _ (by decide))]
    omega

private theorem hash_width (x : Zcash.Types.Hash32) : (displayHash x).utf8ByteSize = 64 := by
  simpa [displayHash] using hash_width_aux 64 x.toNat ""

private theorem high_digit (b : UInt8) : b.toNat / 16 < 16 := by
  have bound : b.toNat < 256 := UInt8.toNat_lt_size b
  omega

private theorem byteFold_width (bytes : List UInt8) (out : String) :
    (bytes.foldl addByte out).utf8ByteSize = out.utf8ByteSize + 2 * bytes.length := by
  induction bytes generalizing out with
  | nil => simp
  | cons b bytes ih =>
    simp only [List.foldl_cons, ih, addByte, String.utf8ByteSize_push,
      digit_size (high_digit b), digit_size (Nat.mod_lt _ (by decide : 0 < 16)), List.length_cons]
    omega

@[simp] theorem hex_width {n : Nat} (b : Bytes n) : (hex b).utf8ByteSize = 2 * n := by
  have size : b.val.data.size = n := b.property
  unfold hex
  change (b.val.data.foldl addByte "").utf8ByteSize = _
  rw [← Array.foldl_toList, byteFold_width, Array.length_toList, size]
  simp

private theorem byteFold_hex (bytes : List UInt8) (out : String)
    (valid : out.all lowerHex = true) : (bytes.foldl addByte out).all lowerHex = true := by
  induction bytes generalizing out with
  | nil => exact valid
  | cons b bytes ih =>
    apply ih
    simp only [addByte, String.all_bool_eq, String.toList_push, List.all_append, List.all_cons,
      List.all_nil, digit_hex (high_digit b), digit_hex (Nat.mod_lt _ (by decide : 0 < 16)),
      Bool.and_true]
    simpa only [String.all_bool_eq] using valid

@[simp] theorem hex_lower {n : Nat} (b : Bytes n) : (hex b).all lowerHex = true := by
  unfold hex
  rw [← Array.foldl_toList]
  exact byteFold_hex b.val.data.toList "" (by simp)

private theorem pool_width (p : Pool) : p.label.utf8ByteSize ≤ 8 := by cases p <;> decide
private theorem phase_width (p : Phase) : p.label.utf8ByteSize ≤ 6 := by cases p <;> decide
private theorem domain_width (p : Pool) : p.domain.utf8ByteSize ≤ 24 := by cases p <;> decide

/-- The widest actual query has a 20-digit job, 10-digit round and position,
2-digit level, Ironwood/parent labels, a 24-byte domain, five 32-byte hex
fields, and a 65-byte packed message. Counts include all 13 keys. -/
theorem query_width (q : Query) : q.render.utf8ByteSize ≤ 677 := by
  have job := decimal_width (k := 20) (by decide) (Nat.lt_of_lt_of_le q.job.isLt (by decide))
  have round := decimal_width (k := 10) (by decide) (Nat.lt_of_lt_of_le q.round.isLt (by decide))
  have pos := decimal_width (k := 10) (by decide) (Nat.lt_of_lt_of_le q.position.isLt (by decide))
  have level := decimal_width (k := 2) (by decide) (Nat.lt_of_lt_of_le q.level.isLt (by decide))
  have pool := pool_width q.pool
  have phase := phase_width q.phase
  have domain := domain_width q.pool
  simp only [Query.render, renderFields, Query.fields, separated, separatedTail, Atom.render, quote,
    String.utf8ByteSize_append, hex_width, hash_width, literal_sizes]
  omega

private theorem result_width (r : Result) : (resultText r).utf8ByteSize ≤ 66 := by
  cases r <;> simp [resultText, quote, String.utf8ByteSize_append, literal_sizes]

/-- The provider copies one whole query for each ordered result: none of the
context, node, or packed-message fields are amortized across a batch. -/
theorem reply_member_width (row : Query × Result) : (replyMember row).utf8ByteSize ≤ 765 := by
  have q := query_width row.1
  have r := result_width row.2
  simp only [replyMember, replyPrefix, String.utf8ByteSize_append, literal_sizes]
  omega

private theorem commaTail_width {α : Type} (f : α → String) (width : Nat)
    (fits : ∀ x, (f x).utf8ByteSize ≤ width) (xs : List α) (out : String) :
    (separatedTail f out xs).utf8ByteSize ≤ out.utf8ByteSize + xs.length * (width + 1) := by
  induction xs generalizing out with
  | nil => simp [separatedTail]
  | cons x xs ih =>
    have b := ih (out ++ "," ++ f x)
    have item := fits x
    simp only [separatedTail, List.length_cons, Nat.succ_mul, String.utf8ByteSize_append, literal_sizes] at b ⊢
    omega

private theorem comma_width {α : Type} (f : α → String) (width : Nat)
    (fits : ∀ x, (f x).utf8ByteSize ≤ width) (xs : List α) (ne : xs ≠ []) :
    (separated f xs).utf8ByteSize + 1 ≤ xs.length * (width + 1) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have tail := commaTail_width f width fits xs (f x)
    have hd := fits x
    simp only [separated, List.length_cons, Nat.succ_mul]
    omega

/-- Covers the native input guard, including the final LF and the provider's
nonempty, at-most-sixteen batch cardinality. -/
theorem request_batch_width (queries : List Query) (nonempty : queries ≠ [])
    (count : queries.length ≤ maxBatch) : (requestLine queries).utf8ByteSize ≤ 10850 := by
  have b := comma_width Query.render 677 query_width queries nonempty
  simp only [requestLine, requestBody, String.utf8ByteSize_append, literal_sizes]
  unfold maxBatch at count
  omega

/-- Covers the physical reply, including the result quotations, every echo,
commas, enclosing array and LF. The Lean reader counts only the body. -/
theorem reply_batch_width (rows : List (Query × Result)) (nonempty : rows ≠ [])
    (count : rows.length ≤ maxBatch) : (replyLine rows).utf8ByteSize ≤ 12258 := by
  have b := comma_width replyMember 765 reply_member_width rows nonempty
  simp only [replyLine, replyBody, String.utf8ByteSize_append, literal_sizes]
  unfold maxBatch at count
  omega

@[simp] theorem singleton_request (q : Query) : requestLine [q] = "[" ++ q.render ++ "]\n" := by
  simp only [requestLine, requestBody, separated, separatedTail, String.append_assoc]
  rfl

private theorem singleton_reply (q : Query) (result : Result) :
    replyBody [(q, result)] = ("[" ++ replyPrefix q.render) ++ resultText result ++ "}]" := by
  simp only [replyBody, separated, separatedTail, replyMember, String.append_assoc]
  rfl

private theorem extract_result (header text : String) :
    (((header ++ quote text ++ "}]").drop (header.length + 1)).dropEnd 3).copy = text := by
  apply String.toList_injective
  rw [String.Slice.toList_copy_dropEnd, String.toList_copy_drop]
  have body : (header ++ quote text ++ "}]").toList =
      (header ++ "\"").toList ++ (text.toList ++ ['"', '}', ']']) := by
    simp [quote, List.append_assoc]
  have lead : header.length + 1 = (header ++ "\"").toList.length := by simp [String.length_toList]
  rw [body, lead, List.drop_append_length, List.length_append]
  change (text.toList ++ ['"', '}', ']']).take (text.toList.length + 3 - 3) = _
  simp

/-- The actual fast path reads every canonical Rust singleton, reusing only
an exact textual echo of the query; noncanonical input is still passed to
the backend's ordinary duplicate-key/cardinality checks. -/
@[simp] theorem canonical_result (q : Query) (result : Result) :
    canonicalResult q.render (replyBody [(q, result)]) = some (resultJson result) := by
  rw [singleton_reply]
  cases result with
  | none => simp [canonicalResult, resultText, resultJson, String.append_assoc]
  | some node =>
    simp only [canonicalResult, resultText, resultJson]
    have notNull : ("[" ++ replyPrefix q.render) ++ quote (hex node) ++ "}]" ≠
        ("[" ++ replyPrefix q.render) ++ "null}]" := by
      intro eq
      have sizes := congrArg String.utf8ByteSize eq
      simp only [quote, String.utf8ByteSize_append, hex_width, literal_sizes] at sizes
      omega
    simp only [beq_iff_eq, notNull, ↓reduceIte, extract_result, hex_width, hex_lower]
    simp

private def printable (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126

private def clean (s : String) : Prop := s.toList.all printable = true

private instance (s : String) : Decidable (clean s) := inferInstanceAs (Decidable (_ = true))

private theorem clean_append (s t : String) :
    clean (s ++ t) ↔ clean s ∧ clean t := by
  simp [clean, List.all_append]

private theorem clean_empty : clean "" := by decide

private theorem fixed_clean :
    clean "[" ∧ clean "]" ∧ clean "{" ∧ clean "}" ∧ clean ":" ∧ clean "," ∧ clean "\"" ∧
    clean "candidate" ∧ clean "domain" ∧ clean "job" ∧ clean "left" ∧ clean "level" ∧
    clean "message" ∧ clean "parent" ∧ clean "phase" ∧ clean "pool" ∧ clean "position" ∧
    clean "rawSha256" ∧ clean "right" ∧ clean "round" ∧ clean "{\"request\":" ∧
    clean ",\"result\":" ∧ clean "null" := by decide

private theorem hex_printable {c : Char} (h : lowerHex c = true) : printable c = true := by
  simp only [lowerHex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Char.le_def,
    UInt32.le_iff_toNat_le] at h
  simp only [printable, Bool.and_eq_true, decide_eq_true_eq]
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · change 48 ≤ c.toNat at hl
    change c.toNat ≤ 57 at hr
    omega
  · change 97 ≤ c.toNat at hl
    change c.toNat ≤ 102 at hr
    omega

private theorem clean_hex {n : Nat} (bytes : Bytes n) : clean (hex bytes) := by
  have lower := hex_lower bytes
  rw [String.all_bool_eq, List.all_eq_true] at lower
  exact List.all_eq_true.mpr (fun c h => hex_printable (lower c h))

private theorem repr_clean (n : Nat) : clean n.repr := by
  apply List.all_eq_true.mpr
  rw [Nat.toList_repr]
  intro c h
  have digit := Char.isDigit_iff_toNat.mp
    (Nat.isDigit_of_mem_toDigits (by decide : 0 < 10) (by decide : 10 ≤ 10) h)
  simp only [printable, Bool.and_eq_true, decide_eq_true_eq]
  change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at digit
  omega

private theorem clean_hash_go (w n : Nat) (out : String) (safe : clean out) :
    clean (displayHash.go w n out) := by
  induction w generalizing out with
  | zero => exact safe
  | succ w ih =>
    rw [displayHash.go]
    apply ih
    simp only [clean, String.toList_push, List.all_append, List.all_cons, List.all_nil,
      hex_printable (digit_hex (Nat.mod_lt _ (by decide : 0 < 16))), Bool.and_true]
    exact safe

private theorem clean_hash (x : Zcash.Types.Hash32) : clean (displayHash x) :=
  clean_hash_go 64 x.toNat "" clean_empty

private theorem pool_clean (p : Pool) : clean p.label := by cases p <;> decide
private theorem phase_clean (p : Phase) : clean p.label := by cases p <;> decide
private theorem domain_clean (p : Pool) : clean p.domain := by cases p <;> decide

private theorem query_clean (q : Query) : clean q.render := by
  simp only [Query.render, renderFields, Query.fields, separated, separatedTail, Atom.render, quote, clean_append,
    fixed_clean, clean_hash, clean_hex, repr_clean, pool_clean, phase_clean, domain_clean, and_self]

private theorem clean_tail {α : Type} (f : α → String) (safe : ∀ x, clean (f x))
    (xs : List α) (out : String) (start : clean out) : clean (separatedTail f out xs) := by
  induction xs generalizing out with
  | nil => exact start
  | cons x xs ih =>
    apply ih
    simp [clean_append, start, safe, fixed_clean]

private theorem clean_separated {α : Type} (f : α → String) (safe : ∀ x, clean (f x)) (xs : List α) :
    clean (separated f xs) := by
  cases xs with
  | nil => exact clean_empty
  | cons x xs => exact clean_tail f safe xs (f x) (safe x)

private theorem clean_member (row : Query × Result) : clean (replyMember row) := by
  have result : clean (resultText row.2) := by
    cases row.2 <;> simp [resultText, quote, clean_append, fixed_clean, clean_hex]
  simp [replyMember, replyPrefix, clean_append, fixed_clean, query_clean, result]

private theorem clean_utf8_no_lf {s : String} (safe : clean s) :
    (10 : UInt8) ∉ s.toUTF8.data.toList := by
  change (10 : UInt8) ∉ s.toByteArray.data.toList
  rw [← String.utf8Encode_toList, List.utf8Encode_eq_toByteArray, List.toList_data_toByteArray]
  intro mem
  obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp mem
  have p := List.all_eq_true.mp safe c hc
  simp only [printable, Bool.and_eq_true, decide_eq_true_eq] at p
  have one : c.utf8Size = 1 := Char.utf8Size_eq_one_iff.mpr (by change c.toNat ≤ 127; omega)
  rw [String.utf8EncodeChar_eq_singleton one, List.mem_singleton] at hb
  have bad := congrArg UInt8.toNat hb
  simp only [UInt32.toNat_toUInt8] at bad
  change 10 = c.toNat % 256 at bad
  omega

theorem request_no_lf (rows : List Query) : (10 : UInt8) ∉ (requestBody rows).toUTF8.data.toList := by
  apply clean_utf8_no_lf
  simp [requestBody, clean_append, fixed_clean, clean_separated _ query_clean]

theorem reply_no_lf (rows : List (Query × Result)) : (10 : UInt8) ∉ (replyBody rows).toUTF8.data.toList := by
  apply clean_utf8_no_lf
  simp [replyBody, clean_append, fixed_clean, clean_separated _ clean_member]

end Zcash.Runtime.Historical.NoteTree.Wire
