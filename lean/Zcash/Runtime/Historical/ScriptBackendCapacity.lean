module

import all Init.System.ST
import all Lean.Data.Json.Basic
import all Zcash.Runtime.SignatureDigest.Blake2b
import all Zcash.Runtime.Historical.ScriptBackend
public import Zcash.Runtime.Historical.ScriptBackend

@[expose] public section

namespace Zcash.Runtime.Historical.ScriptBackend
open Lean Zcash.Pools.Transparent.Script Zcash.Primitives.Blake2b256
open Zcash.Runtime.NU8Compact (joinAcc)

private theorem ascii_bytes (cs : List Char) (ascii : ∀ c ∈ cs, c.utf8Size = 1) :
    (String.ofList cs).utf8ByteSize = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      ascii c (by simp), ih (fun d hd => ascii d (by simp [hd]))]
    simp [Nat.add_comm]

theorem nat_decimal_bytes {n digits : Nat} (positive : 0 < digits) (fits : n < 10 ^ digits) :
    (toString n).utf8ByteSize ≤ digits := by
  rw [Nat.toString_eq_ofList_toDigits, ascii_bytes]
  · exact (Nat.length_toDigits_le_iff (by decide) positive).mpr fits
  · intro c mem
    have h := Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Char.utf8Size_eq_one_iff.mpr (UInt32.le_trans h.2 (by decide))

theorem measure_nat (d n : Nat) :
    Zcash.Runtime.NU8Compact.measure (d+1) (toJson n) = some (toString n).utf8ByteSize := by
  change some (JsonNumber.toString ⟨Int.ofNat n, 0⟩).utf8ByteSize = _
  cases n with
  | zero =>
    change some (JsonNumber.toString ⟨0, 0⟩).utf8ByteSize = _
    rw [JsonNumber.toString]
    have z : toString (0 : Nat) = "0" := by
      rw [Nat.toString_eq_repr, Nat.repr_of_lt (by decide : 0 < 10)]
      rw [Nat.digitChar_eq_zero.mpr rfl, ← String.toList_inj, String.toList_singleton]
      rfl
    rw [z]
  | succ n =>
    have eq : JsonNumber.toString ⟨Int.ofNat (Nat.succ n), 0⟩ = (Int.ofNat (Nat.succ n)).repr := rfl
    have nonnegative : 0 ≤ Int.ofNat (Nat.succ n) := Int.natCast_nonneg _
    rw [eq, Int.repr_eq_ite, ite_eq_left nonnegative]
    rfl

private theorem digitChar_val_le {n : Nat} (h : n < 16) : n.digitChar.val ≤ 127 := by
  have hn : n < 10 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hn with h | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq := Nat.toNat_digitChar_of_lt_ten h
    change n.digitChar.val.toNat = _ at eq
    apply UInt32.le_iff_toNat_le.mpr
    change n.digitChar.val.toNat ≤ 127
    omega
  · rw [Nat.digitChar_eq_a.mpr rfl]; decide
  · rw [Nat.digitChar_eq_b.mpr rfl]; decide
  · rw [Nat.digitChar_eq_c.mpr rfl]; decide
  · rw [Nat.digitChar_eq_d.mpr rfl]; decide
  · rw [Nat.digitChar_eq_e.mpr rfl]; decide
  · rw [Nat.digitChar_eq_f.mpr rfl]; decide

private theorem nat20 {n : Nat} (h : n < 2 ^ 64) : (Wire.nat n).body.utf8ByteSize ≤ 20 :=
  nat_decimal_bytes (by decide) (Nat.lt_of_lt_of_le h (by decide))

private theorem nat10 {n : Nat} (h : n < 2 ^ 32) : (Wire.nat n).body.utf8ByteSize ≤ 10 :=
  nat_decimal_bytes (by decide) (Nat.lt_of_lt_of_le h (by decide))

private theorem nat3 {n : Nat} (h : n < 256) : (Wire.nat n).body.utf8ByteSize ≤ 3 :=
  nat_decimal_bytes (by decide) (Nat.lt_of_lt_of_le h (by decide))

private theorem digit_size {n : Nat} (h : n < 16) : n.digitChar.utf8Size = 1 :=
  Char.utf8Size_eq_one_iff.mpr (digitChar_val_le h)

private theorem hexFold_bytes (xs : List UInt8) (init : String) :
    (xs.foldl Wire.hexStep init).utf8ByteSize = init.utf8ByteSize + 2 * xs.length := by
  induction xs generalizing init with
  | nil => simp
  | cons u us ih =>
    have limit := u.toNat_lt
    rw [List.foldl_cons, ih]
    simp only [Wire.hexStep, String.utf8ByteSize_push, digit_size (n := u.toNat / 16) (by omega),
      digit_size (n := u.toNat % 16) (by omega), List.length_cons]
    omega

@[simp] theorem wire_hex_bytes (b : ByteArray) : (Wire.hex b).body.utf8ByteSize = 2 * b.size + 2 := by
  have h : (Wire.hexText b).utf8ByteSize = 2 * b.size := by
    rw [Wire.hexText, ← Array.foldl_toList, hexFold_bytes]
    change "".utf8ByteSize + 2 * b.data.toList.length = 2 * b.data.size
    rw [Array.length_toList]
    exact Nat.zero_add _
  simp only [Wire.hex, Wire.body, String.utf8ByteSize_append, h]
  have q1 : "\"".utf8ByteSize = 1 := rfl
  rw [q1]
  omega

private theorem joinAcc_bytes {α : Type} (f : α → String) (s : String) (xs : List α) :
    (joinAcc f s xs).utf8ByteSize = s.utf8ByteSize + (xs.map (fun x => (f x).utf8ByteSize + 1)).sum := by
  induction xs generalizing s with
  | nil => simp [joinAcc]
  | cons x xs ih =>
    simp only [joinAcc, ih, String.utf8ByteSize_append, List.map_cons, List.sum_cons]
    change s.utf8ByteSize + 1 + (f x).utf8ByteSize + _ = _
    omega

private def fieldCost (kv : String × Wire) : Nat :=
  (Wire.label kv.1).utf8ByteSize + 2 + kv.2.body.utf8ByteSize

private def fieldSum (fields : List (String × Wire)) : Nat := (fields.map fieldCost).sum

private theorem object_bound (fields : List (String × Wire)) :
    (Wire.object fields).body.utf8ByteSize ≤ fieldSum fields + 2 := by
  have cost (kv : String × Wire) : (Wire.field kv).utf8ByteSize + 1 = fieldCost kv := by
    simp only [Wire.field, fieldCost, String.utf8ByteSize_append]
    change _ + 1 + _ + 1 = _
    omega
  cases fields with
  | nil =>
    have h0 : "{}".utf8ByteSize ≤ fieldSum [] + 2 := by
      change 2 ≤ 0 + 2; exact Nat.le_refl _
    exact h0
  | cons f fs =>
    simp only [Wire.object, Wire.body, joinAcc_bytes, String.utf8ByteSize_append, cost,
      fieldSum, List.map_cons, List.sum_cons]
    have lb : "{".utf8ByteSize = 1 := rfl
    have rb : "}".utf8ByteSize = 1 := rfl
    have h := cost f
    rw [lb, rb]
    change _ + (fs.map fieldCost).sum + _ ≤ _
    omega

private theorem line_bound (rows : List Wire) :
    (Wire.line rows).utf8ByteSize ≤ 3 + (rows.map (fun w => w.body.utf8ByteSize + 1)).sum := by
  cases rows with
  | nil =>
    change 3 ≤ 3 + 0; exact Nat.le_refl _
  | cons r rs =>
    simp only [Wire.line, String.utf8ByteSize_append, joinAcc_bytes, List.map_cons, List.sum_cons]
    have lb : "[".utf8ByteSize = 1 := rfl
    have rb : "]\n".utf8ByteSize = 2 := rfl
    rw [lb, rb]
    omega

/-- The maximum quoted hex digest occupies 66 bytes, including both quotes. -/
def ResultFits (w : Wire) : Prop := w.body.utf8ByteSize ≤ 66

theorem hash_result_fits {output : ByteArray} (size : output.size ≤ 32) : ResultFits (.hex output) := by
  simp only [ResultFits, wire_hex_bytes]
  omega

theorem verify_result_fits (answer : Bool) : ResultFits (.bool answer) := by
  cases answer
  · change 5 ≤ 66; omega
  · change 4 ≤ 66; omega

theorem ack_result_fits : ResultFits (.optionalNat none) := by
  change 4 ≤ 66; omega

/-- Actual request serialization and the complete correct reply envelope,
including raw echoes and LF. Result association/primitive correctness and
process availability are deliberately separate. -/
structure FrameFits (rows : List Wire) : Prop where
  nonempty : rows ≠ []
  count : rows.length ≤ maxBatch
  request : (Wire.line rows).utf8ByteSize ≤ maxFrame
  reply : ∀ results : List Wire, results.length = rows.length → (∀ r ∈ results, ResultFits r) →
    (Wire.line (rows.zipWith Wire.echoed results)).utf8ByteSize ≤ maxFrame

private theorem echoed_bound (q w : Wire) (h : ResultFits w) :
    (Wire.echoed q w).body.utf8ByteSize ≤ q.body.utf8ByteSize + replyOverhead := by
  simp only [Wire.echoed, Wire.body, String.utf8ByteSize_append]
  have p1 : "{\"request\":".utf8ByteSize = 11 := rfl
  have p2 : ",\"result\":".utf8ByteSize = 10 := rfl
  have p3 : "}".utf8ByteSize = 1 := rfl
  rw [p1, p2, p3]
  unfold ResultFits Wire.body at h
  unfold replyOverhead
  omega

private def charged (w : Wire) : Nat := w.body.utf8ByteSize + replyOverhead + 1

private theorem request_charged (rows : List Wire) :
    (rows.map (fun w => w.body.utf8ByteSize + 1)).sum ≤ (rows.map charged).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih => simp only [List.map_cons, List.sum_cons, charged] at *; omega

private theorem reply_charged (rows results : List Wire) (h : ∀ r ∈ results, ResultFits r) :
    ((rows.zipWith Wire.echoed results).map (fun w => w.body.utf8ByteSize + 1)).sum ≤
      (rows.map charged).sum := by
  induction rows generalizing results with
  | nil => simp
  | cons r rs ih =>
    cases results with
    | nil => simp
    | cons w ws =>
      have head := echoed_bound r w (h w (by simp))
      have tail := ih ws (fun q m => h q (by simp [m]))
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, charged] at *
      omega

private theorem fits_of_charged {rows : List Wire} (nonempty : rows ≠ []) (count : rows.length ≤ maxBatch)
    (budget : 3 + (rows.map charged).sum ≤ maxFrame) : FrameFits rows := by
  refine ⟨nonempty, count, Nat.le_trans (line_bound _) (Nat.le_trans (Nat.add_le_add_left (request_charged _) 3) budget), ?_⟩
  intro results _ h
  exact Nat.le_trans (line_bound _) (Nat.le_trans (Nat.add_le_add_left (reply_charged _ _ h) 3) budget)

private theorem site_cost {s : VM.Site} (h : SiteFits s) : fieldSum (siteFields s) ≤ 20100 := by
  have phase : (Wire.symbol (phaseName s.phase)).body.utf8ByteSize ≤ 8 := by
    cases s.phase <;> decide
  have pc := nat10 h.2.1
  have op := nat3 h.2.2.2
  have ord := nat10 h.2.2.1
  have prog := h.1
  simp only [siteFields, fieldSum, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    fieldCost, wire_hex_bytes]
  change 9 + (Wire.symbol (phaseName s.phase)).body.utf8ByteSize +
    (11 + (2 * s.program.size + 2) + (6 + (Wire.nat s.pc).body.utf8ByteSize +
    (10 + (Wire.nat s.opcode).body.utf8ByteSize + (11 + (Wire.nat s.ordinal).body.utf8ByteSize + 0)))) ≤ _
  omega

private theorem candidate_cost {c : VM.Candidate} (h : CandidateFits c) : fieldSum (candidateFields c) ≤ 22300 := by
  have s := site_cost h.1
  have sig := nat10 h.2.1
  have key := nat10 h.2.2.1
  have a := h.2.2.2.1
  have b := h.2.2.2.2
  simp only [candidateFields, fieldSum, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, fieldCost, wire_hex_bytes]
  change fieldSum (siteFields c.site) + (18 + (Wire.nat c.signatureIndex).body.utf8ByteSize +
    (12 + (Wire.nat c.keyIndex).body.utf8ByteSize + (11 + (2 * c.operand.size + 2) +
      (7 + (2 * c.key.size + 2) + 0)))) ≤ _
  omega

private theorem event_cost {e : VM.Event} (h : EventFieldsFit e) :
    (Wire.object (eventFields e)).body.utf8ByteSize ≤ 2 * Batch.maxInputBytes + 24000 := by
  refine Nat.le_trans (object_bound _) ?_
  cases e with
  | attempt => exact False.elim h
  | hash s a input output =>
    obtain ⟨site, inputWidth, out⟩ := h
    have sCost := site_cost site
    have alg : (Wire.symbol (algorithmName a)).body.utf8ByteSize ≤ 11 := by cases a <;> decide
    simp only [eventFields, List.cons_append, fieldSum, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, fieldCost, wire_hex_bytes]
    change 14 + (fieldSum (siteFields s) + (13 + (Wire.symbol (algorithmName a)).body.utf8ByteSize +
      (9 + (2 * input.size + 2) + (10 + (2 * output.size + 2) + 0)))) + 2 ≤ _
    omega
  | verify t digest result =>
    obtain ⟨c, der, _, width, answer⟩ := h
    have cc := candidate_cost c
    have tag := nat3 t.tag.toNat_lt
    subst result
    simp only [eventFields, List.cons_append, fieldSum, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, fieldCost, wire_hex_bytes]
    change 16 + (fieldSum (candidateFields t.candidate) + (7 + (2 * t.der.size + 2) +
      (7 + (Wire.nat t.tag.toNat).body.utf8ByteSize + (10 + (2 * digest.size + 2) + (15 + 0))))) + 2 ≤ _
    omega

theorem event_fits_frames {context : Json} {event : VM.Event} (h : EventFits context event) :
    FrameFits [eventWire context event] := by
  obtain ⟨⟨size, measured, small⟩, fields⟩ := h
  have ctx : (Wire.context context).body.utf8ByteSize ≤ size :=
    Zcash.Runtime.NU8Compact.core_le _ _ _ measured
  have body := event_cost fields
  have packet := object_bound [("kind", .symbol "event"), ("context", .context context),
    ("event", .object (eventFields event))]
  change (eventWire context event).body.utf8ByteSize ≤ 15 + (11 + (Wire.context context).body.utf8ByteSize +
    (9 + (Wire.object (eventFields event)).body.utf8ByteSize + 0)) + 2 at packet
  apply fits_of_charged (by simp) (by change 1 ≤ maxBatch; decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, charged]
  unfold maxFrame maxContextBytes Batch.maxInputBytes replyOverhead at *
  omega

private theorem optNat20 {n : Option Nat} (h : n.all (· < 2 ^ 64)) :
    (Wire.optionalNat n).body.utf8ByteSize ≤ 20 := by
  cases n with
  | none => change 4 ≤ 20; omega
  | some n => exact nat20 (of_decide_eq_true h)

private theorem optVersion {v : Option Nat} (h : v.all (fun n => n == 3 || n == 4 || n == 6)) :
    (Wire.optionalNat v).body.utf8ByteSize ≤ 20 := by
  cases v with
  | none => change 4 ≤ 20; omega
  | some v =>
    apply nat20
    simp only [Option.all, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (rfl | rfl) | rfl <;> omega

private theorem blakeIdentity_size {r : Batch.Request} (h : BlakeFits r) :
    (blakeIdentity r).body.utf8ByteSize ≤ 240 := by
  obtain ⟨_, j, o, i, s, v⟩ := h
  have j := nat20 j
  have o := nat20 o
  have i := nat20 i
  have s := optNat20 s
  have v := optVersion v
  have stage : (Wire.symbol (Zcash.Runtime.SignatureDigest.stageName r.stage)).body.utf8ByteSize ≤ 30 := by
    cases r.stage <;> decide
  unfold blakeIdentity
  refine Nat.le_trans (object_bound _) ?_
  change (7 + (Wire.nat r.job).body.utf8ByteSize +
    (14 + (Wire.nat r.occurrence).body.utf8ByteSize +
      (9 + (Wire.symbol (Zcash.Runtime.SignatureDigest.stageName r.stage)).body.utf8ByteSize +
        (9 + (Wire.nat r.index).body.utf8ByteSize +
          (18 + (Wire.optionalNat r.signingRequest).body.utf8ByteSize +
            (11 + (Wire.optionalNat r.version).body.utf8ByteSize + 0)))))) + 2 ≤ _
  omega

private theorem blake_row_bound {r : Batch.Request} (h : BlakeFits r) (input : ByteArray)
    (piece : Option (Nat × Bool)) (offset : ∀ p ∈ piece, p.1 < 2 ^ 64) :
    charged (blakeWire r input piece) ≤ 2 * input.size + 512 := by
  have i := blakeIdentity_size h
  have p := wire_hex_bytes r.personalization.val
  rw [r.personalization.property] at p
  have inp := wire_hex_bytes input
  unfold charged blakeWire
  refine Nat.le_trans (Nat.add_le_add_right ((Nat.add_le_add_right (object_bound _) _)) _) ?_
  cases piece with
  | none =>
    change (15 + (12 + (blakeIdentity r).body.utf8ByteSize +
      (19 + (Wire.hex r.personalization.val).body.utf8ByteSize +
        (9 + (Wire.hex input).body.utf8ByteSize + 0))) + 2) + replyOverhead + 1 ≤ _
    unfold replyOverhead
    omega
  | some part =>
    obtain ⟨off, last⟩ := part
    have o : (Wire.nat off).body.utf8ByteSize ≤ 20 := nat20 (offset (off, last) (by simp))
    have b : (Wire.bool last).body.utf8ByteSize ≤ 5 := by cases last <;> decide
    change (15 + (12 + (blakeIdentity r).body.utf8ByteSize +
      (19 + (Wire.hex r.personalization.val).body.utf8ByteSize +
        (10 + (Wire.nat off).body.utf8ByteSize + (8 + (Wire.bool last).body.utf8ByteSize +
          (9 + (Wire.hex input).body.utf8ByteSize + 0))))) + 2) + replyOverhead + 1 ≤ _
    unfold replyOverhead
    omega

private theorem small_of_charge {r : Batch.Request} (h : blakeCost r ≤ maxFrame - 3) :
    r.input.size ≤ Batch.maxInputBytes := by
  by_cases ht : r.input.size ≤ Batch.maxInputBytes
  · exact ht
  · simp [blakeCost, ht, maxFrame] at h

private theorem mem_le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · simp
    · have h := ih mem
      simp only [List.sum_cons]
      omega

private theorem sum_map_le {α : Type} {f g : α → Nat} {xs : List α}
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun q mem => h q (by simp [mem])))

/-- The exact greedy call used by `blakeBatches` does not reorder, duplicate,
or omit an item, and every emitted frame fits both endpoints. -/
theorem blake_batch_fits {r : Batch.Request} {rs : List Batch.Request}
    (small : r.input.size ≤ Batch.maxInputBytes) (legal : ∀ q ∈ r :: rs, BlakeFits q) :
    let cut := takeBatch blakeCost (maxFrame - 3 - blakeCost r) (maxBatch - 1) rs
    (r :: cut.1) ++ cut.2 = r :: rs ∧
      FrameFits ((r :: cut.1).map fun q => blakeWire q q.input) := by
  dsimp only
  cases cut : takeBatch blakeCost (maxFrame - 3 - blakeCost r) (maxBatch - 1) rs with
  | mk front rest =>
    have h := takeBatch_spec blakeCost (maxFrame - 3 - blakeCost r) (maxBatch - 1) rs
    rw [cut] at h
    obtain ⟨same, count, budget⟩ := h
    refine ⟨by simp [same], fits_of_charged (by simp) ?_ ?_⟩
    · simp [maxBatch] at count ⊢
      omega
    have first : blakeCost r ≤ maxFrame - 3 := by
      simp only [blakeCost, ite_eq_left small]
      unfold maxFrame Batch.maxInputBytes at *
      omega
    have keep : ∀ q ∈ r :: front, charged (blakeWire q q.input) ≤ blakeCost q := by
      intro q mem
      have present : q ∈ r :: rs := by
        simpa [List.cons_append, same] using List.mem_append_left rest mem
      have weight : blakeCost q ≤ maxFrame - 3 := by
        rcases List.mem_cons.mp mem with rfl | inFront
        · exact first
        · have := mem_le_sum (List.mem_map_of_mem (f := blakeCost) inFront)
          omega
      rw [blakeCost, ite_eq_left (small_of_charge weight)]
      exact blake_row_bound (legal _ present) _ _ (by simp)
    have sum : ((r :: front).map fun q => charged (blakeWire q q.input)).sum ≤
        ((r :: front).map blakeCost).sum := sum_map_le keep
    change charged (blakeWire r r.input) + (front.map (fun q => charged (blakeWire q q.input))).sum ≤
      blakeCost r + (front.map blakeCost).sum at sum
    simp only [List.map_map, List.map_cons, List.sum_cons]
    refine Nat.le_trans (Nat.add_le_add_left sum 3) ?_
    change (front.map blakeCost).sum ≤ maxFrame - 3 - blakeCost r at budget
    have overhead : 3 ≤ maxFrame := by decide
    omega

/-- The stream step uses precisely the next slice; there is no padding or
re-encoding before updating the single personalized hash state. -/
theorem stream_piece_fits {r : Batch.Request} (legal : BlakeFits r) {offset : Nat}
    (live : offset < r.input.size) :
    let after := streamEnd r offset
    let bytes := r.input.extract offset after
    0 < bytes.size ∧ bytes.size ≤ streamChunkBytes ∧ offset + bytes.size = after ∧
      bytes ++ r.input.extract after r.input.size = r.input.extract offset r.input.size ∧
      FrameFits [streamWire r offset] := by
  dsimp only [streamEnd]
  have included : min (offset + streamChunkBytes) r.input.size ≤ r.input.size := Nat.min_le_right ..
  have next : offset < min (offset + streamChunkBytes) r.input.size := by
    unfold streamChunkBytes
    omega
  have size := @ByteArray.size_extract r.input offset (min (offset + streamChunkBytes) r.input.size)
  rw [Nat.min_eq_left included] at size
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact (ByteArray.extract_eq_extract_append_extract _ (by omega) included).symm
  apply fits_of_charged (by simp) (by change 1 ≤ maxBatch; decide)
  have offsets : ∀ p ∈ some (offset, decide (streamEnd r offset = r.input.size)), p.1 < 2 ^ 64 := by
    intro p hp
    simp at hp
    subst p
    exact Nat.lt_trans live legal.1
  have bound : charged (streamWire r offset) ≤
      2 * (r.input.extract offset (streamEnd r offset)).size + 512 :=
    blake_row_bound legal (r.input.extract offset (streamEnd r offset))
      (some (offset, decide (streamEnd r offset = r.input.size))) offsets
  change 3 + (charged (streamWire r offset) + 0) ≤ maxFrame
  rw [Nat.add_zero]
  refine Nat.le_trans (Nat.add_le_add_left bound 3) ?_
  have piece : (r.input.extract offset (streamEnd r offset)).size ≤ streamChunkBytes := by
    change (r.input.extract offset (min (offset + streamChunkBytes) r.input.size)).size ≤ _
    omega
  unfold streamChunkBytes at piece
  unfold maxFrame
  omega

/-- Success of the capacity/shape preflight does not assume a live worker. -/
theorem checkEvent_fits {ctx : Json} {event : VM.Event} (h : EventFits ctx event) :
    checkEvent ctx event = .ok () := by
  obtain ⟨⟨size, measured, small⟩, fields⟩ := h
  cases event with
  | attempt => exact False.elim fields
  | hash site a input output =>
    have out := fields.2.2
    simp [checkEvent, checkRequest, out, fields, measured, Nat.not_lt_of_ge small,
      bind, Except.bind, pure, Except.pure]
  | verify trial digest result =>
    have tag := fields.2.2.1
    have width := fields.2.2.2.1
    have answer := fields.2.2.2.2
    subst result
    simp [checkEvent, checkRequest, tag, width, fields, measured, Nat.not_lt_of_ge small,
      bind, Except.bind, pure, Except.pure]

/-- Given delivery of the single associated native hash result, the runtime's
own schema guard cannot prevent the exact decoded event from resuming. -/
theorem call_hash_complete {backend : Backend} {ctx : Json} {site : VM.Site}
    {alg : VM.Algorithm} {input output : ByteArray} {result : Json}
    {w t : ST.Internal.Void IO.RealWorld}
    (fit : EventFits ctx (.hash site alg input .empty))
    (ran : nativeEventExchange backend ctx (.hash site alg input .empty) w = .ok #[result] t)
    (decoded : decodeResult alg.width result = .ok output) :
    backend.call ctx (.hash site alg input .empty) w = .ok (.hash site alg input output) t := by
  unfold Backend.call checkLocalFrame
  rw [checkEvent_fits fit]
  change EST.tryCatch (EST.bind (EST.pure (() : Unit)) (fun _ =>
    EST.bind (nativeEventExchange backend ctx (.hash site alg input .empty)) (fun rows =>
      EST.bind (resultBytes backend rows[0]! alg.width) (fun bytes =>
        EST.pure (VM.Event.hash site alg input bytes))))) _ w = _
  simp [EST.tryCatch, EST.bind, EST.pure, ran, resultBytes, decoded]
  rfl

/-- Negative native answers obey the same completion equation as positives. -/
theorem call_verify_complete {backend : Backend} {ctx : Json} {trial : VM.Trial}
    {digest : ByteArray} {valid : Bool} {w t : ST.Internal.Void IO.RealWorld}
    (fit : EventFits ctx (.verify trial digest false))
    (ran : nativeEventExchange backend ctx (.verify trial digest false) w = .ok #[.bool valid] t) :
    backend.call ctx (.verify trial digest false) w = .ok (.verify trial digest valid) t := by
  unfold Backend.call checkLocalFrame
  rw [checkEvent_fits fit]
  change EST.tryCatch (EST.bind (EST.pure (() : Unit)) (fun _ =>
    EST.bind (nativeEventExchange backend ctx (.verify trial digest false)) (fun rows =>
      match rows[0]! with
      | .bool b => EST.pure (VM.Event.verify trial digest b)
      | _ => failure backend .protocol "verify result type"))) _ w = _
  simp [EST.tryCatch, EST.bind, EST.pure, ran]

theorem ownedFor_local_complete {backend : Backend}
    {profile : Zcash.Validation.Historical.ScriptLocal.Profile} {ctx : Json} {event reply : VM.Event}
    (own : (profile.hash.isSome && profile.verify.isSome) = true) (shape : checkRequest event = .ok ())
    (answer : profile.answer event = some reply) (world : ST.Internal.Void IO.RealWorld) :
    ownedFor backend profile ctx event world = .ok reply world := by
  simp only [ownedFor, checkOwned, own, ↓reduceIte, shape, answer]
  rfl

theorem ownedFor_complete {backend : Backend} {profile : Zcash.Validation.Historical.ScriptLocal.Profile}
    {ctx : Json} {event reply : VM.Event} (fit : EventFits ctx event)
    (answer : profile.answer event = some reply) (world : ST.Internal.Void IO.RealWorld) :
    ownedFor backend profile ctx event world = .ok reply world := by
  by_cases own : (profile.hash.isSome && profile.verify.isSome) = true
  · have fits := checkEvent_fits fit
    unfold checkEvent at fits
    cases checked : checkRequest event with
    | error err => simp [checked, bind, Except.bind] at fits
    | ok u =>
      cases u
      exact ownedFor_local_complete own checked answer world
  · simp only [ownedFor, checkOwned, own, ↓reduceIte, checkLocalFrame, checkEvent_fits fit, answer]
    rfl

end Zcash.Runtime.Historical.ScriptBackend
