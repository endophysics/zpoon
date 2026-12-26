module

public import Zcash.Primitives.Equihash.Exec
public import Zcash.Primitives.Blake2b.Proofs
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Zcash.Primitives.Equihash

open Spec

@[simp] theorem bytes_length (b : ByteArray) : (bytes b).length = b.size := by
  simp only [bytes, List.length_map, Array.length_toList, ByteArray.size]

theorem execHash_eq_model : execHash = modelHash := by
  funext p msg
  simp only [execHash, modelHash, hashWith, Blake2b.hashSized_eq_spec]
  rfl

theorem Profile.select_iff (n k : Nat) (p : Profile) :
    Profile.select n k = some p ↔ n = p.params.n ∧ k = p.params.k := by
  unfold Profile.select
  cases p <;> split <;> (try split) <;> simp_all [Profile.params]

theorem profile_200_9 :
    Profile.n200k9.count = 512 ∧ Profile.n200k9.indexWidth = 21 ∧
      Profile.n200k9.solutionBytes = 1344 ∧ Profile.n200k9.hashBytes = 50 := by decide

theorem profile_48_5 :
    Profile.n48k5.count = 32 ∧ Profile.n48k5.indexWidth = 9 ∧
      Profile.n48k5.solutionBytes = 36 ∧ Profile.n48k5.hashBytes = 60 := by decide

theorem Profile.exact_bits (p : Profile) : 8 * p.solutionBytes = p.count * p.indexWidth := by
  cases p <;> decide

/-- Each generator input appends only its four counter bytes. The local whole-message execution
    takes one prefix block and one final block, not a 64-byte-digest shortcut. -/
theorem hash_extent (S : List Byte) (hs : S.length = 140) (counter : Fin (2 ^ 32)) :
    (S ++ powcount counter).length = 144 ∧ Blake2b.Spec.blockCount (S ++ powcount counter).length = 2 := by
  have size : (S ++ powcount counter).length = 144 := by simp [powcount, I2LEOSP, hs]
  exact ⟨size, size ▸ (by decide : Blake2b.Spec.blockCount 144 = 2)⟩

/-- Capacities of the actual structural recursion in `reduce`: leaves, internal rows, and
    cross-half comparisons. A failing left child, digit or order reduces this work, never
    increases it. Considering an entire left × right per merge accounts for short-circuiting. -/
def treeCapacity : Nat → Nat × Nat × Nat
  | 0 => (1, 0, 0)
  | r + 1 =>
    let (leaves, rows, pairs) := treeCapacity r
    (2 * leaves, 2 * rows + 1, 2 * pairs + leaves * leaves)

theorem treeCapacity_closed (r : Nat) :
    (treeCapacity r).1 = 2 ^ r ∧
      (treeCapacity r).2.1 + 1 = 2 ^ r ∧
      2 * (treeCapacity r).2.2 + 2 ^ r = (2 ^ r) * (2 ^ r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rcases h : treeCapacity r with ⟨leaves, rows, pairs⟩
    rw [h] at ih
    change leaves = 2 ^ r ∧ rows + 1 = 2 ^ r ∧ 2 * pairs + 2 ^ r = (2 ^ r) * (2 ^ r) at ih
    simp only [treeCapacity, h, Nat.pow_succ]
    obtain ⟨hLeaves, hRows, hPairs⟩ := ih
    refine ⟨by omega, by omega, ?_⟩
    rw [hLeaves]
    nlinarith only [hPairs]

/-- At each profile the operational capacities give the advertised conservative work budget.
    Codec fields consume the exact bit count; a merge XORs at most `n` bits and orders once. -/
theorem Profile.bounds_exact (p : Profile) :
    p.bounds.decodedIndices = (treeCapacity p.params.k).1 ∧
    p.bounds.decodedBits = 8 * p.solutionBytes ∧
    p.bounds.leafHashes = (treeCapacity p.params.k).1 ∧
    p.bounds.compressions = 2 * (treeCapacity p.params.k).1 ∧
    p.bounds.xorBits = (treeCapacity p.params.k).2.1 * p.params.n ∧
    p.bounds.duplicateComparisons = (treeCapacity p.params.k).2.2 ∧
    p.bounds.orderComparisons = (treeCapacity p.params.k).2.1 := by
  cases p <;> decide

theorem verify_adequate_budget (p : Profile) {b b' : Nat} (h : p.count ≤ b) (h' : p.count ≤ b')
    (header solution : ByteArray) : verifyProfile p b header solution = verifyProfile p b' header solution := by
  simp [verifyProfile, Nat.not_lt_of_ge h, Nat.not_lt_of_ge h']

theorem verify_insufficient_budget (p : Profile) {b : Nat} (h : b < p.count)
    (header solution : ByteArray) : verifyProfile p b header solution = .error .budget := by
  simp [verifyProfile, h]

theorem merge_spec (H : HashFn) (p : Spec.Params) (S : List Byte) (r : Nat)
    (L R : List Nat) (root : Bits) :
    merge p.digitBits r L R (blockXor H p S L) (blockXor H p S R) = some root ↔
      Mergeable H p S r L R ∧ root = xor (blockXor H p S L) (blockXor H p S R) := by
  unfold merge Mergeable
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.contains_eq_mem]
  split <;> simp_all [not_exists, not_and, and_assoc, eq_comm]

/-- The row represents the original ordered interval exactly, satisfies every merge below it,
    and contains the full XOR. Its established prefix is obtained from the upstream tree theorem. -/
theorem reduce_spec (H : HashFn) (p : Spec.Params) (S : List Byte) (r : Nat)
    (is : List Nat) (len : is.length = 2 ^ r) (root : Bits) :
    reduce p.digitBits (X0 H p S) r is = some root ↔
      Good H p S r is ∧ root = blockXor H p S is := by
  induction r generalizing is root with
  | zero =>
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp len
    simp [reduce, Good, blockXor_singleton, eq_comm]
  | succ r ih =>
    have left := length_take_half len
    have right := length_drop_half len
    rw [reduce, Good, blockXor_split H p S is (2 ^ r)]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ih _ left, ih _ right]
    constructor
    · rintro ⟨x, ⟨hL, rfl⟩, y, ⟨hR, rfl⟩, rest⟩
      have check := (merge_spec H p S r _ _ _).mp rest
      exact ⟨⟨hL, hR, check.1⟩, check.2⟩
    · rintro ⟨⟨hL, hR, good⟩, rfl⟩
      exact ⟨_, ⟨hL, rfl⟩, _, ⟨hR, rfl⟩, (merge_spec H p S r _ _ _).mpr ⟨good, rfl⟩⟩

private theorem any_true {α : Type} (f : α → Bool) (x : Option α) :
    x.any f = true ↔ ∃ z, x = some z ∧ f z = true := by
  cases x <;> simp

theorem verifyProfile_iff (p : Profile) (budget : Nat) (header solution : ByteArray)
    (adequate : p.count ≤ budget) : verifyProfile p budget header solution = .ok true ↔ Valid p header solution := by
  let B := bitsOfBytes (bytes solution)
  let is := chunks p.indexWidth p.count B
  have hlen : is.length = 2 ^ p.params.k := chunks_length _ _ _
  have hbound : ∀ j ∈ is, j < p.params.N := chunks_index _ _ _
  have hblen : B.length = 8 * solution.size := by simp [B, length_bitsOfBytes]
  have hcanonical := chunks_encodes p.params p.count (bytes solution)
  have htree := good_iff_validSolution modelHash p.params (bytes header) is hlen hbound
  unfold verifyProfile Valid
  simp only [Nat.not_lt_of_ge adequate, ↓reduceIte]
  by_cases hh : header.size = 140
  · simp only [hh, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    by_cases hs : solution.size = p.solutionBytes
    · simp only [hs, not_true_eq_false, ↓reduceIte, Except.ok.injEq, execHash_eq_model]
      change (reduce _ _ _ is).any _ = true ↔ _
      rw [any_true]
      simp only [reduce_spec _ _ _ _ _ hlen, rootZero, beq_iff_eq]
      have ht : (∃ x, (Good modelHash p.params (bytes header) p.params.k is ∧
          x = blockXor modelHash p.params (bytes header) is) ∧
          (List.drop (p.params.k * p.params.digitBits) x).take p.params.digitBits = zeros p.params.digitBits) ↔
          Good modelHash p.params (bytes header) p.params.k is ∧
            ((blockXor modelHash p.params (bytes header) is).drop (p.params.k * p.params.digitBits)).take
              p.params.digitBits = zeros p.params.digitBits := by
        constructor
        · rintro ⟨_, ⟨g, rfl⟩, zero⟩; exact ⟨g, zero⟩
        · rintro ⟨g, zero⟩; exact ⟨_, ⟨g, rfl⟩, zero⟩
      rw [ht, htree]
      constructor
      · intro v
        exact ⟨_, hcanonical (by change B.length = p.count * p.indexWidth; rw [hblen, hs, p.exact_bits]), v⟩
      · rintro ⟨indices, enc, valid⟩
        have read := (chunks_decodes p.params (bytes solution) indices enc).2
        rw [valid.length] at read
        have same : succIndices p.params is hbound = indices := by
          apply List.ext_getElem (by simp [succIndices, hlen, valid.length])
          intro j hj hi
          apply Subtype.ext
          have hp := indices[j].property.1
          simp only [succIndices, List.getElem_pmap]
          change is[j]'(by simpa [succIndices] using hj) + 1 = _
          have he : is = indices.map (fun x => x.val - 1) := read
          simp only [he, List.getElem_map]
          omega
        rwa [same]
    · rw [ite_eq_left hs]
      simp only [Except.ok.injEq, Bool.false_eq_true, false_iff]
      rintro ⟨indices, enc, valid⟩
      have full := (chunks_decodes p.params (bytes solution) indices enc).1
      change B.length = indices.length * p.indexWidth at full
      rw [hblen, valid.length, ← show p.count = 2 ^ p.params.k from rfl, ← p.exact_bits] at full
      omega
  · simp [hh]

end Zcash.Primitives.Equihash
