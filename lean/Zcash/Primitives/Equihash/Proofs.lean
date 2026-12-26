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

/-! ### Counted refinement

The proof-only interpreter charges the operations named by `WorkBound`. Erasure is proved
against the executable equations, including the two `Option` exits and short-circuiting of
the order and disjointness checks. These are algorithmic counts, not a time model. -/
namespace Counted

def zero : WorkBound := ⟨0, 0, 0, 0, 0, 0, 0⟩

def add (a b : WorkBound) : WorkBound :=
  ⟨a.decodedIndices + b.decodedIndices, a.decodedBits + b.decodedBits,
   a.leafHashes + b.leafHashes, a.compressions + b.compressions, a.xorBits + b.xorBits,
   a.duplicateComparisons + b.duplicateComparisons, a.orderComparisons + b.orderComparisons⟩

def Within (a b : WorkBound) : Prop :=
  a.decodedIndices ≤ b.decodedIndices ∧ a.decodedBits ≤ b.decodedBits ∧
  a.leafHashes ≤ b.leafHashes ∧ a.compressions ≤ b.compressions ∧ a.xorBits ≤ b.xorBits ∧
  a.duplicateComparisons ≤ b.duplicateComparisons ∧ a.orderComparisons ≤ b.orderComparisons

private theorem Within.plus {a b c d : WorkBound} (h : Within a c) (k : Within b d) :
    Within (add a b) (add c d) := by
  unfold Within at *
  simp only [add]
  omega

private theorem Within.more {a b : WorkBound} (h : Within a b) (c : WorkBound) :
    Within a (add b c) := by
  unfold Within at *
  simp only [add]
  omega

def decode (w : Nat) : Nat → Bits → List Nat × WorkBound
  | 0, _ => ([], zero)
  | m + 1, bits =>
    let field := bits.take w
    let tail := decode w m (bits.drop w)
    (bitsVal field :: tail.1, add ⟨1, field.length, 0, 0, 0, 0, 0⟩ tail.2)

theorem decode_eq (w m : Nat) (bits : Bits) (len : bits.length = m * w) :
    decode w m bits = (chunks w m bits, ⟨m, m * w, 0, 0, 0, 0, 0⟩) := by
  induction m generalizing bits with
  | zero => simp [decode, zero, chunks]
  | succ m ih =>
    have head : (bits.take w).length = w := by simp [len, Nat.succ_mul]
    have tail : (bits.drop w).length = m * w := by simp [len, Nat.succ_mul]
    rw [decode, ih _ tail, chunks]
    simp [add, head, Nat.succ_mul, Nat.add_comm]

/-- Count the actual comparisons up to the first match, not a traversal of every pair. -/
def contains (j : Nat) : List Nat → Bool × Nat
  | [] => (false, 0)
  | i :: rest =>
    if j == i then (true, 1)
    else let tail := contains j rest; (tail.1, 1 + tail.2)

private theorem contains_eq (j : Nat) (xs : List Nat) :
    (contains j xs).1 = xs.contains j ∧ (contains j xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [contains]
  | cons i rest ih =>
    rw [contains, List.contains_cons]
    split <;> simp_all
    omega

def disjoint : List Nat → List Nat → Bool × Nat
  | [], _ => (true, 0)
  | j :: rest, right =>
    let first := contains j right
    if first.1 then (false, first.2)
    else let tail := disjoint rest right; (tail.1, first.2 + tail.2)

theorem disjoint_eq (left right : List Nat) :
    (disjoint left right).1 = left.all (fun j => !(right.contains j)) ∧
    (disjoint left right).2 ≤ left.length * right.length := by
  induction left with
  | nil => simp [disjoint]
  | cons j rest ih =>
    obtain ⟨value, bound⟩ := contains_eq j right
    simp only [disjoint, List.all_cons, ← value, List.length_cons, Nat.succ_mul]
    split <;> simp_all <;> omega

def mergeRow (digit r : Nat) (left right : List Nat) (x y : Bits) : Option Bits × WorkBound :=
  if (x.drop (r * digit)).take digit == (y.drop (r * digit)).take digit then
    if left.headD 0 ≤ right.headD 0 then
      let check := disjoint left right
      if check.1 then
        let z := xor x y
        (some z, ⟨0, 0, 0, 0, z.length, check.2, 1⟩)
      else (none, ⟨0, 0, 0, 0, 0, check.2, 1⟩)
    else (none, ⟨0, 0, 0, 0, 0, 0, 1⟩)
  else (none, zero)

def rowCap (n r : Nat) : WorkBound := ⟨0, 0, 0, 0, n, 2 ^ r * 2 ^ r, 1⟩

theorem mergeRow_eq (digit n r : Nat) (left right : List Nat) (x y : Bits)
    (hl : left.length = 2 ^ r) (hr : right.length = 2 ^ r) (hx : x.length = n) :
    (mergeRow digit r left right x y).1 = merge digit r left right x y ∧
    Within (mergeRow digit r left right x y).2 (rowCap n r) := by
  obtain ⟨value, bound⟩ := disjoint_eq left right
  rw [hl, hr] at bound
  simp only [mergeRow, merge, ← value, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all [Within, rowCap, zero, Spec.xor]
  omega

def treeCap (n r : Nat) : WorkBound :=
  let (leaves, rows, pairs) := treeCapacity r
  ⟨0, 0, leaves, 2 * leaves, rows * n, pairs, rows⟩

private theorem treeCap_succ (n r : Nat) :
    treeCap n (r + 1) = add (add (treeCap n r) (treeCap n r)) (rowCap n r) := by
  have leaves := (treeCapacity_closed r).1
  simp only [treeCap, treeCapacity, add, rowCap, leaves, Nat.add_mul, Nat.one_mul,
    Nat.two_mul, Nat.add_zero]

/-- The measured leaf invokes `X0` once and charges the number of BLAKE blocks at its actual
    input extent. Failed subtrees do not visit the skipped sibling or charge its parent merge. -/
def tree (p : Spec.Params) (S : List Byte) : Nat → List Nat → Option Bits × WorkBound
  | 0, [j] =>
    let g : Fin (2 ^ 32) := ⟨j / p.m % 2 ^ 32, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (some (X0 execHash p S j),
      ⟨0, 0, 1, Blake2b.Spec.blockCount (S ++ powcount g).length, 0, 0, 0⟩)
  | 0, _ => (none, zero)
  | r + 1, indices =>
    let left := indices.take (2 ^ r)
    let right := indices.drop (2 ^ r)
    let a := tree p S r left
    match a.1 with
    | none => (none, a.2)
    | some x =>
      let b := tree p S r right
      match b.1 with
      | none => (none, add a.2 b.2)
      | some y =>
        let z := mergeRow p.digitBits r left right x y
        (z.1, add (add a.2 b.2) z.2)

theorem tree_eq (p : Spec.Params) (S : List Byte) (hs : S.length = 140) (r : Nat)
    (indices : List Nat) (len : indices.length = 2 ^ r) :
    (tree p S r indices).1 = reduce p.digitBits (X0 execHash p S) r indices ∧
    Within (tree p S r indices).2 (treeCap p.n r) := by
  induction r generalizing indices with
  | zero =>
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp len
    simp only [tree, reduce, (hash_extent S hs _).2]
    simp [Within, treeCap, treeCapacity]
  | succ r ih =>
    have hl := length_take_half len
    have hr := length_drop_half len
    obtain ⟨vl, cl⟩ := ih _ hl
    obtain ⟨vr, cr⟩ := ih _ hr
    rw [tree, reduce, treeCap_succ]
    simp only [Option.bind_eq_bind, ← vl, ← vr]
    cases lx : (tree p S r (indices.take (2 ^ r))).1 with
    | none => exact ⟨rfl, (cl.more _).more _⟩
    | some x =>
      cases ry : (tree p S r (indices.drop (2 ^ r))).1 with
      | none => exact ⟨rfl, (cl.plus cr).more _⟩
      | some y =>
        rw [vl] at lx
        have hx := ((reduce_spec execHash p S r _ hl x).mp lx).2
        have width : x.length = p.n := hx ▸ length_blockXor execHash p S _
        obtain ⟨result, cost⟩ := mergeRow_eq p.digitBits p.n r _ _ x y hl hr width
        exact ⟨result, (cl.plus cr).plus cost⟩

def profile (p : Profile) (budget : Nat) (header solution : ByteArray) :
    Except Refusal Bool × WorkBound :=
  if budget < p.count then (.error .budget, zero)
  else if header.size ≠ 140 then (.error .fixedHeaderLength, zero)
  else if solution.size ≠ p.solutionBytes then (.ok false, zero)
  else
    let fields := decode p.indexWidth p.count (bitsOfBytes (bytes solution))
    let result := tree p.params (bytes header) p.params.k fields.1
    (.ok (result.1.any (rootZero p.params.digitBits p.params.k)), add fields.2 result.2)

theorem profile_eq (p : Profile) (budget : Nat) (header solution : ByteArray) :
    (profile p budget header solution).1 = verifyProfile p budget header solution ∧
    Within (profile p budget header solution).2 p.bounds := by
  unfold profile verifyProfile
  split_ifs with hb hh hs
  · simp [Within, zero]
  · simp [Within, zero]
  · simp [Within, zero]
  · have length : (bitsOfBytes (bytes solution)).length = p.count * p.indexWidth := by
      rw [length_bitsOfBytes, bytes_length, not_ne_iff.mp hs, p.exact_bits]
    have hS : (bytes header).length = 140 := by rw [bytes_length, not_ne_iff.mp hh]
    have len : (chunks p.indexWidth p.count (bitsOfBytes (bytes solution))).length =
        2 ^ p.params.k := chunks_length _ _ _
    obtain ⟨result, cost⟩ := tree_eq p.params _ hS _ _ len
    simp only [decode_eq _ _ _ length, result, true_and]
    have cap : add ⟨p.count, p.count * p.indexWidth, 0, 0, 0, 0, 0⟩
        (treeCap p.params.n p.params.k) = p.bounds := by
      cases p <;> rfl
    rw [← cap]
    exact Within.plus (by simp [Within]) cost

def run (n k budget : Nat) (header solution : ByteArray) : Except Refusal Bool × WorkBound :=
  match Profile.select n k with
  | none => (.error .unsupportedProfile, zero)
  | some p => profile p budget header solution

/-- All input sizes and budgets, including unsupported parameters and all early exits.
    For supported inputs the measured computation erases to the public API and consumes
    at most the advertised work; unsupported shapes charge no work. -/
theorem verify_work (n k budget : Nat) (header solution : ByteArray) :
    (run n k budget header solution).1 = verify n k budget header solution ∧
    Within (run n k budget header solution).2
      ((Profile.select n k).elim zero Profile.bounds) := by
  unfold run verify
  cases Profile.select n k with
  | none => simp [Within, Option.elim]
  | some p => exact profile_eq p budget header solution

end Counted

end Zcash.Primitives.Equihash
