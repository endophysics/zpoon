module

public import Zcash.Pools.Sapling.Circuit.WitnessFillPorts
public import Zcash.Pools.Sapling.Circuit.HashRegions
public import Zcash.Pools.Sapling.Circuit.WitnessPatch

public section

namespace Zcash.Pools.Sapling.Circuit.WitnessPath

open R1CS Statement Statement.Jubjub GadgetRows WitnessPatch HashRegions
open Zcash.Primitives.Pedersen

private def start (n : Nat) : Nat := 32613 + 1381 * n

private theorem merkle_width (j : Fin 32) : (merkleSite j).width = 516 := by
  simp [Site.width, merkleSite, merkleWires]

private theorem port_get (j : Fin 32) (k : Nat) (hk : k < 516) :
    (merkleSite j).port k = (merkleSite j).literals[k]'(by
      simpa only [Site.literals, List.length_append, List.length_map, NoteTree.leBits_length,
        ← show (merkleSite j).width = 6 + (merkleSite j).wires.length from rfl, merkle_width]
        using hk) := by
  simp only [Site.port, ← Array.getElem?_toList]
  rw [List.getElem?_eq_getElem]
  rfl

private theorem port_constant (j : Fin 32) (k : Nat) (hk : k < 6) :
    ∃ b, (merkleSite j).port k = Selector.constant b := by
  rw [port_get j k (by omega)]
  unfold Site.literals
  rw [List.getElem_append_left (by simpa [NoteTree.leBits_length] using hk), List.getElem_map]
  exact ⟨_, rfl⟩

private theorem port_wire (j : Fin 32) (k : Nat) (hl : 6 ≤ k) (hk : k < 516) :
    ∃ v, (merkleSite j).port k = Selector.wire v := by
  rw [port_get j k hk]
  unfold Site.literals
  rw [List.getElem_append_right (by simpa [NoteTree.leBits_length] using hl), List.getElem_map]
  exact ⟨_, rfl⟩

private theorem window_next (j : Fin 32) (i aux : Nat) (base : Affine) (hi : i < 172) :
    (SignedWindows.windowAt base (merkleSite j).port i aux).next = aux + (if i < 2 then 1 else 2) := by
  by_cases h : i < 2
  · obtain ⟨a, ha⟩ := port_constant j (3 * i) (by omega)
    obtain ⟨b, hb⟩ := port_constant j (3 * i + 1) (by omega)
    cases a <;> cases b <;>
      simp [SignedWindows.windowAt, SignedWindows.lookup, ha, hb, lookupAnd, h]
  · obtain ⟨a, ha⟩ := port_wire j (3 * i) (by omega) (by omega)
    obtain ⟨b, hb⟩ := port_wire j (3 * i + 1) (by omega) (by omega)
    simp [SignedWindows.windowAt, SignedWindows.lookup, ha, hb, lookupAnd, h]

private theorem tail_next (j : Fin 32) (n i aux : Nat) (base : Affine)
    (acc : SignedWindows.PointLC) (hl : 2 ≤ i) (hi : i + n ≤ 172) :
    (SignedWindows.compileTail (merkleSite j).port n base i aux acc).next = aux + 5 * n + 2 := by
  induction n generalizing i aux base acc with
  | zero => rfl
  | succ n ih =>
    simp only [SignedWindows.compileTail]
    rw [ih _ _ _ _ (by omega) (by omega), window_next j i aux base (by omega), ite_eq_right (by omega)]
    omega

private theorem segment_zero_next (j : Fin 32) (aux : Nat) :
    (compileSegment 516 (merkleSite j).port 0 aux).next = aux + 312 := by
  simp only [compileSegment, SignedWindows.compile, show segmentLength 516 0 - 1 = 62 by decide,
    Nat.mul_zero, Nat.zero_add]
  conv_lhs => unfold SignedWindows.compileTail
  rw [tail_next _ _ _ _ _ _ (by decide) (by decide),
    window_next _ _ _ _ (by decide), window_next _ _ _ _ (by decide)]
  rfl

private theorem segment_next (j : Fin 32) (i aux : Nat) (hl : 2 ≤ 63 * i)
    (hi : 63 * i + segmentLength 516 i ≤ 172) (hp : 0 < segmentLength 516 i) :
    (compileSegment 516 (merkleSite j).port i aux).next = aux + 5 * segmentLength 516 i - 1 := by
  simp only [compileSegment, SignedWindows.compile]
  rw [tail_next _ _ _ _ _ _ (by omega) (by omega), window_next _ _ _ _ (by omega), ite_eq_right (by omega)]
  omega

/-- The selected hash allocates 867 slots: 312, 314 and 229 in the three
    segments, and two six-wire Edwards accumulator updates. -/
theorem merkle_nextAux (j : Fin 32) : (merkleSite j).compiled.next = 33994 + 1381 * j.val := by
  simp only [Site.compiled, merkle_width, show segmentCount 516 - 1 = 2 by decide, compile, appendSegment]
  rw [segment_next j 2 _ (by decide) (by decide) (by decide),
    segment_next j 1 _ (by decide) (by decide) (by decide), segment_zero_next]
  simp only [merkleSite, show segmentLength 516 1 = 63 by decide, show segmentLength 516 2 = 46 by decide]
  omega

theorem merkle_size (j : Fin 32) : (merkleSite j).compiled.next - (merkleSite j).firstAux = 867 := by
  rw [merkle_nextAux]
  simp only [merkleSite]
  omega

private theorem span_index {first width : Nat} {v : Var}
    (hv : v ∈ (auxSpan first width).toList) : ∃ i : Fin width, v = .aux (first + i.val) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact ⟨⟨i, by simpa only [Vector.length_toList] using hi⟩, by
    simp only [Vector.getElem_toList, auxSpan, Vector.getElem_ofFn]⟩

/-- The two non-strict hash input words are entirely inside this layer's
    prefix, not merely somewhere below the hash allocation. -/
theorem merkle_preimage_prefix (j : Fin 32) {v : Var} (hv : v ∈ (merkleSite j).wires) :
    ∃ i : Fin 514, v = .aux (32613 + 1381 * j.val + i.val) := by
  simp only [merkleSite, merkleWires, Fin.getElem_fin, spendLayout, Vector.getElem_ofFn] at hv
  rcases List.mem_append.mp hv with hl | hr
  · obtain ⟨i, rfl⟩ := span_index hl
    exact ⟨⟨4 + i.val, by have := i.isLt; omega⟩, by congr 1; dsimp only; omega⟩
  · obtain ⟨i, rfl⟩ := span_index hr
    exact ⟨⟨259 + i.val, by have := i.isLt; omega⟩, by congr 1; dsimp only; omega⟩

theorem merkle_preimage_before (j : Fin 32) {v : Var} (hv : v ∈ (merkleSite j).wires) :
    Before (merkleSite j).firstAux v := by
  obtain ⟨i, rfl⟩ := merkle_preimage_prefix j hv
  have := i.isLt
  simp only [merkleSite, before_aux]
  omega

private theorem pack_before {n : Nat} (xs : List Var) (c : Fr) (h : ∀ v ∈ xs, Before n v) :
    ∀ t ∈ packLC xs c, Before n t.var := by
  induction xs generalizing c with
  | nil => simp [packLC]
  | cons x xs ih =>
    intro t ht
    simp only [packLC, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h x (List.mem_cons_self ..)
    · exact ih (c * 2) (fun v hv => h v (List.mem_cons_of_mem _ hv)) t ht

private theorem bool_before {n : Nat} {v : Var} (h : Before n v) : RowBefore n (boolean v) := by
  simp [RowBefore, boolean, wire, term, h]

private theorem unpack_before {n : Nat} {v : Var} {xs : List Var}
    (hx : Before n v) (hs : ∀ w ∈ xs, Before n w) : RowBefore n (unpack v xs) := by
  refine ⟨by simp [unpack], by simp [unpack], ?_⟩
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact pack_before xs 1 hs t ht
  · obtain rfl := List.mem_singleton.mp ht
    exact hx

private theorem path_position_eq (j : Fin 32) :
    (System.pathWires j).position = .aux (start j.val) := by
  simp only [System.pathWires, spendLayout, Fin.getElem_fin, Vector.getElem_ofFn, start]

private theorem path_position_before (j : Fin 32) :
    Before (merkleSite j).firstAux (System.pathWires j).position := by
  rw [path_position_eq]
  simp only [merkleSite, start, before_aux]
  omega

theorem prefix_rowsBefore (j : Fin 32) :
    RowsBefore (merkleSite j).firstAux (System.pathPrefix j).rows := by
  let w := System.pathWires j
  let n := (merkleSite j).firstAux
  have pos : Before n w.position := path_position_before j
  have ct : Before n w.current := by
    simp only [w, n, System.pathWires, merkleSite, before_aux]
    omega
  have sb : Before n w.sibling := by
    simp only [w, n, System.pathWires, merkleSite, before_aux]
    omega
  have x : Before n w.outputs.x := by
    simp only [w, n, System.pathWires, merkleSite, before_aux]
    omega
  have y : Before n w.outputs.y := by
    simp only [w, n, System.pathWires, merkleSite, before_aux]
    omega
  have left (v : Var) (hv : v ∈ w.leftBits) : Before n v :=
    merkle_preimage_before j (List.mem_append_left _ hv)
  have right (v : Var) (hv : v ∈ w.rightBits) : Before n v :=
    merkle_preimage_before j (List.mem_append_right _ hv)
  have bs (xs : List Var) (h : ∀ v ∈ xs, Before n v) : RowsBefore n (xs.map boolean) := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact bool_before (h v hv)
  change RowsBefore n w.rows
  simp only [System.PathWires.rows, rowsBefore_cons, rowsBefore_append, reverse, rowsBefore_nil, and_true]
  exact ⟨bool_before pos, ⟨⟨⟨⟨by simp [RowBefore, wire, term, ct, sb, pos, x],
    by simp [RowBefore, wire, term, ct, sb, pos, y]⟩, bs _ left⟩,
    unpack_before x left⟩, bs _ right⟩, unpack_before y right⟩

/-- The only external contract is a forward producer for the actual hash
    fragments, on assignments to their Boolean input ports. -/
structure HashProducer (hashValues : Site → (Var → Fr) → Array Fr) : Prop where
  size : ∀ j σ, (hashValues (merkleSite j) σ).size =
    (merkleSite j).compiled.next - (merkleSite j).firstAux
  rowsBefore : ∀ j, RowsBefore (merkleSite j).compiled.next (merkleSite j).fragment.rows
  holds : ∀ j σ, σ (.primary 0) = 1 →
    (∀ v ∈ (merkleSite j).wires, bit (readBit (σ v)) = σ v) →
    let τ := overlay σ (merkleSite j).firstAux (hashValues (merkleSite j) σ)
    Holds τ (merkleSite j).fragment.rows ∧
      Reads τ (merkleSite j).out (pointSpec (merkleMessage j σ) Protocol.segmentMeaning)

private theorem digits_length (n width : Nat) : (binaryDigits n width).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [binaryDigits, ih]

private theorem digits_get (n width i : Nat) (hi : i < width) :
    (binaryDigits n width)[i]'(by simpa only [digits_length] using hi) = ((n / 2^i) % 2 == 1) := by
  induction width generalizing n i with
  | zero => omega
  | succ width ih =>
    cases i with
    | zero => simp [binaryDigits]
    | succ i =>
      change (binaryDigits (n / 2) width)[i]'(by simpa only [digits_length] using Nat.lt_of_succ_lt_succ hi) = _
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, pow_succ']

private def direction (w : SpendWitness) (j : Fin 32) : Bool :=
  (w.path.position.toNat / 2 ^ j.val) % 2 == 1

private def siblingAt (w : SpendWitness) (j : Fin 32) : MerkleBits :=
  w.path.siblings[j.val]'(w.path.depth.symm ▸ j.isLt)

private def leftWord (right : Bool) (current sibling : MerkleBits) : MerkleBits :=
  if right then sibling else current

private def rightWord (right : Bool) (current sibling : MerkleBits) : MerkleBits :=
  if right then current else sibling

private def prefixValues (right : Bool) (current sibling : MerkleBits) : Array Fr :=
  let l := leftWord right current sibling
  let r := rightWord right current sibling
  #[bit right, (sibling.val : Fr), (l.val : Fr), (r.val : Fr)] ++
    ((binaryDigits l.val 255).map bit).toArray ++ ((binaryDigits r.val 255).map bit).toArray

@[simp] private theorem prefix_size (right : Bool) (current sibling : MerkleBits) :
    (prefixValues right current sibling).size = 514 := by simp [prefixValues, digits_length]

private def scan (hashValues : Site → (Var → Fr) → Array Fr) (σ : Var → Fr)
    (w : SpendWitness) (currents : WitnessFill.Currents) : (n : Nat) → n ≤ 32 → Array Fr
  | 0, _ => #[]
  | n+1, bound =>
    let j : Fin 32 := ⟨n, by omega⟩
    let xs := scan hashValues σ w currents n (by omega)
    let p := prefixValues (direction w j) currents[j.val] (siblingAt w j)
    let h := hashValues (merkleSite j) (overlay (overlay σ 32613 xs) (start n) p)
    xs ++ p ++ h

/-- Fill only the path advice, from 32613 through 76804 inclusive. The
    incoming commitment and the subsequent anchor/root constraint stay
    outside this patch. -/
def values (hashValues : Site → (Var → Fr) → Array Fr) (σ : Var → Fr)
    (w : SpendWitness) (currents : WitnessFill.Currents) : Array Fr :=
  scan hashValues σ w currents 32 (by decide)

private theorem scan_size (hashValues : Site → (Var → Fr) → Array Fr) (σ : Var → Fr)
    (w : SpendWitness) (currents : WitnessFill.Currents) (hHash : HashProducer hashValues)
    (n : Nat) (bound : n ≤ 32) : (scan hashValues σ w currents n bound).size = 1381 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [scan, Array.size_append, prefix_size, hHash.size, merkle_size, ih (by omega)]
    omega

theorem values_size (hashValues : Site → (Var → Fr) → Array Fr) (σ : Var → Fr)
    (w : SpendWitness) (currents : WitnessFill.Currents) (hHash : HashProducer hashValues) :
    (values hashValues σ w currents).size = 44192 :=
  scan_size hashValues σ w currents hHash 32 (by decide)

private theorem span_map (σ : Var → Fr) (first width : Nat) (ys : List Fr) (hs : ys.length = width)
    (h : ∀ i (hi : i < width), σ (.aux (first + i)) = ys[i]'(hs.symm ▸ hi)) :
    (auxSpan first width).toList.map σ = ys := by
  apply List.ext_getElem (by simp [hs])
  intro i hi hy
  simpa only [List.getElem_map, Vector.getElem_toList, auxSpan, Vector.getElem_ofFn] using
    h i (by simpa using hi)

private theorem read_digits (σ : Var → Fr) (ws : Vector Var 255) (word : MerkleBits)
    (h : ws.toList.map σ = (binaryDigits word.val 255).map bit) :
    (readWord σ ws).toFin = word := by
  apply Fin.ext
  change (readWord σ ws).toNat = word.val
  rw [readWord_toNat, ← List.map_map (f := σ), h, List.map_map]
  simp [Function.comp_def, readBit_bit, binaryDigits_value, Nat.mod_eq_of_lt word.isLt]

private structure PrefixRead (σ : Var → Fr) (j : Fin 32) (right : Bool) (current sibling : MerkleBits) : Prop where
  pos : σ (System.pathWires j).position = bit right
  sib : σ (System.pathWires j).sibling = (sibling.val : Fr)
  x : σ (System.pathWires j).outputs.x = ((leftWord right current sibling).val : Fr)
  y : σ (System.pathWires j).outputs.y = ((rightWord right current sibling).val : Fr)
  left : (System.pathWires j).leftBits.map σ = (binaryDigits (leftWord right current sibling).val 255).map bit
  right : (System.pathWires j).rightBits.map σ = (binaryDigits (rightWord right current sibling).val 255).map bit

private theorem prefix_read (σ : Var → Fr) (j : Fin 32) (right : Bool) (current sibling : MerkleBits) :
    PrefixRead (overlay σ (start j.val) (prefixValues right current sibling)) j right current sibling := by
  let l := leftWord right current sibling
  let r := rightWord right current sibling
  let a : Array Fr := #[bit right, (sibling.val : Fr), (l.val : Fr), (r.val : Fr)]
  let b := ((binaryDigits l.val 255).map bit).toArray
  let c := ((binaryDigits r.val 255).map bit).toArray
  have ha : a.size = 4 := rfl
  have hb : b.size = 255 := by simp [b, digits_length]
  have hc : c.size = 255 := by simp [c, digits_length]
  have alloc (i : Nat) (hi : i < 514) :
      overlay σ (start j.val) (prefixValues right current sibling) (.aux (start j.val + i)) =
        (a ++ b ++ c)[i]'(by simp [ha, hb, hc]; omega) := by
    rw [overlay_aux_inside _ _ _ (by omega) (by rw [prefix_size]; omega)]
    simp only [Nat.add_sub_cancel_left]
    rfl
  have eL : 32617 + 1381 * j.val = start j.val + 4 := by simp [start]; omega
  have eR : 32872 + 1381 * j.val = start j.val + 259 := by simp [start]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := alloc 0 (by decide)
    simp only [Nat.add_zero] at h
    rw [path_position_eq j, h, Array.getElem_append_left (by simp [ha, hb]),
      Array.getElem_append_left (by simp [ha])]
    rfl
  · change overlay σ (start j.val) (prefixValues right current sibling) (.aux (start j.val + 1)) = _
    rw [alloc 1 (by decide), Array.getElem_append_left (by simp [ha, hb]), Array.getElem_append_left (by simp [ha])]
    rfl
  · change overlay σ (start j.val) (prefixValues right current sibling) (.aux (start j.val + 2)) = _
    rw [alloc 2 (by decide), Array.getElem_append_left (by simp [ha, hb]), Array.getElem_append_left (by simp [ha])]
    rfl
  · change overlay σ (start j.val) (prefixValues right current sibling) (.aux (start j.val + 3)) = _
    rw [alloc 3 (by decide), Array.getElem_append_left (by simp [ha, hb]), Array.getElem_append_left (by simp [ha])]
    rfl
  · simp only [System.pathWires, spendLayout, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [eL]
    apply span_map _ _ _ _ (by simp [digits_length])
    intro i hi
    rw [Nat.add_assoc, alloc _ (by omega), Array.getElem_append_left (by simp only [Array.size_append, ha, hb]; omega),
      Array.getElem_append_right (by rw [ha]; omega)]
    simp only [ha, Nat.add_sub_cancel_left, b, List.getElem_toArray, l]
  · simp only [System.pathWires, spendLayout, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [eR]
    apply span_map _ _ _ _ (by simp [digits_length])
    intro i hi
    rw [Nat.add_assoc, alloc _ (by omega), Array.getElem_append_right (by simp only [Array.size_append, ha, hb]; omega)]
    simp only [Array.size_append, ha, hb, Nat.add_sub_cancel_left, c, List.getElem_toArray, r]

private structure Level (σ : Var → Fr) (w : SpendWitness) (currents : WitnessFill.Currents) (j : Fin 32) : Prop where
  prefixRows : Holds σ (System.pathPrefix j).rows
  hashRows : Holds σ (merkleSite j).fragment.rows
  pos : σ (System.pathWires j).position = bit (direction w j)
  left : (readWord σ spendLayout.merkle[j.val].left).toFin = leftWord (direction w j) currents[j.val] (siblingAt w j)
  right : (readWord σ spendLayout.merkle[j.val].right).toFin = rightWord (direction w j) currents[j.val] (siblingAt w j)

private theorem readWord_congr {σ τ : Var → Fr} {width : Nat} (ws : Vector Var width)
    (h : ∀ v ∈ ws.toList, τ v = σ v) : readWord τ ws = readWord σ ws := by
  unfold readWord
  congr 2
  exact List.map_congr_left (fun v hv => congrArg readBit (h v hv))

private theorem preserve_word (σ : Var → Fr) (n : Nat) (patch : Array Fr) {width : Nat}
    (ws : Vector Var width) (h : ∀ v ∈ ws.toList, Before n v) :
    readWord (overlay σ n patch) ws = readWord σ ws :=
  readWord_congr ws (fun v hv => overlay_before σ n patch (h v hv))

private theorem Level.overlay {hashValues : Site → (Var → Fr) → Array Fr}
    (hh : HashProducer hashValues) {σ : Var → Fr} {w : SpendWitness} {currents : WitnessFill.Currents}
    {j : Fin 32} (hle : (merkleSite j).compiled.next ≤ n) (patch : Array Fr)
    (h : Level σ w currents j) : Level (overlay σ n patch) w currents j := by
  have le : (merkleSite j).firstAux ≤ n := by
    have e := merkle_nextAux j
    simp only [merkleSite] at hle e ⊢
    omega
  refine ⟨(overlay_rows σ n patch (rowsBefore_mono le (prefix_rowsBefore j))).mpr h.prefixRows,
    (overlay_rows σ n patch (rowsBefore_mono hle (hh.rowsBefore j))).mpr h.hashRows, ?_, ?_, ?_⟩
  · rw [overlay_before σ n patch (before_mono le (path_position_before j)), h.pos]
  · rw [preserve_word σ n patch spendLayout.merkle[j.val].left (fun v hv => before_mono le
          (merkle_preimage_before j (List.mem_append_left _ hv))), h.left]
  · rw [preserve_word σ n patch spendLayout.merkle[j.val].right (fun v hv => before_mono le
          (merkle_preimage_before j (List.mem_append_right _ hv))), h.right]

private theorem drop_at {α : Type} (xs : List α) (n : Nat) (h : n < xs.length) :
    xs.drop n = xs[n] :: xs.drop (n + 1) := by
  induction xs generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simpa only [List.drop_succ_cons, List.getElem_cons_succ] using ih n (by simpa using h)

private theorem step (hashValues : Site → (Var → Fr) → Array Fr) (hHash : HashProducer hashValues)
    (σ : Var → Fr) (w : SpendWitness) (currents : WitnessFill.Currents) (j : Fin 32)
    (node root : BaseField) (hOne : σ (.primary 0) = 1)
    (hCurrent : σ (.aux (start j.val - 2)) = toField node)
    (hTrace : PathTrace (31 - j.val) (w.path.position.toNat / 2 ^ j.val) node
      (w.path.siblings.drop j.val) (currents.toList.drop j.val) root) :
    let p := prefixValues (direction w j) currents[j.val] (siblingAt w j)
    let pre := overlay σ (start j.val) p
    let τ := overlay pre (merkleSite j).firstAux (hashValues (merkleSite j) pre)
    Level τ w currents j ∧ ∃ next, τ (.aux (start (j.val + 1) - 2)) = toField next ∧
      PathTrace (31 - (j.val + 1)) (w.path.position.toNat / 2 ^ (j.val + 1)) next
        (w.path.siblings.drop (j.val + 1)) (currents.toList.drop (j.val + 1)) root := by
  dsimp only
  let right := direction w j
  let cur := currents[j.val]
  let sib := siblingAt w j
  let p := prefixValues right cur sib
  let pre := overlay σ (start j.val) p
  let h := hashValues (merkleSite j) pre
  let τ := overlay pre (merkleSite j).firstAux h
  let pos := w.path.position.toNat / 2 ^ j.val
  rw [drop_at w.path.siblings _ (w.path.depth.symm ▸ j.isLt),
    drop_at currents.toList _ (by simp), Vector.getElem_toList] at hTrace
  change baseOfNat cur.val = node ∧ _ at hTrace
  obtain ⟨node_eq, trace⟩ := hTrace
  obtain ⟨hp, hs, hx, hy, hl, hr⟩ := prefix_read σ j right cur sib
  have ct : pre (System.pathWires j).current = (cur.val : Fr) := by
    change overlay σ (start j.val) p (.aux (start j.val - 2)) = _
    rw [overlay_aux_below _ _ _ (by simp only [start]; omega), hCurrent, ← node_eq]
    change ((cur.val % jubjubQ : Nat) : Fr) = _
    exact ZMod.natCast_mod _ _
  have prefixRows : Holds pre (System.pathPrefix j).rows := by
    apply WitnessFill.path_prefix_complete pre hOne _ right cur sib hp ct hs
    · simpa [leftWord, apply_ite] using hx
    · simpa [rightWord, apply_ite] using hy
    · simpa [leftWord, apply_ite] using hl
    · simpa [rightWord, apply_ite] using hr
  have hb (v : Var) (hv : v ∈ (merkleSite j).wires) : bit (readBit (pre v)) = pre v := by
    have ofBits (ws : List Var) (bs : List Bool) (hw : ws.map pre = bs.map bit) (hv : v ∈ ws) :
        bit (readBit (pre v)) = pre v := by
      have hm : pre v ∈ ws.map pre := List.mem_map.mpr ⟨v, hv, rfl⟩
      rw [hw] at hm
      obtain ⟨b, _, e⟩ := List.mem_map.mp hm
      rw [← e, readBit_bit]
    change v ∈ (System.pathWires j).leftBits ++ (System.pathWires j).rightBits at hv
    exact (List.mem_append.mp hv).elim (ofBits _ _ hl) (ofBits _ _ hr)
  have l := read_digits pre spendLayout.merkle[j.val].left (leftWord right cur sib) hl
  have r := read_digits pre spendLayout.merkle[j.val].right (rightWord right cur sib) hr
  obtain ⟨hashRows, hashRead⟩ := hHash.holds j pre hOne hb
  change Level τ w currents j ∧ _
  refine ⟨⟨(overlay_rows pre _ h (prefix_rowsBefore j)).mpr prefixRows, hashRows, ?_, ?_, ?_⟩, ?_⟩
  · exact (overlay_before pre _ h (path_position_before j)).trans hp
  · change (readWord (overlay pre (merkleSite j).firstAux h) spendLayout.merkle[j.val].left).toFin = _
    rw [preserve_word pre _ h spendLayout.merkle[j.val].left
          (fun v hv => merkle_preimage_before j (List.mem_append_left _ hv)), l]
  · change (readWord (overlay pre (merkleSite j).firstAux h) spendLayout.merkle[j.val].right).toFin = _
    rw [preserve_word pre _ h spendLayout.merkle[j.val].right
          (fun v hv => merkle_preimage_before j (List.mem_append_right _ hv)), r]
  let next := pathCompression (31 - j.val) (leftWord right cur sib) (rightWord right cur sib)
  refine ⟨next, ?_, ?_⟩
  · have out : (merkleSite j).out.x = .aux (start (j.val + 1) - 2) := by
      change Var.aux (33992 + 1381 * j.val) = Var.aux _
      congr 1
      simp only [start]
      omega
    change Reads τ (merkleSite j).out (pointSpec (merkleMessage j pre) Protocol.segmentMeaning) at hashRead
    change τ (.aux (start (j.val + 1) - 2)) = toField next
    rw [← out, hashRead.1]
    simp only [merkleMessage, Fin.getElem_fin, l, r, next, pathCompression, toField_ofField, groupPedersen]
  · have dir : (if pos % 2 = 0 then pathCompression (31 - j.val) cur sib
        else pathCompression (31 - j.val) sib cur) = next := by
      by_cases hz : pos % 2 = 0
      · have hd : right = false := by change (pos % 2 == 1) = false; simp [hz]
        simp [next, leftWord, rightWord, hd, hz]
      · have ho : pos % 2 = 1 := by omega
        have hd : right = true := by change (pos % 2 == 1) = true; simp [ho]
        simp [next, leftWord, rightWord, hd, hz]
    change PathTrace (31 - j.val - 1) (pos / 2)
      (if pos % 2 = 0 then pathCompression (31 - j.val) cur sib else pathCompression (31 - j.val) sib cur)
      (w.path.siblings.drop (j.val + 1)) (currents.toList.drop (j.val + 1)) root at trace
    rw [dir, show 31 - j.val - 1 = 31 - (j.val + 1) by omega] at trace
    rwa [pow_succ, ← Nat.div_div_eq_div_mul]

private theorem scan_complete (hashValues : Site → (Var → Fr) → Array Fr) (σ : Var → Fr)
    (w : SpendWitness) (currents : WitnessFill.Currents) (root : BaseField) (hHash : HashProducer hashValues)
    (hOne : σ (.primary 0) = 1) (hOld : σ spendLayout.oldCommitment.x = toField w.oldCommitment.u)
    (hTrace : PathTrace 31 w.path.position.toNat w.oldCommitment.u w.path.siblings currents.toList root)
    (n : Nat) (bound : n ≤ 32) :
    let τ := overlay σ 32613 (scan hashValues σ w currents n bound)
    (∀ j : Fin 32, j.val < n → Level τ w currents j) ∧
      ∃ node, τ (.aux (start n - 2)) = toField node ∧
        PathTrace (31 - n) (w.path.position.toNat / 2^n) node
          (w.path.siblings.drop n) (currents.toList.drop n) root := by
  induction n with
  | zero =>
    simp only [scan, overlay_empty, Nat.not_lt_zero, false_implies, implies_true, true_and, pow_zero,
      Nat.div_one, Nat.sub_zero, List.drop_zero]
    exact ⟨w.oldCommitment.u, hOld, hTrace⟩
  | succ n ih =>
    let j : Fin 32 := ⟨n, by omega⟩
    let xs := scan hashValues σ w currents n (by omega)
    let σn := overlay σ 32613 xs
    let p := prefixValues (direction w j) currents[j.val] (siblingAt w j)
    let pre := overlay σn (start n) p
    let h := hashValues (merkleSite j) pre
    have e : 32613 + xs.size = start n := by rw [scan_size hashValues σ w currents hHash]; rfl
    have f : 32613 + (xs ++ p).size = (merkleSite j).firstAux := by
      rw [Array.size_append, prefix_size]
      change _ = 33127 + 1381 * n
      simp only [start] at e
      omega
    obtain ⟨old, node, hnode, trace⟩ := ih (by omega)
    obtain ⟨level, next⟩ := step hashValues hHash σn w currents j node root hOne hnode trace
    dsimp only [scan]
    have patch : overlay σ 32613 (xs ++ p ++ h) = overlay pre (merkleSite j).firstAux h := by
      rw [overlay_append, f, overlay_append σ 32613 xs p, e]
    change _ ∧ ∃ node, (overlay σ 32613 (xs ++ p ++ h)) (.aux (start (n + 1) - 2)) = toField node ∧ _
    change (∀ i : Fin 32, i.val < n + 1 → Level (overlay σ 32613 (xs ++ p ++ h)) w currents i) ∧ _
    rw [patch]
    refine ⟨?_, next⟩
    intro i hi
    by_cases eq : i = j
    · subst i
      exact level
    have lt : i.val < n := by
      have ne : i.val ≠ n := fun h => eq (Fin.ext h)
      omega
    have limit : (merkleSite i).compiled.next ≤ start n := by
      rw [merkle_nextAux]
      simp only [start]
      omega
    have hashLimit : (merkleSite i).compiled.next ≤ (merkleSite j).firstAux := by
      change (merkleSite i).compiled.next ≤ 33127 + 1381 * n
      simp only [start] at limit
      omega
    exact Level.overlay hHash hashLimit h (Level.overlay hHash limit p (old i lt))

/-- Exact projected path data and all selected prefix/hash rows, with the
    final private root still separate from the public anchor. -/
structure Complete (σ : Var → Fr) (w : SpendWitness) (reps : WitnessFill.Currents)
    (expectedRoot : BaseField) : Prop where
  rows : ∀ j : Fin 32, Holds σ (System.pathPrefix j).rows ∧ Holds σ (merkleSite j).fragment.rows
  root : σ (.aux 76803) = toField expectedRoot
  path : (spendWitness σ).path = w.path
  currents : spendLayout.merkle.toList.map (·.readCurrent σ) = reps.toList
  position : (spendLayout.merkle.map (·.position)).toList.map σ = (binaryDigits w.path.position.toNat 32).map bit

theorem complete (hashValues : Site → (Var → Fr) → Array Fr) (σ : Var → Fr)
    (w : SpendWitness) (currents : WitnessFill.Currents) (root : BaseField) (hHash : HashProducer hashValues)
    (hOne : σ (.primary 0) = 1) (hOld : σ spendLayout.oldCommitment.x = toField w.oldCommitment.u)
    (hTrace : PathTrace 31 w.path.position.toNat w.oldCommitment.u w.path.siblings currents.toList root) :
    Complete (overlay σ 32613 (values hashValues σ w currents)) w currents root := by
  let τ := overlay σ 32613 (values hashValues σ w currents)
  obtain ⟨levels, last, lastWire, lastTrace⟩ := scan_complete hashValues σ w currents root hHash hOne hOld hTrace 32 (by decide)
  have atLevel (j : Fin 32) : Level τ w currents j := levels j j.isLt
  have lastEq : last = root := by
    rw [List.drop_eq_nil_of_le (by rw [w.path.depth]), List.drop_eq_nil_of_le (by simp)] at lastTrace
    exact lastTrace
  have pos (j : Fin 32) : τ spendLayout.merkle[j.val].position = bit (direction w j) := (atLevel j).pos
  have reads (j : Fin 32) : spendLayout.merkle[j.val].readSibling τ = siblingAt w j ∧
      spendLayout.merkle[j.val].readCurrent τ = currents[j.val] := by
    have h := atLevel j
    simp only [MerkleLevelLayout.readSibling, MerkleLevelLayout.readCurrent, pos, readBit_bit]
    cases hd : direction w j <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · simpa [hd, leftWord, rightWord] using And.intro h.right h.left
    · simpa [hd, leftWord, rightWord] using And.intro h.left h.right
  have sib : spendLayout.merkle.toList.map (·.readSibling τ) = w.path.siblings := by
    apply List.ext_getElem (by simp [w.path.depth])
    intro i hi hj
    simpa only [List.getElem_map, Vector.getElem_toList, siblingAt] using (reads ⟨i, by simpa using hi⟩).1
  have cur : spendLayout.merkle.toList.map (·.readCurrent τ) = currents.toList := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simpa only [List.getElem_map, Vector.getElem_toList] using (reads ⟨i, by simpa using hi⟩).2
  have positions : (spendLayout.merkle.map (·.position)).toList.map τ =
      (binaryDigits w.path.position.toNat 32).map bit := by
    apply List.ext_getElem (by simp [digits_length])
    intro i hi hj
    have hb : i < 32 := by simpa using hi
    simpa only [List.getElem_map, Vector.getElem_toList, Vector.getElem_map, digits_get _ _ _ hb,
      direction] using pos ⟨i, hb⟩
  refine ⟨fun j => ⟨(atLevel j).prefixRows, (atLevel j).hashRows⟩, lastWire.trans (congrArg toField lastEq), ?_, cur, positions⟩
  have positionEq : UInt32.ofBitVec (readWord τ (spendLayout.merkle.map (·.position))) = w.path.position := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofBitVec, readWord_toNat, ← List.map_map (f := τ), positions, List.map_map]
    simp [Function.comp_def, binaryDigits_value]
  change spendLayout.path τ = w.path
  cases hp : w.path with
  | mk ss hs ps =>
    simp only [SpendLayout.path, hp, MerklePath.mk.injEq] at sib positionEq ⊢
    exact ⟨sib, positionEq⟩

/-- Later allocations may change anything at or above 76805 without changing
    the established path rows, root or projected inputs. -/
theorem Complete.transfer {hashValues : Site → (Var → Fr) → Array Fr} (hHash : HashProducer hashValues)
    {σ τ : Var → Fr} {w : SpendWitness} {currents : WitnessFill.Currents} {root : BaseField}
    (h : Complete σ w currents root) (agree : ∀ v, Before 76805 v → τ v = σ v) :
    Complete τ w currents root := by
  have limit (j : Fin 32) : (merkleSite j).compiled.next ≤ 76805 := by
    rw [merkle_nextAux]
    have := j.isLt
    omega
  have prefixLimit (j : Fin 32) : (merkleSite j).firstAux ≤ 76805 := by
    have := j.isLt
    simp only [merkleSite]
    omega
  have rows {rs : List Constraint} (hr : RowsBefore 76805 rs) (hs : Holds σ rs) : Holds τ rs := by
    intro row hm
    obtain ⟨ha, hb, hc⟩ := hr row hm
    simpa only [Constraint.Holds, LC.eval_congr_on _ _ _ (fun t ht => agree _ (ha t ht)),
      LC.eval_congr_on _ _ _ (fun t ht => agree _ (hb t ht)),
      LC.eval_congr_on _ _ _ (fun t ht => agree _ (hc t ht))] using hs row hm
  have mem (l : MerkleLevelLayout) (hl : l ∈ spendLayout.merkle.toList) :
      ∃ j : Fin 32, spendLayout.merkle[j.val] = l := by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hl
    exact ⟨⟨i, by simpa only [Vector.length_toList] using hi⟩, by
      simpa only [Vector.getElem_toList] using e⟩
  have pos (j : Fin 32) : τ spendLayout.merkle[j.val].position = σ spendLayout.merkle[j.val].position :=
    agree _ (before_mono (prefixLimit j) (path_position_before j))
  have posWire (v : Var) (hv : v ∈ (spendLayout.merkle.map (·.position)).toList) : τ v = σ v := by
    rw [Vector.toList_map] at hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j, rfl⟩ := mem l hl
    exact pos j
  have reads (j : Fin 32) :
      spendLayout.merkle[j.val].readSibling τ = spendLayout.merkle[j.val].readSibling σ ∧
      spendLayout.merkle[j.val].readCurrent τ = spendLayout.merkle[j.val].readCurrent σ := by
    have inp (v : Var) (hv : v ∈ (merkleSite j).wires) : τ v = σ v :=
      agree v (before_mono (prefixLimit j) (merkle_preimage_before j hv))
    have l := readWord_congr spendLayout.merkle[j.val].left (fun _ hv => inp _ (List.mem_append_left _ hv))
    have r := readWord_congr spendLayout.merkle[j.val].right (fun _ hv => inp _ (List.mem_append_right _ hv))
    simp only [MerkleLevelLayout.readSibling, MerkleLevelLayout.readCurrent, pos]
    cases readBit (σ spendLayout.merkle[j.val].position) <;> simp [l, r]
  refine ⟨fun j => ⟨rows (rowsBefore_mono (prefixLimit j) (prefix_rowsBefore j)) (h.rows j).1,
    rows (rowsBefore_mono (limit j) (hHash.rowsBefore j)) (h.rows j).2⟩,
    (agree (.aux 76803) (by change 76803 < 76805; decide)).trans h.root, ?_, ?_,
    (List.map_congr_left posWire).trans h.position⟩
  · rw [← h.path]
    change spendLayout.path τ = spendLayout.path σ
    simp only [SpendLayout.path, MerklePath.mk.injEq]
    exact ⟨List.map_congr_left (fun l hl => by obtain ⟨j, rfl⟩ := mem l hl; exact (reads j).1),
      congrArg UInt32.ofBitVec (readWord_congr _ posWire)⟩
  · rw [← h.currents]
    exact List.map_congr_left (fun l hl => by obtain ⟨j, rfl⟩ := mem l hl; exact (reads j).2)

end Zcash.Pools.Sapling.Circuit.WitnessPath
