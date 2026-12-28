module

public import Zcash.Chain.Historical.Lifecycle.Path
public import Tests.OrchardActionStatement
import all Tests.OrchardActionStatement

public section

namespace Tests.LifecyclePath

open Zcash.Chain.Historical.Lifecycle Zcash.Pools.Orchard
open Statement (BaseField ScalarBits)

-- A deliberately constant, model-only compressor. Every node queried on the
-- chosen path equals q-1, which has just one accepted 255-bit representative.
-- The model is not globally binding: other inputs compress to the same point.
private def high : BaseField := OrchardActionStatement.planeX
private def primitives : Statement.Primitives := OrchardActionStatement.modelPrimitives

private def sinsemilla : NoteTree.Sinsemilla := fun _ _ => some high

private theorem compatible : CompressionAgreement sinsemilla primitives := by
  intro level left right
  rw [NoteTree.referenceMerge, dite_eq_left level.isLt]
  rfl

private theorem merge_high {level : Nat} (bounded : level < NoteTree.depth) (left right : BaseField) :
    NoteTree.referenceMerge sinsemilla level left right = high := by
  simp [NoteTree.referenceMerge, bounded, NoteTree.combine, NoteTree.compress, sinsemilla]

private theorem interval_high {height : Nat} (positive : 0 < height) (bounded : height ≤ NoteTree.depth)
    (leaves : List BaseField) :
    NoteTree.interval (NoteTree.referenceMerge sinsemilla) NoteTree.uncommitted height leaves = high := by
  cases height with
  | zero => omega
  | succ h => rw [NoteTree.interval, merge_high (by omega)]

private theorem high_unique {bits : ScalarBits} (decodes : Statement.baseOfNat bits.val = high) :
    bits = canonicalBits high := by
  have mod : bits.val % Statement.pallasQ = high.val := congrArg Fin.val decodes
  have width := bits.isLt
  by_cases canonical : bits.val < Statement.pallasQ
  · apply Fin.ext
    simpa [Nat.mod_eq_of_lt canonical, canonicalBits] using mod
  · have double : 2 ^ 255 ≤ Statement.pallasQ * 2 := by decide
    have div : bits.val / Statement.pallasQ = 1 :=
      Nat.div_eq_of_lt_le (by simpa using Nat.le_of_not_gt canonical)
        (by simpa [Nat.mul_comm] using Nat.lt_of_lt_of_le width double)
    have exact := Nat.mod_add_div bits.val Statement.pallasQ
    rw [mod, div, Nat.mul_one] at exact
    have tooWide : 2 ^ 255 ≤ high.val + Statement.pallasQ := by decide
    omega

private theorem visits_high {anchor : BaseField} {pos level node siblings height query}
    (visit : WalkQuery primitives anchor pos level node siblings height query)
    (nodeHigh : node = high) (siblingsHigh : ∀ s ∈ siblings, s = high) :
    query = (canonicalBits high, canonicalBits high) := by
  induction visit with
  | @here pos level node sibling rest a b child other proceeds =>
    have eqA := high_unique (child.trans nodeHigh)
    have eqB := high_unique (other.trans (siblingsHigh _ (List.mem_cons_self ..)))
    simp [eqA, eqB, ordered]
  | @later pos level node sibling rest height query a b child other tail ih =>
    exact ih rfl (fun s mem => siblingsHigh s (List.mem_cons_of_mem _ mem))

private theorem reference_zero_pos {h : Nat} (bounded : h + 1 ≤ NoteTree.depth) :
    NoteTree.Witness.referenceSiblings (NoteTree.referenceMerge sinsemilla) NoteTree.uncommitted
      (h + 1) [high, high] 0 = List.replicate (h + 1) high := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have fit : [high, high].length ≤ NoteTree.capacity (h + 1) := by
      rw [NoteTree.capacity_succ]
      have := NoteTree.capacity_pos h
      simp only [List.length_cons, List.length_nil]
      omega
    rw [NoteTree.Witness.referenceSiblings, ite_eq_left (NoteTree.capacity_pos _),
      List.take_of_length_le fit, ih (by omega), interval_high (by omega) (by omega)]
    simp only [List.replicate_succ']

private theorem query_high {offset level n : Nat} (range : offset < n)
    (bounded : level + n ≤ NoteTree.depth) :
    queryAt (NoteTree.referenceMerge sinsemilla) 0 level high (List.replicate n high) offset =
      some (canonicalBits high, canonicalBits high) := by
  induction offset generalizing level n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rfl
  | succ offset ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ, queryAt]
      simp only [ordered, Nat.zero_mod, ite_true, Nat.zero_div]
      rw [merge_high (by omega)]
      exact ih (by omega) (by omega)

private def modelPath : Statement.MerklePath := ⟨List.replicate 32 high, by simp, 0⟩

private theorem model_walk (allowZero : Bool) (level : Nat) (node : BaseField) (siblings : List BaseField)
    (start : node = high ∨ siblings ≠ []) : Statement.MerkleWalk primitives allowZero 0 level node siblings high := by
  induction siblings generalizing level node with
  | nil => exact start.resolve_right (fun impossible => impossible rfl)
  | cons sibling rest ih =>
    exact ⟨canonicalBits node, canonicalBits sibling, decode_canonicalBits _,
      decode_canonicalBits _, .inr (ih _ _ (.inl rfl))⟩

private theorem valid : modelPath.Valid primitives high
    (NoteTree.interval (NoteTree.referenceMerge sinsemilla) NoteTree.uncommitted NoteTree.depth [high, high]) := by
  rw [interval_high (by decide) (Nat.le_refl _)]
  exact model_walk true 0 high modelPath.siblings (.inl rfl)

private theorem no_failure : ¬ PathFailure sinsemilla primitives [high, high] modelPath high := by
  rintro ⟨level, actual, reference, visit, atRef, failure⟩
  have actualEq := visits_high visit rfl (by simp [modelPath])
  have refEq : reference = (canonicalBits high, canonicalBits high) := by
    change queryAt (NoteTree.referenceMerge sinsemilla) 0 0 high
      (NoteTree.Witness.referenceSiblings (NoteTree.referenceMerge sinsemilla) NoteTree.uncommitted
          (31 + 1) [high, high] 0) level.val = some reference at atRef
    have inRange : level.val < 31 + 1 := level.isLt
    have bound : 0 + (31 + 1) ≤ NoteTree.depth := Nat.le_refl _
    rw [reference_zero_pos (by decide), query_high inRange bound] at atRef
    exact (Option.some.inj atRef).symm
  subst actual
  subst reference
  cases failure with
  | zero result => exact (by decide : high ≠ 0) result
  | noncanonical exceeds => exact exceeds.elim (Nat.not_le_of_lt high.isLt) (Nat.not_le_of_lt high.isLt)
  | collision different _ _ => exact different rfl

/-- Model only: the finite no-failure and padding-exclusion premises can hold
on a nonzero, valid path even though the provider is not globally binding.
The two equal commitments are distinct leaves; the result reads index zero. -/
theorem constant_model_path_origin :
    ∃ (s : NoteTree.Sinsemilla) (p : Statement.Primitives) (leaf : BaseField) (path : Statement.MerklePath),
      let leaves := [leaf, leaf]
      CompressionAgreement s p ∧ leaves.length ≤ NoteTree.capacity NoteTree.depth ∧
      path.position.toNat = 0 ∧ leaf ≠ NoteTree.uncommitted ∧
      path.Valid p leaf (NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves) ∧
      ¬ PathFailure s p leaves path leaf ∧ leaves[path.position.toNat]? = some leaf := by
  have bound : [high, high].length ≤ NoteTree.capacity NoteTree.depth := by decide
  have notPadding : high ≠ NoteTree.uncommitted := by decide
  exact ⟨sinsemilla, primitives, high, modelPath, compatible, bound, rfl, notPadding,
    valid, no_failure, path_origin_of_no_failure compatible bound valid no_failure notPadding⟩

theorem cleanPath :
    ∃ (s : NoteTree.Sinsemilla) (path : Statement.MerklePath),
      let p := OrchardActionStatement.modelPrimitives
      let x := OrchardActionStatement.planeX
      CompressionAgreement s p ∧
      NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth [x, x] = x ∧
      path.Valid p x x ∧ ¬ PathFailure s p [x, x] path x ∧ path.position.toNat = 0 := by
  have root := interval_high (by decide : 0 < NoteTree.depth) (Nat.le_refl _) [high, high]
  have walk := valid
  rw [root] at walk
  exact ⟨sinsemilla, modelPath, compatible, root, walk, no_failure, rfl⟩

private def zeroPrimitives : Statement.Primitives :=
  { primitives with sinsemillaHashToPoint := fun _ _ => none }

private def zeroReference : NoteTree.Sinsemilla := fun _ _ => none

/-- Model only: the exceptional shortcut validates a nonpadding value not
present at the queried index. This can only take the finite-failure branch
of `path_origin`. -/
theorem zero_shortcut_model_failure :
    ∃ (s : NoteTree.Sinsemilla) (p : Statement.Primitives)
      (leaves : List NoteTree.Node) (leaf : BaseField) (path : Statement.MerklePath),
      CompressionAgreement s p ∧ leaves.length ≤ NoteTree.capacity NoteTree.depth ∧
      path.Valid p leaf (NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves) ∧
      leaves[path.position.toNat]? ≠ some leaf ∧ leaf ≠ NoteTree.uncommitted ∧
      PathFailure s p leaves path leaf := by
  have bridge : CompressionAgreement zeroReference zeroPrimitives := by
    intro level left right
    simp [NoteTree.referenceMerge, level.isLt, NoteTree.combine, NoteTree.compress,
      zeroReference, zeroPrimitives, NoteTree.exceptional, Statement.Primitives.merkleCRH]
  have bound : [high].length ≤ NoteTree.capacity NoteTree.depth := by decide
  have bad : [high][modelPath.position.toNat]? ≠ some (0 : BaseField) := by decide
  have notPadding : (0 : BaseField) ≠ NoteTree.uncommitted := by decide
  have opens : modelPath.Valid zeroPrimitives 0
      (NoteTree.interval (NoteTree.referenceMerge zeroReference) NoteTree.uncommitted NoteTree.depth [high]) :=
    ⟨canonicalBits 0, canonicalBits high, decode_canonicalBits _, decode_canonicalBits _, .inl ⟨rfl, rfl⟩⟩
  refine ⟨zeroReference, zeroPrimitives, [high], 0, modelPath, bridge, bound, opens, bad, notPadding, ?_⟩
  exact ((path_origin bridge bound opens).resolve_left bad).resolve_left (fun h => notPadding h.1)

private theorem empty_reference_zero_pos {h : Nat} (bounded : h + 1 ≤ NoteTree.depth) :
    NoteTree.Witness.referenceSiblings (NoteTree.referenceMerge sinsemilla) NoteTree.uncommitted
      (h + 1) [] 0 = NoteTree.uncommitted :: List.replicate h high := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [NoteTree.Witness.referenceSiblings, ite_eq_left (NoteTree.capacity_pos _),
      List.take_nil, List.drop_nil, ih (by omega), interval_high (by omega) (by omega),
      List.replicate_succ']
    rfl

/-- Model only: a valid path to an empty tree can open its prescribed padded
leaf, which is not an output occurrence. The siblings are exactly the source
siblings, so even canonical path construction cannot supply an insertion. -/
theorem padded_model_path_not_inserted :
    ∃ (s : NoteTree.Sinsemilla) (p : Statement.Primitives) (path : Statement.MerklePath),
      CompressionAgreement s p ∧
      path.siblings = NoteTree.Witness.referenceSiblings (NoteTree.referenceMerge s) NoteTree.uncommitted
        NoteTree.depth [] path.position.toNat ∧
      path.Valid p NoteTree.uncommitted
        (NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth []) ∧
      ([] : List NoteTree.Node)[path.position.toNat]? = none := by
  let path : Statement.MerklePath := ⟨NoteTree.uncommitted :: List.replicate 31 high, by simp, 0⟩
  refine ⟨sinsemilla, primitives, path, compatible, ?_, ?_, rfl⟩
  · exact (empty_reference_zero_pos (h := 31) (by decide)).symm
  · unfold Statement.MerklePath.Valid
    rw [interval_high (by decide) (Nat.le_refl _)]
    exact model_walk true 0 NoteTree.uncommitted path.siblings (.inr (by decide))

private def low : BaseField := ⟨3, by decide⟩

private def noncanonicalLow : ScalarBits := ⟨Statement.pallasQ + 3, by decide⟩

/-- Model only: removing the zero shortcut still permits an ordinary
wrong-leaf path. One actual derivation uses a noncanonical input, and a
different derivation has a successful compression on distinct canonical
inputs which matches the reference output. -/
theorem ordinary_model_query_failures :
    ∃ (s : NoteTree.Sinsemilla) (p : Statement.Primitives) (leaves : List NoteTree.Node)
      (leaf : BaseField) (path : Statement.MerklePath),
      CompressionAgreement s p ∧
      path.Ordinary p leaf (NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves) ∧
      leaves[path.position.toNat]? ≠ some leaf ∧
      (∃ (level : NoteTree.Level) (actual reference : ScalarBits × ScalarBits),
        let anchor := NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves
        WalkQuery p anchor path.position.toNat 0 leaf path.siblings level.val actual ∧
          referenceQuery s leaves path.position.toNat level = some reference ∧
          Statement.pallasQ ≤ actual.1.val) ∧
      (∃ (level : NoteTree.Level) (actual reference : ScalarBits × ScalarBits),
        let anchor := NoteTree.interval (NoteTree.referenceMerge s) NoteTree.uncommitted NoteTree.depth leaves
        WalkQuery p anchor path.position.toNat 0 leaf path.siblings level.val actual ∧
          referenceQuery s leaves path.position.toNat level = some reference ∧
          actual ≠ reference ∧ evalQuery p level.val actual = evalQuery p level.val reference ∧
          evalQuery p level.val actual ≠ 0) := by
  let level : NoteTree.Level := ⟨0, by decide⟩
  let reference := (canonicalBits high, canonicalBits high)
  have anchor := interval_high (by decide : 0 < NoteTree.depth) (Nat.le_refl _) [high, high]
  have atRef : referenceQuery sinsemilla [high, high] modelPath.position.toNat level = some reference := by
    change queryAt (NoteTree.referenceMerge sinsemilla) 0 0 high
      (NoteTree.Witness.referenceSiblings (NoteTree.referenceMerge sinsemilla) NoteTree.uncommitted
        (31 + 1) [high, high] 0) 0 = some reference
    rw [reference_zero_pos (by decide)]
    rfl
  have visits (bits : ScalarBits) (decodes : Statement.baseOfNat bits.val = low) :
      WalkQuery primitives
        (NoteTree.interval (NoteTree.referenceMerge sinsemilla) NoteTree.uncommitted NoteTree.depth [high, high])
        modelPath.position.toNat 0 low modelPath.siblings level.val (bits, canonicalBits high) := by
    rw [anchor]
    exact .here bits (canonicalBits high) decodes (decode_canonicalBits _)
      (.inr (model_walk true 1 high (List.replicate 31 high) (.inl rfl)))
  refine ⟨sinsemilla, primitives, [high, high], low, modelPath, compatible, ?_, by decide, ?_, ?_⟩
  · unfold Statement.MerklePath.Ordinary
    rw [anchor]
    exact model_walk false 0 low modelPath.siblings (.inr (by decide))
  · exact ⟨level, _, reference, visits noncanonicalLow (by decide), atRef, by decide⟩
  · exact ⟨level, _, reference, visits (canonicalBits low) (decode_canonicalBits _),
      atRef, by decide, rfl, (by decide : high ≠ 0)⟩

end Tests.LifecyclePath
