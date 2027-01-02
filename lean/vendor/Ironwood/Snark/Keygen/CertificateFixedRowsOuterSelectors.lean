import Ironwood.Snark.Keygen.CertificateFixedRowsData
import Ironwood.Snark.Keygen.CertificateFixedRowsReplay
import Ironwood.Snark.Keygen.CertificateFixedRowsOuterSelectorData

namespace Zcash.Snark.Keygen

open Halo2 Layout Std SelectorBitsets Zcash.Circuits Zcash.Circuits.Action

private theorem actionSelectorEntries_columns :
    actionReducedSelectorMap.entries.all
      (fun e => decide (14 ≤ e.2.packedCol ∧ e.2.packedCol < 29)) = true := by
  rw [actionReducedSelectorMap_eq_packed]
  decide +kernel

theorem actionSelectorAssignments_columns (a : FixedAssignment Fp)
    (h : a ∈ selectorAssignments actionReducedSelectorMap actionReducedSelectorActivations) :
    14 ≤ a.1 ∧ a.1 < 29 := by
  obtain ⟨s, r, compressed, _, hlookup, rfl⟩ :=
    exists_activation_lookup_of_mem_selectorAssignments _ _ h
  simp only [SelCompressMap.lookup, Option.map_eq_some_iff] at hlookup
  obtain ⟨e, he, rfl⟩ := hlookup
  exact of_decide_eq_true (List.all_eq_true.mp actionSelectorEntries_columns e
    (List.mem_of_find?_eq_some he))

private theorem selectorAssignments_agree :
    FixedAssignmentsAgree (selectorAssignments (F := Fp)
      actionReducedSelectorMap actionReducedSelectorActivations) := by
  have ha : actionCircuit.selectorActivations = actionReducedSelectorActivations := by
    rw [TopLevelCircuit.selectorActivations, actionCircuit_formalCircuit_eq,
      actionSelectorActivations_eq_reduced]
  rw [← actionSelectorMap_eq_reduced, ← ha, actionCircuit.selectorMap_eq_derive]
  apply selectorAssignments_agree_deriveSelCompressMap
  rw [TopLevelCircuit.selectorActivations, actionCircuit_formalCircuit_eq,
    actionCircuit.n_eq_two_pow_domainExponent, TopLevelCircuit.domainExponent, actionCircuit_shape_eq]
  exact actionSelectorActivation_row_lt_domain

private def selectorMask (s : ℕ) : ℕ :=
  placedRowMask actionReducedRegionStarts 0 actionSynthesisSummary.regionSelectorActivations s

private theorem selectorMask_testBit (s row : ℕ) :
    (selectorMask s).testBit row = true ↔ (s, row) ∈ actionReducedSelectorActivations := by
  rw [selectorMask, placedRowMask_eq, testBit_rowMask, actionReducedSelectorActivations]

/-- Normalize activation deduplication as one bitset per selector and associate
each bitset with its assigned root in its packed column. -/
private def selectorColumn (map : SelCompressMap) (col : ℕ) : List (ℕ × ℕ) :=
  map.entries.filterMap fun (s, _) =>
    (map.lookup s).bind fun c =>
      if c.packedCol = col then some (c.assignedRoot, selectorMask s) else none

private def pickRoot (row : ℕ) (entry : ℕ × ℕ) : Option Fp :=
  if entry.2.testBit row then some (entry.1 : Fp) else none

set_option maxRecDepth 10000 in
private theorem mem_selectorColumn (map : SelCompressMap) (col row : ℕ) (v : Fp) :
    (∃ e ∈ selectorColumn map col, pickRoot row e = some v) ↔
      (col, row, v) ∈ selectorAssignments map actionReducedSelectorActivations := by
  constructor
  · rintro ⟨e, he, hv⟩
    obtain ⟨⟨s, _⟩, _, hsrc⟩ := List.mem_filterMap.mp he
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp hsrc
    split at h
    · rename_i hcol
      cases h
      rw [pickRoot] at hv
      split at hv
      · rename_i hactive
        cases hv
        rw [← hcol]
        have hbit : (selectorMask s).testBit row = true := hactive
        have hsite := (selectorMask_testBit s row).mp hbit
        exact mem_selectorAssignments_of_activation (F := Fp) map actionReducedSelectorActivations
          (selector := s) (row := row) hsite hc
      · contradiction
    · contradiction
  · intro hm
    obtain ⟨s, _, c, hs, hc, h⟩ := exists_activation_lookup_of_mem_selectorAssignments _ _ hm
    simp only [Prod.mk.injEq] at h
    obtain ⟨hcol, rfl, rfl⟩ := h
    simp only [SelCompressMap.lookup, Option.map_eq_some_iff] at hc
    obtain ⟨e, hfind, he⟩ := hc
    have hs' : e.1 = s := of_decide_eq_true
      (List.find?_some (p := fun e : ℕ × SelCompress => e.1 = s) hfind)
    refine ⟨(c.assignedRoot, selectorMask s), ?_, ?_⟩
    · refine List.mem_filterMap.mpr ⟨e, List.mem_of_find?_eq_some hfind, ?_⟩
      rcases e with ⟨selector, compressed⟩
      change ((map.lookup selector).bind fun packed =>
        if packed.packedCol = col then some (packed.assignedRoot, selectorMask selector) else none) =
          some (c.assignedRoot, selectorMask s)
      rw [show selector = s from hs']
      have hlookup : map.lookup s = some c := by
        rw [SelCompressMap.lookup, hfind]
        exact congrArg some he
      simp only [hlookup, Option.bind_some, ite_eq_left hcol.symm]
    · simp only [pickRoot, (selectorMask_testBit s row).mpr hs, ↓reduceIte]

private theorem selectorTreeLookup {F A : Type} (writes : List (FixedAssignment F))
    (col row : ℕ) (entries : List A) (pick : A → Option F)
    (hag : FixedAssignmentsAgree writes)
    (hmem : ∀ v, (∃ e ∈ entries, pick e = some v) ↔ (col, row, v) ∈ writes) :
    (fixedWriteTree writes)[toLex (col, row)]? = entries.findSome? pick := by
  have h := fixedWriteTree_spec writes (col, row)
  cases htree : (fixedWriteTree writes)[toLex (col, row)]? <;> simp only [htree] at h
  · cases hfind : entries.findSome? pick with
    | none => rfl
    | some v => exact False.elim (h (List.mem_map.mpr
        ⟨(col, row, v), (hmem v).mp (List.exists_of_findSome?_eq_some hfind), rfl⟩))
  · rename_i v
    cases hfind : entries.findSome? pick with
    | none =>
      obtain ⟨e, he, hpick⟩ := (hmem v).mpr h
      have hnone := List.findSome?_eq_none_iff.mp hfind e he
      rw [hnone] at hpick
      contradiction
    | some v' =>
      have h' := (hmem v').mp (List.exists_of_findSome?_eq_some hfind)
      exact congrArg some (hag h h' rfl)

private def maskedSelectorRows (map : SelCompressMap) (n cols : ℕ) : List (List Fp) :=
  (List.range cols).map fun col =>
    let entries := selectorColumn map col
    (List.range n).map fun row => (entries.findSome? (pickRoot row)).getD 0

private theorem replay_eq_maskedSelectors (n cols : ℕ) :
    replayFixedRows n cols (fixedWriteTree (selectorAssignments (F := Fp)
      actionReducedSelectorMap actionReducedSelectorActivations)) =
      maskedSelectorRows actionReducedSelectorMap n cols := by
  have hlookup (c r : ℕ) :=
    selectorTreeLookup _ c r _ _ selectorAssignments_agree
      (mem_selectorColumn actionReducedSelectorMap c r)
  simp only [replayFixedRows, maskedSelectorRows, hlookup]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem maskedSelectorRows_checked :
    (maskedSelectorRows actionPackedSelectorMap 2048 29).drop 14 =
      (fixedScalarRows.drop 14).map (List.map (Nat.cast : ℕ → Fp)) := by
  decide +kernel

theorem actionSelectorAssignments_replay :
    (replayFixedRows 2048 29
      (fixedWriteTree (selectorAssignments actionReducedSelectorMap
        actionReducedSelectorActivations))).drop 14 =
      (fixedScalarRows.drop 14).map (List.map (Nat.cast : ℕ → Fp)) := by
  rw [replay_eq_maskedSelectors, actionReducedSelectorMap_eq_packed, maskedSelectorRows_checked]

end Zcash.Snark.Keygen
