module

public import Zcash.Pools.Sapling.Circuit.Correspondence
public import Zcash.Pools.Sapling.Circuit.WitnessFill
public import Zcash.Pools.Sapling.Circuit.WitnessPath
public import Zcash.Pools.Sapling.Circuit.WitnessPedersen

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessConstruction

open R1CS Statement Statement.Jubjub
open GadgetRows WitnessPatch
open Zcash.Primitives.Pedersen (pointSpec)
open Zcash.Primitives.Pedersen.Protocol (segmentMeaning)

private theorem merkle_spec (j : Fin 32) (σ : Var → Fr) (h1 : σ one = 1)
    (hb : ∀ v ∈ (HashRegions.merkleSite j).wires, bit (readBit (σ v)) = σ v) :
    let s := HashRegions.merkleSite j
    let τ := overlay σ s.firstAux (s.witnessValues σ)
    Holds τ s.fragment.rows ∧ RowsBefore s.compiled.next s.fragment.rows ∧
      Reads τ s.compiled.out (pointSpec (HashRegions.merkleMessage j σ) segmentMeaning) := by
  have h := (HashRegions.merkleSite j).witnessValues_spec (HashRegions.merkleMessage j σ) σ h1
    (by decide) (by decide) hb (fun _ => WitnessPath.merkle_preimage_before j)
    (HashRegions.merkleMessage_bits j σ)
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- Instantiate the all-layer path constructor with source-derived signed
    window traces and the exact selected hash outputs. -/
theorem merkleProducer {artifact : Artifact.Validated .spend} (hc : checkCommon artifact = true) :
    WitnessPath.HashProducer HashRegions.Site.witnessValues := by
  have hsites := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  refine ⟨?_, ?_, ?_⟩
  · intro j σ
    have e := (HashRegions.merkleSite j).witnessValues_next σ
    omega
  · intro j
    -- Locality depends only on the rows, not their evaluation.
    let σ : Var → Fr := fun _ => 1
    exact (merkle_spec j σ rfl (by intro v _; simp [σ, readBit, bit])).2.1
  · intro j σ one hb
    let s := HashRegions.merkleSite j
    have hh := merkle_spec j σ one hb
    have hsite : s.check artifact.system = true :=
      List.all_eq_true.mp hsites _ (by simp [s, HashRegions.captureSites])
    have he : s.compiled.out.x = s.out.x ∧ s.compiled.out.y = s.out.y :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hsite).1
    refine ⟨hh.1, ?_⟩
    have hp := hh.2.2
    show Reads _ s.out _
    unfold Reads at hp ⊢
    rw [← he.1, ← he.2]
    exact hp

/-- Read the exact trace, not just an existential decomposition of the same
    leaf. The chosen representatives come from the physical hash ports. -/
theorem exact_trace_of_levels (σ : Var → Fr) (layers : List MerkleLevelLayout) (level offset : Nat)
    (node : Nat → BaseField)
    (h : ∀ i : Fin layers.length, LayerRead σ (level - i.val) layers[i.val]
      (node (offset+i.val)) (node (offset+i.val+1))) :
    PathTrace level (pathPosition σ layers) (node offset) (layers.map (·.readSibling σ))
      (layers.map (·.readCurrent σ)) (node (offset + layers.length)) := by
  induction layers generalizing level offset with
  | nil => simp [PathTrace]
  | cons loc layers ih =>
    have step := h ⟨0, by simp⟩
    simp only [Nat.sub_zero, Nat.add_zero, List.getElem_cons_zero] at step
    have posStep : pathPosition σ (loc :: layers) =
      (readBit (σ loc.position)).toNat + 2 * pathPosition σ layers := rfl
    simp only [List.map_cons, posStep, PathTrace, List.length_cons]
    have div : ((readBit (σ loc.position)).toNat + 2 * pathPosition σ layers) / 2 = pathPosition σ layers := by
      cases readBit (σ loc.position) <;> simp [Bool.toNat]; omega
    have md : ((readBit (σ loc.position)).toNat + 2 * pathPosition σ layers) % 2 = (readBit (σ loc.position)).toNat := by
      cases readBit (σ loc.position) <;> simp [Bool.toNat]
    rw [div,md]
    refine ⟨step.1, ?_⟩
    have next := ih (level - 1) (offset + 1) (fun i => by
      have inner := h ⟨i.val + 1, by simp⟩
      have off : offset + 1 + i.val = offset + (i.val + 1) := by omega
      simpa only [List.getElem_cons_succ, Nat.sub_sub, Nat.add_comm 1 i.val, off] using inner)
    have ee : (if (readBit (σ loc.position)).toNat = 0 then
        pathCompression level (loc.readCurrent σ) (loc.readSibling σ)
      else pathCompression level (loc.readSibling σ) (loc.readCurrent σ)) = node (offset+1) := by
      rw [step.2]
      cases b : readBit (σ loc.position) <;> simp [b, MerkleLevelLayout.readCurrent,
        MerkleLevelLayout.readSibling, Bool.toNat, pathCompression_eq]
    rw [ee]
    simpa [pathPosition, Nat.add_assoc, Nat.add_comm 1 layers.length] using next

/-- Structural soundness, specialized to the representative vector projected
    from the same arbitrary satisfying assignment. -/
theorem spend_domain_of_checked {m : Artifact.Validated .spend} {a : Assignment} {i : SpendInputs}
    (hc : checkSpend m = true) (hs : Satisfied m.system a) (hd : i.Domain)
    (hp : a.publicInputs = SaplingCircuitKind.spend.primary i) :
    WitnessFill.SpendDomain i (spendWitness a.get) (spendLayout.merkle.map (·.readCurrent a.get)) := by
  have h := spend_of_checked hc hs hd hp
  have stages := spend_hashes hc hs
  let σ := a.get
  have walk := exact_trace_of_levels σ spendLayout.merkle.toList 31 0 (spendPathNode σ) (fun j => by
    have bound : j.val < 32 := by simpa using j.isLt
    simpa [spendPathNode] using stages.path ⟨j.val, bound⟩)
  have cm : (spendWitness σ).oldCommitment.u = spendPathNode σ 0 := by
    apply toField_injective
    exact (GadgetRows.XY.read_x ..).trans (toField_ofField _).symm
  have pos : (spendWitness σ).path.position.toNat = pathPosition σ spendLayout.merkle.toList := by
    change (readWord σ (spendLayout.merkle.map (·.position))).toNat = _
    simp [readWord_toNat, pathPosition, Vector.toList_map, List.map_map, Function.comp_def]
  have hparse := (spend_public_readback hd hp).2.2.1
  have anchor : toField i.anchor = σ (.primary 5) := by rw [← hparse, toField_ofField]
  have guard : (spendWitness σ).value = 0 ∨ spendPathNode σ 32 = i.anchor := by
    rcases (root_row _ _ _).mp stages.anchor with hz | he
    · exact .inl hz
    · exact .inr (toField_injective (he.trans anchor.symm))
  refine ⟨h,spendPathNode σ 32,?_,guard⟩
  rw [pos,cm]
  simpa only [Nat.zero_add, Vector.length_toList, Vector.toList_map, spendWitness,
    SpendLayout.witness, SpendLayout.path] using walk

end Zcash.Pools.Sapling.Circuit.WitnessConstruction
