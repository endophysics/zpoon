module

public import Zcash.Pools.Sapling.Circuit.Projection
public import Zcash.Pools.Sapling.Circuit.SpendPath

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub R1CS

/-- On each level, the row-lifted running node is tied to the selected
    representative, and the next node is the personalized Pedersen hash of
    the two actual (possibly noncanonical) 255-bit words. -/
def LayerRead (σ : Var → Fr) (layer : Nat) (loc : MerkleLevelLayout) (node next : BaseField) : Prop :=
  baseOfNat (loc.readCurrent σ).val = node ∧
  next = Concrete.primitives.merkleCRH layer (readWord σ loc.left).toFin (readWord σ loc.right).toFin

def pathPosition (σ : Var → Fr) (layers : List MerkleLevelLayout) : Nat :=
  bitsNat (layers.map fun loc => readBit (σ loc.position))

private theorem half_step (b : Bool) (n : Nat) : (b.toNat + 2*n) / 2 = n := by
  cases b <;> simp only [show false.toNat = 0 by rfl, show true.toNat = 1 by rfl] <;> omega

private theorem low_step (b : Bool) (n : Nat) : (b.toNat + 2*n) % 2 = b.toNat := by
  cases b <;> simp only [show false.toNat = 0 by rfl, show true.toNat = 1 by rfl] <;> omega

/-- The order consumed by the path hash and the order used to build the
    nullifier position agree for every Boolean position word. -/
theorem walk_of_levels (σ : Var → Fr) (layers : List MerkleLevelLayout) (level offset : Nat)
    (node : Nat → BaseField)
    (h : ∀ i : Fin layers.length, LayerRead σ (level - i.val) layers[i.val] (node (offset+i.val)) (node (offset+i.val+1))) :
    MerkleWalk Concrete.primitives level (pathPosition σ layers) (node offset)
      (layers.map (·.readSibling σ)) (node (offset + layers.length)) := by
  induction layers generalizing level offset with
  | nil => simp [MerkleWalk]
  | cons loc layers ih =>
    have step := h ⟨0, by simp⟩
    simp only [Nat.sub_zero, Nat.add_zero, List.getElem_cons_zero] at step
    simp only [List.map_cons, pathPosition, bitsNat, MerkleWalk, half_step, low_step, List.length_cons]
    refine ⟨loc.readCurrent σ, step.1, ?_⟩
    have next := ih (level - 1) (offset + 1) (fun i => by
      have inner := h ⟨i.val + 1, by simp⟩
      have off : offset + 1 + i.val = offset + (i.val + 1) := by omega
      simpa only [List.getElem_cons_succ, Nat.sub_sub, Nat.add_comm 1 i.val, off] using inner)
    have nextEq :
        (if (readBit (σ loc.position)).toNat = 0 then
          Concrete.primitives.merkleCRH level (loc.readCurrent σ) (loc.readSibling σ)
         else Concrete.primitives.merkleCRH level (loc.readSibling σ) (loc.readCurrent σ)) = node (offset+1) := by
      rw [step.2]
      cases b : readBit (σ loc.position) <;> simp [b, MerkleLevelLayout.readCurrent, MerkleLevelLayout.readSibling, Bool.toNat]
    rw [nextEq]
    simpa [pathPosition, Nat.add_assoc, Nat.add_comm 1 layers.length] using next

/-- Selected auxiliary outputs of all 32 Merkle levels (index zero is the
    note commitment's u). The offset and stride select wires, not hashes. -/
def spendPathNode (σ : Var → Fr) (i : Nat) : BaseField :=
  ofField (σ (.aux (32611 + 1381*i)))

theorem spend_path_of_levels (σ : Var → Fr)
    (h : ∀ i : Fin 32, LayerRead σ (31 - i.val) spendLayout.merkle[i.val]
      (spendPathNode σ i.val) (spendPathNode σ (i.val+1))) :
    (spendWitness σ).path.Valid Concrete.primitives (spendWitness σ).oldCommitment.u (spendPathNode σ 32) := by
  have walk := walk_of_levels σ spendLayout.merkle.toList 31 0 (spendPathNode σ) (fun i => by
    have bound : i.val < 32 := by simpa using i.isLt
    simpa [spendPathNode] using h ⟨i.val, bound⟩)
  have cm : (spendWitness σ).oldCommitment.u = spendPathNode σ 0 := by
    apply toField_injective
    exact (GadgetRows.XY.read_x ..).trans (toField_ofField _).symm
  have pos : (spendWitness σ).path.position.toNat = pathPosition σ spendLayout.merkle.toList := by
    change (readWord σ (spendLayout.merkle.map (·.position))).toNat = _
    simp [readWord_toNat, pathPosition, Vector.toList_map, List.map_map, Function.comp_def]
  change MerkleWalk Concrete.primitives 31 (spendWitness σ).path.position.toNat (spendWitness σ).oldCommitment.u
    (spendWitness σ).path.siblings (spendPathNode σ 32)
  rw [pos, cm]
  simpa only [Nat.zero_add, Vector.length_toList, spendWitness, SpendLayout.witness, SpendLayout.path] using walk

end Zcash.Pools.Sapling.Circuit
