module

public import Zcash.Pools.Sapling.Statement.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.Statement

open Zcash.Types

theorem decodeBase_eq_some_iff (raw : Hash32) (x : BaseField) :
    decodeBase raw = some x ↔ raw.value = x.val := by
  unfold decodeBase
  split
  · simp [Fin.ext_iff]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun eq => h (eq ▸ x.isLt)

theorem decodeBase_complete (raw : Hash32) (h : raw.value < jubjubQ) :
    decodeBase raw = some ⟨raw.value, h⟩ := by simp [decodeBase, h]

@[simp] theorem encodeBase_value (x : BaseField) : (encodeBase x).value = x.val := by
  have h : jubjubQ < 2^256 := by decide
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt h)

@[simp] theorem decodeBase_encodeBase (x : BaseField) : decodeBase (encodeBase x) = some x :=
  (decodeBase_eq_some_iff _ _).mpr (encodeBase_value x)

@[simp] theorem spend_instance_length (i : SpendInputs) : i.instanceValues.length = 7 := rfl
@[simp] theorem output_instance_length (i : OutputInputs) : i.instanceValues.length = 5 := rfl
@[simp] theorem spend_primary_length (i : SpendInputs) : i.primaryInputs.length = 8 := rfl
@[simp] theorem output_primary_length (i : OutputInputs) : i.primaryInputs.length = 6 := rfl

/-- The two unreduced limbs reconstruct the entire 256-bit nullifier. -/
theorem nullifier_reconstruction (n : Hash32) :
    (baseOfNat (n.value % 2^254)).val + 2^254 * (baseOfNat (n.value / 2^254)).val = n.value := by
  have low : n.value % 2^254 < jubjubQ :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have high : n.value / 2^254 < jubjubQ := by
    have bound := n.isLt
    change n.value < 2^256 at bound
    have : n.value / 2^254 < 4 := by omega
    exact Nat.lt_trans this (by decide)
  simp only [baseOfNat, Fin.val_ofNat, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt high]
  exact Nat.mod_add_div n.value (2^254)

private theorem point_eq {a b : Point} (ha : a.WellFormed) (hb : b.WellFormed)
    (u : a.u = b.u) (v : a.v = b.v) : a = b := by
  have repr : a.representation = b.representation := by rw [ha.2, hb.2, u, v]
  cases a; cases b; rw [Point.mk.injEq]; exact ⟨u, v, repr⟩

/-- Bellman supplies the initial coefficient; the seven explicit elements
retain the original canonical points, field and every nullifier bit. -/
theorem SpendInputs.instance_exact (a : SpendInputs) :
    a.instanceValues = [a.rk.u, a.rk.v, a.cv.u, a.cv.v, a.anchor,
      baseOfNat (a.nullifier.value % 2^254), baseOfNat (a.nullifier.value / 2^254)] ∧
    a.primaryInputs = 1 :: a.instanceValues ∧
    ∀ b : SpendInputs, a.Domain → b.Domain → a.instanceValues = b.instanceValues → a = b := by
  refine ⟨rfl, rfl, ?_⟩
  intro b ha hb equal
  simp only [instanceValues, List.cons.injEq, and_true] at equal
  obtain ⟨ru, rv, cu, cv, anchor, lo, hi⟩ := equal
  have nf : a.nullifier = b.nullifier := by
    apply BitVec.eq_of_toNat_eq
    change a.nullifier.value = b.nullifier.value
    exact (nullifier_reconstruction a.nullifier).symm.trans (by rw [lo, hi]; exact nullifier_reconstruction _)
  have key := point_eq ha.2 hb.2 ru rv
  have commitment := point_eq ha.1 hb.1 cu cv
  cases a; cases b; rw [SpendInputs.mk.injEq]; exact ⟨anchor, commitment, nf, key⟩

theorem OutputInputs.instance_exact (a : OutputInputs) :
    a.instanceValues = [a.cv.u, a.cv.v, a.ephemeralKey.u, a.ephemeralKey.v, a.cmu] ∧
    a.primaryInputs = 1 :: a.instanceValues ∧
    ∀ b : OutputInputs, a.Domain → b.Domain → a.instanceValues = b.instanceValues → a = b := by
  refine ⟨rfl, rfl, ?_⟩
  intro b ha hb equal
  simp only [instanceValues, List.cons.injEq, and_true] at equal
  obtain ⟨cu, cv, eu, ev, cmu⟩ := equal
  have commitment := point_eq ha.1 hb.1 cu cv
  have ephemeral := point_eq ha.2 hb.2 eu ev
  cases a; cases b; rw [OutputInputs.mk.injEq]; exact ⟨commitment, cmu, ephemeral⟩

@[simp] theorem bindingKey_formula (g : GroupOps) (spends outputs : List Point) (balance : Int) :
    g.bindingKey spends outputs balance =
      g.add (g.add (g.sum spends) (g.neg (g.sum outputs))) (g.neg (g.scale balance g.valueBase)) := rfl

end Zcash.Pools.Sapling.Statement
