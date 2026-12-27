module

public import Zcash.Primitives.Pedersen.Exec
public import Zcash.Pools.Sapling.Statement.JubjubOrder
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Primitives.Pedersen

open Zcash.Pools.Sapling.Statement
open Jubjub (SubgroupPoint toAffine ofAffine)
open Jubjub.Certificate

def affine (p : SubgroupPoint) : Jubjub.Affine := toAffine ⟨p.val, p.property.1⟩

theorem chunkCount_covers (width : Nat) :
    width ≤ 3 * chunkCount width ∧ 3 * chunkCount width < width + 3 := by
  unfold chunkCount
  omega

theorem segmentCount_covers (width : Nat) :
    chunkCount width ≤ 63 * segmentCount width ∧ 63 * segmentCount width < chunkCount width + 63 := by
  unfold segmentCount
  omega

theorem segmentLength_full (width i : Nat) (h : i+1 < segmentCount width) :
    segmentLength width i = 63 := by
  unfold segmentLength
  unfold segmentCount at h
  exact Nat.min_eq_left (by omega)

theorem segmentLength_final (width i : Nat) (h : i+1 = segmentCount width) :
    segmentLength width i = chunkCount width - 63*i ∧ 0 < segmentLength width i := by
  unfold segmentLength
  unfold segmentCount at h
  rw [Nat.min_eq_right (by omega)]
  omega

theorem padding_zero (bits : BitVec width) (k : Nat) (h : width ≤ k) : bits.getLsbD k = false := by
  exact BitVec.getLsbD_of_ge bits k h

theorem signedDigit_bounds (a b s : Bool) :
    -4 ≤ signedDigit a b s ∧ signedDigit a b s ≤ 4 ∧ signedDigit a b s ≠ 0 := by
  cases a <;> cases b <;> cases s <;> decide

theorem encode_eq (bits : BitVec width) (first n : Nat) :
    encode bits first n = ((List.range n).map fun j => window bits (first + j) * 16^j).sum := by
  induction n generalizing first with
  | zero => rfl
  | succ n ih =>
    rw [encode, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, Nat.add_zero, pow_zero, mul_one]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, show first + (j + 1) = first + 1 + j by omega, pow_succ]
    ring

theorem segmentScalar_eq (bits : BitVec width) (i : Nat) : segmentScalar bits i = segment bits i :=
  encode_eq bits _ _

theorem encode_bounds (bits : BitVec width) (first n : Nat) :
    -(4 * ((16 : Int)^n - 1)) ≤ 15 * encode bits first n ∧
      15 * encode bits first n ≤ 4 * ((16 : Int)^n - 1) := by
  induction n generalizing first with
  | zero => simp [encode]
  | succ n ih =>
    have hb := signedDigit_bounds (bits.getLsbD (3*first)) (bits.getLsbD (3*first+1))
      (bits.getLsbD (3*first+2))
    change -4 ≤ window bits first ∧ window bits first ≤ 4 ∧ _ at hb
    have hi := ih (first+1)
    rw [encode, pow_succ]
    omega

theorem encode_nonzero (bits : BitVec width) (first n : Nat) : encode bits first (n+1) ≠ 0 := by
  have hb := signedDigit_bounds (bits.getLsbD (3*first)) (bits.getLsbD (3*first+1))
    (bits.getLsbD (3*first+2))
  change -4 ≤ window bits first ∧ window bits first ≤ 4 ∧ window bits first ≠ 0 at hb
  rw [encode]
  omega

theorem segment_bounds (bits : BitVec width) (i : Nat) (hi : i < segmentCount width) :
    segment bits i ≠ 0 ∧ -(Int.ofNat jubjubR / 2) ≤ segment bits i ∧
      segment bits i ≤ Int.ofNat jubjubR / 2 := by
  have len : 0 < segmentLength width i ∧ segmentLength width i ≤ 63 := by
    unfold segmentLength
    have hc := segmentCount_covers width
    omega
  rw [← segmentScalar_eq, segmentScalar]
  have b := encode_bounds bits (63*i) (segmentLength width i)
  have p : (16 : Int) ^ segmentLength width i ≤ 16^63 :=
    pow_le_pow_right₀ (by decide) len.2
  have r : 4 * ((16 : Int)^63 - 1) ≤ 15 * (Int.ofNat jubjubR / 2) := by decide
  refine ⟨?_, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, segmentLength width i = k+1 := ⟨segmentLength width i - 1, by omega⟩
  rw [hk]
  exact encode_nonzero bits _ _

theorem scaled_represents (p : SubgroupPoint) (k : Int) : Represents (scaled p k) (k • affine p) := by
  let r := Int.ofNat jubjubR
  have hr : 0 < r := by decide
  have hr' : r < Int.ofNat (2^252) := by decide
  have h₀ := Int.emod_nonneg k (Int.ne_of_gt hr)
  have h₁ := Int.emod_lt_of_pos k hr
  have hn : (k % r).toNat < (2:Nat)^252 := by
    exact Int.ofNat_lt.mp ((Int.toNat_of_nonneg h₀).trans_lt (h₁.trans hr'))
  have e : (k % r) • affine p = k • affine p := by
    have hp := p.reduce k
    change Coordinates.scale (k % r) p.val = Coordinates.scale k p.val at hp
    rw [Jubjub.scale_refines (k % r) ⟨p.val, p.property.1⟩,
      Jubjub.scale_refines k ⟨p.val, p.property.1⟩] at hp
    exact Jubjub.representation.symm.injective (Subtype.ext hp)
  have h := steps_represents ⟨p.val,p.property.1⟩ 252 (k % r).toNat hn
  change Represents (scaled p k) ((k % r).toNat • affine p) at h
  rw [← natCast_zsmul, Int.toNat_of_nonneg h₀, e] at h
  exact h

theorem affine_killed (p : SubgroupPoint) : Int.ofNat jubjubR • affine p = 0 := by
  have hp : Coordinates.scale (Int.ofNat jubjubR) p.val = Coordinates.group.identity := p.property.2
  rw [Jubjub.scale_refines _ ⟨p.val, p.property.1⟩] at hp
  exact Jubjub.representation.symm.injective (Subtype.ext (hp.trans Jubjub.identity_refines))

theorem normalized_subgroup {t : Triple} {p : Jubjub.Affine} (h : Represents t p)
    (hp : Int.ofNat jubjubR • p = 0) : Coordinates.group.InSubgroup (normalize t) := by
  rw [normalize_refines h]
  refine ⟨(ofAffine p).property, ?_⟩
  change Coordinates.scale _ (ofAffine p).val = Coordinates.group.identity
  rw [Jubjub.scale_refines _ (ofAffine p), Jubjub.toAffine_ofAffine, hp, Jubjub.identity_refines]

theorem scale_killed {p : Jubjub.Affine} (hp : Int.ofNat jubjubR • p = 0) (k : Int) :
    Int.ofNat jubjubR • (k • p) = 0 := by
  rw [smul_smul, mul_comm, ← smul_smul, hp, smul_zero]

theorem aggregate_refines (bits : BitVec width) (n : Nat) (base : Fin n → SubgroupPoint)
    (meaning : Nat → Jubjub.Affine) (agree : ∀ i : Fin n, affine (base i) = meaning i.val) :
    Represents (aggregate bits n base) (((List.range n).map fun i => segment bits i • meaning i).sum) := by
  induction n with
  | zero => exact neutral_represents
  | succ n ih =>
    have last : affine (base (Fin.last n)) = meaning n := agree (Fin.last n)
    rw [aggregate, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← last, ← segmentScalar_eq]
    exact plus_represents (ih _ (fun i => agree i.castSucc)) (scaled_represents _ _)

theorem hashPoint_refines (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint)
    (meaning : Nat → Jubjub.Affine) (agree : ∀ i, affine (base i) = meaning i.val) :
    hashPoint bits base = (ofAffine (pointSpec bits meaning)).val :=
  normalize_refines (aggregate_refines bits _ base meaning agree)

theorem hash_refines (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint)
    (meaning : Nat → Jubjub.Affine) (agree : ∀ i, affine (base i) = meaning i.val) :
    hash bits base = Jubjub.ofField (pointSpec bits meaning).x := by
  unfold hash
  rw [hashPoint_refines bits base meaning agree]
  exact Fin.ext (Nat.mod_eq_of_lt (pointSpec bits meaning).x.val_lt)

theorem commit_refines (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint)
    (meaning : Nat → Jubjub.Affine) (agree : ∀ i, affine (base i) = meaning i.val)
    (r : SubgroupPoint) (k : Int) :
    commit bits base r k = (ofAffine (commitSpec bits meaning (affine r) k)).val :=
  normalize_refines (plus_represents (aggregate_refines bits _ base meaning agree) (scaled_represents r k))

theorem sum_killed (bits : BitVec width) (n : Nat) (base : Nat → Jubjub.Affine)
    (h : ∀ i < n, Int.ofNat jubjubR • base i = 0) :
    Int.ofNat jubjubR • (((List.range n).map fun i => segment bits i • base i).sum) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, smul_add,
      ih (fun i hi => h i (by omega)), List.map_singleton, List.sum_singleton,
      scale_killed (h n (by omega)), add_zero]

theorem hashPoint_subgroup (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint) :
    Coordinates.group.InSubgroup (hashPoint bits base) := by
  let meaning i := if h : i < segmentCount width then affine (base ⟨i,h⟩) else 0
  have agree (i : Fin (segmentCount width)) : affine (base i) = meaning i.val := by simp [meaning, i.isLt]
  exact normalized_subgroup (aggregate_refines bits _ base meaning agree)
    (sum_killed bits _ meaning (fun i h => by simpa [meaning, h] using affine_killed (base ⟨i,h⟩)))

theorem commit_subgroup (bits : BitVec width) (base : Fin (segmentCount width) → SubgroupPoint)
    (r : SubgroupPoint) (k : Int) : Coordinates.group.InSubgroup (commit bits base r k) := by
  let meaning i := if h : i < segmentCount width then affine (base ⟨i,h⟩) else 0
  have agree (i : Fin (segmentCount width)) : affine (base i) = meaning i.val := by simp [meaning, i.isLt]
  exact normalized_subgroup (plus_represents (aggregate_refines bits _ base meaning agree) (scaled_represents r k))
    (by rw [smul_add, sum_killed bits _ meaning (fun i h => by simpa [meaning, h] using affine_killed (base ⟨i,h⟩)),
      scale_killed (affine_killed r), add_zero])

theorem runSegments_eq (lookup : Nat → Except Error SubgroupPoint) (bits : BitVec width) (n : Nat)
    (base : Fin n → SubgroupPoint) (found : ∀ i : Fin n, lookup i.val = .ok (base i)) :
    runSegments lookup bits n = .ok (aggregate bits n base) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have last : lookup n = .ok (base (Fin.last n)) := found (Fin.last n)
    simp only [runSegments, aggregate, ih _ (fun i => found i.castSucc), last, bind, Except.bind,
      pure, Except.pure]

theorem run_refines (lookup : Generator) (req : Request) (positive : 0 < req.width)
    (budget : segmentCount req.width ≤ req.budget) (bound : segmentCount req.width ≤ 2^32)
    (base : Fin (segmentCount req.width) → SubgroupPoint)
    (found : ∀ i : Fin (segmentCount req.width), lookup req.domain ⟨i.val, Nat.lt_of_lt_of_le i.isLt bound⟩ = some (base i))
    (meaning : Nat → Jubjub.Affine) (agree : ∀ i : Fin (segmentCount req.width), affine (base i) = meaning i.val) :
    run lookup req = .ok (ofAffine (pointSpec req.bits meaning)).val := by
  unfold run
  simp only [Nat.ne_of_gt positive, not_lt_of_ge budget, not_lt_of_ge bound, ite_false,
    pure, Except.pure]
  rw [runSegments_eq _ _ _ base (fun i => by
    simp only [Nat.lt_of_lt_of_le i.isLt bound, dite_true, found i])]
  change Except.ok (hashPoint req.bits base) = _
  rw [hashPoint_refines req.bits base meaning agree]

end Zcash.Primitives.Pedersen
