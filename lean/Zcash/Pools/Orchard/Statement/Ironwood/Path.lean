module

public import Zcash.Pools.Orchard.Statement.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.Statement.Ironwood

open Zcash.Pools.Orchard.Statement

/-- The left and right decompositions are integers, not field elements.
The side bit identifies the child continuing the path from the leaf. -/
structure Trail where
  left : Nat → Nat
  right : Nat → Nat
  side : Nat → Bool

namespace Trail

def position (t : Trail) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (t.side start).toNat + 2 * t.position (start + 1) n

theorem position_lt (t : Trail) (start n : Nat) : t.position start n < 2 ^ n := by
  induction n generalizing start with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have := ih (start + 1)
    rw [position, Nat.pow_succ]
    cases t.side start <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

def siblings (t : Trail) (start : Nat) : Nat → List BaseField
  | 0 => []
  | n + 1 => baseOfNat (if t.side start then t.left start else t.right start) ::
      t.siblings (start + 1) n

@[simp] theorem siblings_length (t : Trail) (start n : Nat) :
    (t.siblings start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp only [siblings, List.length_cons, ih]

def path (t : Trail) : MerklePath :=
  ⟨t.siblings 0 32, t.siblings_length 0 32, UInt32.ofNat (t.position 0 32)⟩

/-- Exactly the per-layer implication needed from the partial Sinsemilla
operation. No condition on the next node is imposed when it is undefined. -/
def Step (t : Trail) (p : Primitives) (nodes : Nat → BaseField) (i : Nat) : Prop :=
  ∃ a b : ScalarBits, a.val = t.left i ∧ b.val = t.right i ∧
    (if t.side i then baseOfNat b.val else baseOfNat a.val) = nodes i ∧
    (p.merkleCRH i a b = 0 ∨ p.merkleCRH i a b = nodes (i + 1))

private theorem walk {t : Trail} {p : Primitives} {nodes : Nat → BaseField}
    {start n : Nat} (steps : ∀ i, start ≤ i → i < start + n → t.Step p nodes i) :
    MerkleWalk p true (t.position start n) start (nodes start)
      (t.siblings start n) (nodes (start + n)) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a, b, ha, hb, node, next⟩ := steps start (Nat.le_refl _) (by omega)
    have tail := ih (start := start + 1) (fun i lo hi => steps i (by omega) (by omega))
    rw [show start + 1 + n = start + (n + 1) by omega] at tail
    rw [position, siblings, MerkleWalk]
    have div : ((t.side start).toNat + 2 * t.position (start + 1) n) / 2 =
        t.position (start + 1) n := by
      cases t.side start <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    have proceed : (true = true ∧ p.merkleCRH start a b = 0) ∨
        MerkleWalk p true (t.position (start + 1) n) (start + 1)
          (p.merkleCRH start a b) (t.siblings (start + 1) n) (nodes (start + (n + 1))) := by
      rcases next with zero | eq
      · exact .inl ⟨rfl, zero⟩
      · rw [eq]; exact .inr tail
    rw [div]
    cases side : t.side start with
    | false =>
      refine ⟨a, b, by simpa [side] using node, by simp [hb], ?_⟩
      simpa only [Bool.toNat_false, Nat.zero_add, Nat.mul_mod_right, ite_true] using proceed
    | true =>
      refine ⟨b, a, by simpa [side] using node, by simp [ha], ?_⟩
      have odd : (1 + 2 * t.position (start + 1) n) % 2 ≠ 0 := by omega
      simpa only [Bool.toNat_true, ite_eq_right odd] using proceed

theorem valid {t : Trail} {p : Primitives} {nodes : Nat → BaseField}
    (steps : ∀ i, i < 32 → t.Step p nodes i) : t.path.Valid p (nodes 0) (nodes 32) := by
  have pos : t.path.position.toNat = t.position 0 32 :=
    UInt32.toNat_ofNat_of_lt (t.position_lt 0 32)
  unfold MerklePath.Valid
  rw [pos]
  exact walk (t := t) (p := p) (nodes := nodes) (start := 0) (n := 32)
    (fun i _ hi => steps i hi)

end Trail
end Zcash.Pools.Orchard.Statement.Ironwood
