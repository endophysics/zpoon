module

import Zcash.Pools.Sapling.Circuit.BellmanQAP

namespace Tests.BellmanQAP

open Zcash.Pools.Sapling
open Circuit.R1CS Circuit.BellmanQAP

-- A small capture of 2x * y = 6, with a duplicated, nonzero term in A.
private def recorded (extra : Fr) : System :=
  ⟨2, 1, [⟨[⟨.primary 1, 1⟩, ⟨.primary 1, extra⟩], [⟨.aux 0, 1⟩], [⟨.primary 0, 6⟩]⟩,
    ⟨[⟨.primary 0, 1⟩], [], []⟩, ⟨[⟨.primary 1, 1⟩], [], []⟩]⟩

private def assigned : Assignment := ⟨#[1, 3], #[1]⟩

private theorem suffix (extra : Fr) : HasDensitySuffix (recorded extra) :=
  (checkDensitySuffix_eq_true _).mp rfl

private theorem capacity (extra : Fr) : Supported (stripDensity (recorded extra)) := by
  change Nat.clog 2 3 < 32
  decide

example : vanishing (stripDensity (recorded 1)) ∣ residual (stripDensity (recorded 1)) assigned :=
  ((recorded_satisfied_iff_dvd _ _ (suffix 1) (capacity 1)).mp
    ((check_eq_true _ _).mp (by decide))).2.2

-- Changing just the second occurrence of x makes the same assignment fail divisibility.
example : ¬ vanishing (stripDensity (recorded 2)) ∣ residual (stripDensity (recorded 2)) assigned := by
  intro h
  have hw : (recorded 2).WellFormed := (System.checkBounds_eq_true _).mp (by decide)
  have hf : assigned.Fits (recorded 2) := by decide
  have hr := (recorded_satisfied_iff_dvd _ _ (suffix 2) (capacity 2)).mpr ⟨hw, hf, h⟩
  exact (by decide : check (recorded 2) assigned ≠ true) ((check_eq_true _ _).mpr hr)

-- The input-density diagonal distinguishes the constant and explicit-input columns.
example :
    let s := stripDensity (recorded 1)
    ((columns s (.primary 0)).1.eval (node s 1), (columns s (.primary 1)).1.eval (node s 1),
     (columns s (.primary 0)).1.eval (node s 2), (columns s (.primary 1)).1.eval (node s 2)) =
      (1, 0, 0, 1) := by
  let s := stripDensity (recorded 1)
  have atNode (v : Var) {i : Nat} (hi : i < (recorded 1).rows.length) :
      (columns s v).1.eval (node s i) = coefficient (recorded 1).rows[i].a v :=
    congrArg Prod.fst (recorded_columns_eval_node (suffix 1) (capacity 1) v hi)
  dsimp only
  rw [atNode (.primary 0) (by decide : 1 < (recorded 1).rows.length),
    atNode (.primary 1) (by decide : 1 < (recorded 1).rows.length),
    atNode (.primary 0) (by decide : 2 < (recorded 1).rows.length),
    atNode (.primary 1) (by decide : 2 < (recorded 1).rows.length)]
  decide

-- Three captured rows use a four-point domain, with zero A/B/C at index three.
example (v : Var) :
    let s := stripDensity (recorded 1)
    ((columns s v).1.eval (node s 3), (columns s v).2.1.eval (node s 3),
      (columns s v).2.2.eval (node s 3)) = (0, 0, 0) := by
  let s := stripDensity (recorded 1)
  have hi : 3 ∈ indices s := Finset.mem_range.mpr (by decide)
  have hz : s.rows.length + s.primaryCount ≤ 3 := by decide
  dsimp only
  rw [columns_eval_node s (capacity 1) v hi, rowAt_padding hz]
  rfl

-- Inserting the density rows in the wrong order still gives tautologies, but cannot
-- be admitted as a capture of the selected Bellman layout.
example :
    let system := recorded 1
    checkDensitySuffix { system with rows := [system.rows[0]'(by decide), system.rows[2]'(by decide),
      system.rows[1]'(by decide)] } = false := by decide

-- The all-zero witness satisfies the polynomial equations but still lacks
-- the distinguished one: actual R1CS satisfaction must reject it.
private def wrongOne : Assignment := ⟨#[0, 0], #[0]⟩

example :
    (vanishing (stripDensity (recorded 1)) ∣ residual (stripDensity (recorded 1)) wrongOne) ∧
      ¬ Satisfied (recorded 1) wrongOne := by
  constructor
  · simp [residual, weightedColumns_eq, stripDensity, recorded, wrongOne, Assignment.get,
      Finset.sum_range_succ]
  · intro h
    exact (by decide : check (recorded 1) wrongOne ≠ true) ((check_eq_true _ _).mpr h)

end Tests.BellmanQAP
