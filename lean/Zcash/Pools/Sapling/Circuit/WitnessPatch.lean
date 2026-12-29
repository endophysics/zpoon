module

public import Zcash.Pools.Sapling.Circuit.System
public import Zcash.Pools.Sapling.Circuit.GadgetRows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.WitnessPatch

open R1CS

/-- Write a contiguous auxiliary region, keeping every primary slot and every
    other auxiliary slot unchanged. A fragment reads its input through the
    ambient valuation and emits only its own allocations. -/
def overlay (σ : Var → Fr) (first : Nat) (values : Array Fr) : Var → Fr
  | .primary j => σ (.primary j)
  | .aux j => if first ≤ j then (values[j - first]?).getD (σ (.aux j)) else σ (.aux j)

@[simp] theorem overlay_primary (σ : Var → Fr) (first : Nat) (values : Array Fr) (j : Nat) :
    overlay σ first values (.primary j) = σ (.primary j) := rfl

theorem overlay_aux_below (σ : Var → Fr) (first : Nat) (values : Array Fr) {j : Nat}
    (h : j < first) : overlay σ first values (.aux j) = σ (.aux j) := by
  simp [overlay, Nat.not_le_of_lt h]

theorem overlay_aux_above (σ : Var → Fr) (first : Nat) (values : Array Fr) {j : Nat}
    (h : first + values.size ≤ j) : overlay σ first values (.aux j) = σ (.aux j) := by
  simp [overlay, show first ≤ j by omega, Array.getElem?_eq_none (show values.size ≤ j - first by omega)]

theorem overlay_aux_inside (σ : Var → Fr) (first : Nat) (values : Array Fr) {j : Nat}
    (h₁ : first ≤ j) (h₂ : j < first + values.size) :
    overlay σ first values (.aux j) = values[j - first]'(by omega) := by
  simp [overlay, h₁, Array.getElem?_eq_getElem (show j - first < values.size by omega)]

@[simp] theorem overlay_empty (σ : Var → Fr) (first : Nat) : overlay σ first #[] = σ := by
  funext v
  cases v <;> simp [overlay]

/-- Two consecutive writes are equivalent to writing their concatenated
    allocations. This also fixes the semantics of zero-width patches. -/
theorem overlay_append (σ : Var → Fr) (first : Nat) (p q : Array Fr) :
    overlay σ first (p ++ q) = overlay (overlay σ first p) (first + p.size) q := by
  funext v
  cases v with
  | primary j => rfl
  | aux j =>
    by_cases h₁ : j < first
    · rw [overlay_aux_below _ _ _ h₁, overlay_aux_below _ _ _ (by omega), overlay_aux_below _ _ _ h₁]
    · by_cases h₂ : j < first + p.size
      · rw [overlay_aux_inside _ _ _ (by omega) (by simp; omega), overlay_aux_below _ _ _ h₂,
          overlay_aux_inside _ _ _ (by omega) h₂, Array.getElem_append_left (by omega)]
      · by_cases h₃ : j < first + p.size + q.size
        · rw [overlay_aux_inside _ _ _ (by omega) (by simp; omega),
            overlay_aux_inside _ _ _ (by omega) (by omega), Array.getElem_append_right (by omega)]
          congr 1
          omega
        · rw [overlay_aux_above _ _ _ (by simp; omega), overlay_aux_above _ _ _ (by omega),
            overlay_aux_above _ _ _ (by omega)]

/-- All input and output slots in a row are strictly before `limit`; primary
    slots are kept regardless of their number. -/
def Before (limit : Nat) : Var → Prop
  | .primary _ => True
  | .aux j => j < limit

@[simp] theorem before_primary (limit j : Nat) : Before limit (.primary j) := trivial

@[simp] theorem before_aux (limit j : Nat) : Before limit (.aux j) ↔ j < limit := Iff.rfl

def RowBefore (limit : Nat) (r : Constraint) : Prop :=
  (∀ t ∈ r.a, Before limit t.var) ∧ (∀ t ∈ r.b, Before limit t.var) ∧
    (∀ t ∈ r.c, Before limit t.var)

def RowsBefore (limit : Nat) (rows : List Constraint) : Prop := ∀ r ∈ rows, RowBefore limit r

theorem before_mono {lo hi : Nat} (h : lo ≤ hi) {v : Var} (hv : Before lo v) : Before hi v := by
  cases v with
  | primary _ => trivial
  | aux _ => exact Nat.lt_of_lt_of_le hv h

theorem rowsBefore_mono {lo hi : Nat} {rows : List Constraint} (h : lo ≤ hi)
    (hs : RowsBefore lo rows) : RowsBefore hi rows := by
  intro row hr
  obtain ⟨a, b, c⟩ := hs row hr
  exact ⟨fun t ht => before_mono h (a t ht), fun t ht => before_mono h (b t ht),
    fun t ht => before_mono h (c t ht)⟩

@[simp] theorem rowsBefore_nil (n : Nat) : RowsBefore n [] := by simp [RowsBefore]

@[simp] theorem rowsBefore_cons (n : Nat) (r : Constraint) (rs : List Constraint) :
    RowsBefore n (r :: rs) ↔ RowBefore n r ∧ RowsBefore n rs := by
  simp [RowsBefore, forall_eq_or_imp]

@[simp] theorem rowsBefore_append (n : Nat) (rs ss : List Constraint) :
    RowsBefore n (rs ++ ss) ↔ RowsBefore n rs ∧ RowsBefore n ss := by
  simp [RowsBefore, forall_and, or_imp]

theorem overlay_before (σ : Var → Fr) (first : Nat) (patch : Array Fr) {v : Var}
    (hv : Before first v) : overlay σ first patch v = σ v := by
  cases v with
  | primary _ => rfl
  | aux _ => exact overlay_aux_below _ _ _ hv

theorem overlay_row (σ : Var → Fr) (first : Nat) (patch : Array Fr) {row : Constraint}
    (h : RowBefore first row) : row.Holds (overlay σ first patch) ↔ row.Holds σ := by
  simp only [Constraint.Holds,
    LC.eval_congr_on _ _ _ (fun t ht => overlay_before σ first patch (h.1 t ht)),
    LC.eval_congr_on _ _ _ (fun t ht => overlay_before σ first patch (h.2.1 t ht)),
    LC.eval_congr_on _ _ _ (fun t ht => overlay_before σ first patch (h.2.2 t ht))]

theorem overlay_rows (σ : Var → Fr) (first : Nat) (patch : Array Fr) {rows : List Constraint}
    (h : RowsBefore first rows) :
    GadgetRows.Holds (overlay σ first patch) rows ↔ GadgetRows.Holds σ rows := by
  constructor <;> intro H row hr
  · exact (overlay_row σ first patch (h row hr)).mp (H row hr)
  · exact (overlay_row σ first patch (h row hr)).mpr (H row hr)

end Zcash.Pools.Sapling.Circuit.WitnessPatch
