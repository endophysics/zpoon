module

public import Zcash.Pools.Sapling.Circuit.R1CS

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.Blake

open R1CS

abbrev Lookup := Var → Fr

def one : Var := .primary 0

def scale (x : Fr) (lc : LC) : LC := lc.map fun t => ⟨t.var, x * t.coeff⟩

@[simp] theorem eval_nil (get : Lookup) : LC.eval get [] = 0 := rfl

@[simp] theorem eval_append (get : Lookup) (a b : LC) :
    LC.eval get (a ++ b) = LC.eval get a + LC.eval get b := by
  induction a with
  | nil => simp
  | cons t ts ih => simp [ih, add_assoc]

@[simp] theorem eval_scale (get : Lookup) (x : Fr) (a : LC) :
    LC.eval get (scale x a) = x * LC.eval get a := by
  induction a with
  | nil => simp [scale]
  | cons t ts ih =>
    change LC.eval get (⟨t.var, x * t.coeff⟩ :: scale x ts) = _
    simp [ih, mul_assoc, mul_add]

/-- One `MultiEq::enforce_equal` call. Width bounds both integer operands,
    not just the low 32 bits kept by `UInt32::addmany`. -/
structure Lane where
  width : Nat
  left : LC
  right : LC

def Lane.Bounded (get : Lookup) (e : Lane) : Prop :=
  ∃ l r : Nat, l < 2 ^ e.width ∧ r < 2 ^ e.width ∧
    e.left.eval get = (l : Fr) ∧ e.right.eval get = (r : Fr)

def Lane.Equal (get : Lookup) (e : Lane) : Prop := e.left.eval get = e.right.eval get

def width (lanes : List Lane) : Nat := (lanes.map Lane.width).sum

/-- Pack low lane first, retaining every term of Bellman's LC. -/
def pack (side : Lane → LC) : List Lane → LC
  | [] => []
  | e :: es => side e ++ scale ((2 : Fr) ^ e.width) (pack side es)

def packedRow (lanes : List Lane) : Constraint :=
  ⟨pack Lane.left lanes, [⟨one, 1⟩], pack Lane.right lanes⟩

private theorem pack_values (get : Lookup) (side : Lane → LC) (lanes : List Lane)
    (bounded : ∀ e ∈ lanes, ∃ n : Nat, n < 2 ^ e.width ∧ (side e).eval get = (n : Fr)) :
    ∃ n : Nat, n < 2 ^ width lanes ∧ (pack side lanes).eval get = (n : Fr) := by
  induction lanes with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons e es ih =>
    obtain ⟨a, ha, ea⟩ := bounded e (by simp)
    obtain ⟨b, hb, eb⟩ := ih (fun x hx => bounded x (List.mem_cons_of_mem _ hx))
    refine ⟨a + 2 ^ e.width * b, ?_, ?_⟩
    · have h := Nat.mul_le_mul_left (2 ^ e.width) (show b + 1 ≤ 2 ^ width es by omega)
      simp only [width, List.map_cons, List.sum_cons, pow_add]
      change _ < 2 ^ e.width * 2 ^ width es
      rw [Nat.mul_add, Nat.mul_one] at h
      omega
    · simp [pack, ea, eb]

private theorem fr_cast_injective_bounded {a b : Nat}
    (ha : a < Statement.jubjubQ) (hb : b < Statement.jubjubQ)
    (h : (a : Fr) = (b : Fr)) : a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h

private theorem group_small {n : Nat} (h : n < 254) : 2 ^ n < Statement.jubjubQ :=
  (Nat.pow_le_pow_right (by decide : 2 > 0) h.le).trans_lt (by decide)

/-- Bellman flushes *before* admitting a lane when `bits_used + num_bits ≥ 254`.
    Under that strict bound the single Fr row is equivalent to all lane
    equalities in both directions. No wraparound or cross-lane carry is possible. -/
theorem packedRow_iff (get : Lookup) (hOne : get one = 1) (lanes : List Lane)
    (cap : width lanes < 254) (bounded : ∀ e ∈ lanes, e.Bounded get) :
    (packedRow lanes).Holds get ↔ ∀ e ∈ lanes, e.Equal get := by
  have atOne : ∀ es : List Lane, (packedRow es).Holds get ↔
      (pack Lane.left es).eval get = (pack Lane.right es).eval get := by
    intro es
    simp [packedRow, Constraint.Holds, hOne]
  simp only [atOne]
  induction lanes with
  | nil => simp [pack]
  | cons e es ih =>
    have boundsTail (x : Lane) (hx : x ∈ es) := bounded x (List.mem_cons_of_mem _ hx)
    have capTail : width es < 254 := by
      change e.width + width es < 254 at cap
      omega
    obtain ⟨a, b, ha, hb, ea, eb⟩ := bounded e (by simp)
    obtain ⟨l, hl, el⟩ := pack_values get Lane.left es fun x hx => by
      obtain ⟨l, _, hl, _, el, _⟩ := boundsTail x hx
      exact ⟨l, hl, el⟩
    obtain ⟨r, hr, er⟩ := pack_values get Lane.right es fun x hx => by
      obtain ⟨_, r, _, hr, _, er⟩ := boundsTail x hx
      exact ⟨r, hr, er⟩
    constructor
    · intro h
      have mixed : a + 2 ^ e.width * l = b + 2 ^ e.width * r := by
        apply fr_cast_injective_bounded
        · apply Nat.lt_trans _ (group_small cap)
          change _ < 2 ^ (e.width + width es)
          rw [pow_add]
          have h := Nat.mul_le_mul_left (2 ^ e.width) (show l + 1 ≤ 2 ^ width es by omega)
          rw [Nat.mul_add, Nat.mul_one] at h
          omega
        · apply Nat.lt_trans _ (group_small cap)
          change _ < 2 ^ (e.width + width es)
          rw [pow_add]
          have h := Nat.mul_le_mul_left (2 ^ e.width) (show r + 1 ≤ 2 ^ width es by omega)
          rw [Nat.mul_add, Nat.mul_one] at h
          omega
        · simpa [pack, ea, eb, el, er] using h
      have firstEq : a = b := by
        have g := congrArg (· % (2 ^ e.width)) mixed
        change (a + 2 ^ e.width * l) % (2 ^ e.width) = (b + 2 ^ e.width * r) % (2 ^ e.width) at g
        rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt hb] at g
      have restEq : l = r := by
        have g := congrArg (· / (2 ^ e.width)) mixed
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_div_left _ _ (by positivity),
          Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.zero_add, Nat.zero_add] at g
        exact g
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ea.trans (firstEq ▸ eb).symm
      · exact (ih capTail boundsTail).mp (el.trans (restEq ▸ er).symm) x hx
    · intro h
      have firstEq := h e (by simp)
      have restEq := (ih capTail boundsTail).mpr fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [pack, eval_append, eval_scale, ← restEq, Lane.Equal] at firstEq ⊢
      rw [firstEq]

theorem packedRow_of_equal (get : Lookup) (hOne : get one = 1) (lanes : List Lane)
    (h : ∀ e ∈ lanes, e.Equal get) : (packedRow lanes).Holds get := by
  have eq : ∀ es : List Lane, (∀ e ∈ es, e.Equal get) →
      (pack Lane.left es).eval get = (pack Lane.right es).eval get := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e es ih =>
      intro he
      have head : e.left.eval get = e.right.eval get := he e (by simp)
      simp [pack, head, ih (fun x hx => he x (List.mem_cons_of_mem _ hx))]
  simpa [packedRow, Constraint.Holds, hOne] using eq lanes h

end Zcash.Pools.Sapling.Circuit.Blake
