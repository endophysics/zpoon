module

public import Zcash.Pools.Sapling.Circuit.GadgetMul
public import Zcash.Pools.Sapling.Circuit.GadgetWindows

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.GadgetRows

open Statement Statement.Jubjub R1CS

/-- `lookup3_xy` precomputes the conjunction of the two high bits. A
    padded tail uses `Constant false`, allowing Bellman to skip allocation
    of the conjunction rather than asserting it on an extra witness. -/
inductive Selector where
  | wire : Var → Selector
  | constant : Bool → Selector

def Selector.lc (b : Selector) (c : Fr) : LC :=
  match b with
  | .wire b => [term b c]
  | .constant true => [term one c]
  | .constant false => []

def Selector.read (b : Selector) (σ : Var → Fr) : Bool :=
  match b with
  | .wire v => readBit (σ v)
  | .constant b => b

def Selector.Boolean (b : Selector) (σ : Var → Fr) : Prop :=
  match b with
  | .wire v => bit (readBit (σ v)) = σ v
  | .constant _ => True

theorem Selector.eval (b : Selector) (σ : Var → Fr) (h1 : σ one = 1) (c : Fr) (hb : b.Boolean σ) :
    (b.lc c).eval σ = c * bit (b.read σ) := by
  cases b with
  | wire v => simp [Selector.lc, Selector.read, show bit (readBit (σ v)) = σ v from hb]
  | constant b => cases b <;> simp [Selector.lc, Selector.read, bit, h1]

def lookupAnd (b c : Selector) (pre : Var) : Selector × List Constraint :=
  match b, c with
  | .constant false, _ | _, .constant false => (.constant false, [])
  | .constant true, c => (c, [])
  | b, .constant true => (b, [])
  | .wire b, .wire c => (.wire pre, [⟨wire b, wire c, wire pre⟩])

theorem lookupAnd_reads (b c : Selector) (pre : Var) (σ : Var → Fr) (hb : b.Boolean σ) (hc : c.Boolean σ)
    (h : Holds σ (lookupAnd b c pre).2) :
    (lookupAnd b c pre).1.Boolean σ ∧ (lookupAnd b c pre).1.read σ = (b.read σ && c.read σ) := by
  cases b with
  | constant b =>
    cases c with
    | constant c => cases b <;> cases c <;> simp [lookupAnd, Selector.Boolean, Selector.read]
    | wire c => cases b <;> simp_all [lookupAnd, Selector.Boolean, Selector.read]
  | wire b =>
    cases c with
    | constant c => cases c <;> simp_all [lookupAnd, Selector.Boolean, Selector.read]
    | wire c =>
      change bit (readBit (σ b)) = σ b at hb
      change bit (readBit (σ c)) = σ c at hc
      simp only [lookupAnd, holds_single, Constraint.Holds, LC.eval_cons, eval_nil, one_mul, add_zero] at h
      rw [← hb, ← hc] at h
      have e := (and_row ..).mp h
      simp [lookupAnd, Selector.Boolean, Selector.read, e]

/-- Linear form for a two-bit subtable in the same term order as Bellman. -/
def windowLC (b c pre : Selector) (t0 t1 t2 t3 : Fr) : LC :=
  [term one t0] ++ b.lc (t1 - t0) ++ c.lc (t2 - t0) ++ pre.lc (t3 - t2 - t1 + t0)

theorem eval_windowLC (σ : Var → Fr) (h1 : σ one = 1) (b c pre : Selector)
    (bB : b.Boolean σ) (cB : c.Boolean σ) (preB : pre.Boolean σ) (t0 t1 t2 t3 : Fr) :
    (windowLC b c pre t0 t1 t2 t3).eval σ =
      window2 t0 t1 t2 t3 (bit (b.read σ)) (bit (c.read σ)) (bit (pre.read σ)) := by
  simp [windowLC, eval_append, Selector.eval _ _ h1 _ bB, Selector.eval _ _ h1 _ cB,
    Selector.eval _ _ h1 _ preB, window2, h1, add_assoc]

def lookupCoordinate (table : Fin 8 → Fr) (a b c pre : Selector) (out : Var) : Constraint :=
  ⟨windowLC b c pre (table 1 - table 0) (table 3 - table 2) (table 5 - table 4) (table 7 - table 6),
   a.lc 1,
   wire out ++ [term one (-table 0)] ++ b.lc (-(table 2 - table 0)) ++
     c.lc (-(table 4 - table 0)) ++ pre.lc (-(table 6 - table 4 - table 2 + table 0))⟩

def windowIndex (a b c : Bool) : Fin 8 :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat, by cases a <;> cases b <;> cases c <;> decide⟩

theorem lookupCoordinate_iff (σ : Var → Fr) (h1 : σ one = 1) (table : Fin 8 → Fr)
    (a b c pre : Selector) (aB : a.Boolean σ) (bB : b.Boolean σ) (cB : c.Boolean σ) (preB : pre.Boolean σ)
    (preEq : pre.read σ = (b.read σ && c.read σ)) (out : Var) :
    (lookupCoordinate table a b c pre out).Holds σ ↔
      σ out = table (windowIndex (a.read σ) (b.read σ) (c.read σ)) := by
  simp only [lookupCoordinate, Constraint.Holds, eval_windowLC σ h1 b c pre bB cB preB,
    Selector.eval _ _ h1 _ aB, preEq, eval_append, LC.eval_cons, eval_nil, one_mul, h1,
    mul_one, add_zero, Selector.eval _ _ h1 _ bB, Selector.eval _ _ h1 _ cB, Selector.eval _ _ h1 _ preB]
  have he : σ out + -table 0 + -(table 2 - table 0) * bit (b.read σ) +
      -(table 4 - table 0) * bit (c.read σ) +
      -(table 6 - table 4 - table 2 + table 0) * bit (pre.read σ) =
    σ out - window2 (table 0) (table 2) (table 4) (table 6)
      (bit (b.read σ)) (bit (c.read σ)) (bit (pre.read σ)) := by unfold window2; ring
  rw [preEq] at he
  rw [he, window3_row]
  simp only [window2_eq]
  generalize a.read σ = av
  generalize b.read σ = bv
  generalize c.read σ = cv
  cases av <;> cases bv <;> cases cv <;> simp [windowIndex]

def lookupRows (table : Fin 8 → Affine) (a b c : Selector) (out : XY) (pre : Var) : List Constraint :=
  let (sel, preRows) := lookupAnd b c pre
  preRows ++ [lookupCoordinate (fun i => (table i).x) a b c sel out.x,
    lookupCoordinate (fun i => (table i).y) a b c sel out.y]

theorem lookupReads (σ : Var → Fr) (h1 : σ one = 1) (table : Fin 8 → Affine)
    (a b c : Selector) (aB : a.Boolean σ) (bB : b.Boolean σ) (cB : c.Boolean σ)
    (out : XY) (pre : Var) (h : Holds σ (lookupRows table a b c out pre)) :
    Reads σ out (table (windowIndex (a.read σ) (b.read σ) (c.read σ))) := by
  simp only [lookupRows, holds_append, holds_cons, holds_nil, and_true] at h
  have p := lookupAnd_reads b c pre σ bB cB h.1
  exact ⟨(lookupCoordinate_iff σ h1 _ a b c _ aB bB cB p.1 p.2 _).mp h.2.1,
    (lookupCoordinate_iff σ h1 _ a b c _ aB bB cB p.1 p.2 _).mp h.2.2⟩

structure TripleBits where
  a : Selector
  b : Selector
  c : Selector

def TripleBits.digit (t : TripleBits) (σ : Var → Fr) : Fin 8 :=
  windowIndex (t.a.read σ) (t.b.read σ) (t.c.read σ)

def TripleBits.Boolean (t : TripleBits) (σ : Var → Fr) : Prop :=
  t.a.Boolean σ ∧ t.b.Boolean σ ∧ t.c.Boolean σ

def groupBits : List Var → List TripleBits
  | [] => []
  | [a] => [⟨.wire a, .constant false, .constant false⟩]
  | [a,b] => [⟨.wire a, .wire b, .constant false⟩]
  | a :: b :: c :: rest => ⟨.wire a, .wire b, .wire c⟩ :: groupBits rest

theorem groupBits_value (σ : Var → Fr) (ws : List Var) :
    windowValue ((groupBits ws).map (·.digit σ)) = bitsNat (ws.map (readBit ∘ σ)) := by
  fun_induction groupBits ws
  case case4 a b c rest ih =>
    simp only [List.map_cons, windowValue, Function.comp_apply, bitsNat]
    rw [ih]
    simp only [TripleBits.digit, windowIndex, Selector.read]
    ring
  all_goals
    simp only [List.map_cons, List.map_nil, windowValue, TripleBits.digit, windowIndex,
      Selector.read, Function.comp_apply, bitsNat, show false.toNat = 0 by rfl, Nat.mul_zero, Nat.add_zero]

theorem groupBits_bool (σ : Var → Fr) (ws : List Var) (h : ∀ b ∈ ws, bit (readBit (σ b)) = σ b) :
    ∀ t ∈ groupBits ws, t.Boolean σ := by
  fun_induction groupBits ws <;> simp_all [TripleBits.Boolean, Selector.Boolean]

/-- All entries are fetched in the independent affine group. The optional
    precomputed conjunction allocates the third local wire. -/
def fixedLookup (base : Affine) (idx : Nat) (t : TripleBits) : List Constraint :=
  let table : Vector Affine 8 := Vector.ofFn fun k => k.val • base
  lookupRows (fun i => table[i.val]) t.a t.b t.c (adjacentPair idx) (.aux (idx+2))

def fixedAfter (idx : Nat) (t : TripleBits) : Nat :=
  idx + 2 + (lookupAnd t.b t.c (.aux (idx+2))).2.length

def fixedTailRows (base : Affine) (idx : Nat) (acc : XY) : List TripleBits → List Constraint
  | [] => []
  | t :: ts =>
    let next := fixedAfter idx t
    let out := adjacentPair (next+4)
    fixedLookup base idx t ++ add acc (adjacentPair idx) out
      (.aux next) (.aux (next+1)) (.aux (next+2)) (.aux (next+3)) ++
      fixedTailRows ((8 : Nat) • base) (next+6) out ts

def fixedTailOut (idx : Nat) (acc : XY) : List TripleBits → XY
  | [] => acc
  | t :: ts =>
    let next := fixedAfter idx t
    fixedTailOut (next+6) (adjacentPair (next+4)) ts

def fixedRows (base : Affine) (idx : Nat) : List TripleBits → List Constraint
  | [] => []
  | t :: ts => fixedLookup base idx t ++ fixedTailRows ((8 : Nat) • base) (fixedAfter idx t) (adjacentPair idx) ts

def fixedOut (idx : Nat) : List TripleBits → XY
  | [] => adjacentPair idx
  | t :: ts => fixedTailOut (fixedAfter idx t) (adjacentPair idx) ts

theorem fixedLookup_reads (σ : Var → Fr) (h1 : σ one = 1) (base : Affine) (idx : Nat) (t : TripleBits)
    (ht : t.Boolean σ) (h : Holds σ (fixedLookup base idx t)) :
    Reads σ (adjacentPair idx) ((t.digit σ).val • base) := by
  have e := lookupReads σ h1 _ t.a t.b t.c ht.1 ht.2.1 ht.2.2 _ _ h
  simpa only [Vector.getElem_ofFn, TripleBits.digit] using e

theorem fixedTail_reads (σ : Var → Fr) (h1 : σ one = 1) (ts : List TripleBits) {idx : Nat} {acc : XY}
    {base p : Affine} (hp : Reads σ acc p) (ht : ∀ t ∈ ts, t.Boolean σ)
    (h : Holds σ (fixedTailRows base idx acc ts)) :
    Reads σ (fixedTailOut idx acc ts) (p + windowValue (ts.map (·.digit σ)) • base) := by
  induction ts generalizing idx acc base p with
  | nil => simpa [windowValue, fixedTailOut] using hp
  | cons t ts ih =>
    simp only [fixedTailRows, holds_append] at h
    have rd := fixedLookup_reads σ h1 _ _ _ (ht _ List.mem_cons_self) h.1.1
    have ha := add_reads σ h1 hp rd h.1.2
    have e := ih ha (fun t ht' => ht t (List.mem_cons_of_mem _ ht')) h.2
    simpa only [fixedTailOut, List.map_cons, windowValue, add_nsmul, smul_smul,
      Nat.mul_comm (windowValue (ts.map (·.digit σ))) 8, add_assoc] using e

theorem fixed_reads (σ : Var → Fr) (h1 : σ one = 1) (t : TripleBits) (ts : List TripleBits) {idx : Nat}
    {base : Affine} (ht : ∀ t' ∈ t :: ts, t'.Boolean σ)
    (h : Holds σ (fixedRows base idx (t :: ts))) :
    Reads σ (fixedOut idx (t :: ts)) (windowValue ((t :: ts).map (·.digit σ)) • base) := by
  simp only [fixedRows, holds_append] at h
  have rd := fixedLookup_reads σ h1 _ _ _ (ht _ List.mem_cons_self) h.1
  have e := fixedTail_reads σ h1 ts rd (fun t ht' => ht t (List.mem_cons_of_mem _ ht')) h.2
  simpa only [fixedOut, List.map_cons, windowValue, add_nsmul, smul_smul,
    Nat.mul_comm (windowValue (ts.map (·.digit σ))) 8] using e

theorem fixed_bits_reads (σ : Var → Fr) (h1 : σ one = 1) (ws : List Var) (hne : ws ≠ [])
    {idx : Nat} {base : Affine} (hb : ∀ b ∈ ws, bit (readBit (σ b)) = σ b)
    (h : Holds σ (fixedRows base idx (groupBits ws))) :
    Reads σ (fixedOut idx (groupBits ws)) (bitsNat (ws.map (readBit ∘ σ)) • base) := by
  have ne : groupBits ws ≠ [] := by
    intro eq
    fun_cases groupBits ws <;> simp_all [groupBits]
  obtain ⟨t, ts, eq⟩ := List.ne_nil_iff_exists_cons.mp ne
  rw [← groupBits_value, eq]
  exact fixed_reads σ h1 t ts (eq ▸ groupBits_bool σ ws hb) (eq ▸ h)

end Zcash.Pools.Sapling.Circuit.GadgetRows
