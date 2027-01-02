module

public import Zcash.Pools.Sprout.Circuit.Wire
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Sapling (Fr)
open Sapling.Circuit (bit readBit readBit_bit)
open Sapling.Circuit.R1CS
open Sapling.Circuit.GadgetRows (one term wire eval_append eval_nil)

namespace Bit

-- These finite case analyses are deliberately bounded.
local macro "bit_cases" : tactic => `(tactic| (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> (try cases ‹Bool›))

/-- Boolean semantics of the archived dedicated SHA-256 gates. -/
def choose (a b c : Bool) : Bool := (a && b) ^^ (!a && c)
def majority (a b c : Bool) : Bool := (a && b) ^^ (a && c) ^^ (b && c)

def andRow (a b : Bit) (z : Var) : Constraint := ⟨a.lc, b.lc, wire z⟩

def xorRow (a b z : Var) : Constraint :=
  ⟨[term a, term a], wire b, [term a, term b, term z (-1)]⟩

def chRow (a b c : Bit) (z : Var) : Constraint :=
  ⟨b.lc ++ c.scale (-1), a.lc, wire z ++ c.scale (-1)⟩

def majRow (a b c bc : Bit) (z : Var) : Constraint :=
  ⟨bc.lc ++ bc.lc ++ b.scale (-1) ++ c.scale (-1), a.lc, bc.lc ++ [term z (-1)]⟩

def andGate (a b : Bit) : Program Bit :=
  allocRow (fun get => a.read get && b.read get) (andRow a b)

def xorGate (a b : Var) : Program Bit :=
  allocRow (fun get => readBit (get a) ^^ readBit (get b)) (xorRow a b)

def chGate (a b c : Bit) : Program Bit :=
  allocRow (fun get => choose (a.read get) (b.read get) (c.read get)) (chRow a b c)

def invert (p : Program Bit) : Program Bit := p >>= fun z => pure z.not

/-- Bellman normalizes mixed polarity to positive-first before allocating,
    and interprets the returned wire negatively in that case. -/
def xor : Bit → Bit → Program Bit
  | .literal false, b => pure b
  | a, .literal false => pure a
  | .literal true, b => pure b.not
  | a, .literal true => pure a.not
  | .positive a, .negative b => invert (xorGate a b)
  | .negative a, .positive b => invert (xorGate b a)
  | .positive a, .positive b | .negative a, .negative b => xorGate a b

/-- In a mixed pair the positive operand becomes the A side of the row. -/
def and : Bit → Bit → Program Bit
  | .literal false, _ | _, .literal false => pure (.literal false)
  | .literal true, b => pure b
  | a, .literal true => pure a
  | a@(.negative _), b@(.positive _) => andGate b a
  | a, b => andGate a b

def or (a b : Bit) : Program Bit := invert (a.not.and b.not)

/-- The order of the constant cases is significant. In particular with a
    literal true selector and two allocated operands the source emits a row. -/
def ch : Bit → Bit → Bit → Program Bit
  | .literal a, .literal b, .literal c => pure (.literal (choose a b c))
  | .literal false, _, c => pure c
  | a, .literal false, c => a.not.and c
  | a, b, .literal false => a.and b
  | a, b, .literal true => invert (a.and b.not)
  | a, .literal true, c => invert (a.not.and c.not)
  | a, b, c => chGate a b c

def majGate (a b c : Bit) : Program Bit := do
  let z ← allocAux (fun get => bit (majority (a.read get) (b.read get) (c.read get)))
  let bc ← b.and c
  emit (majRow a b c bc z)
  pure (.positive z)

/-- In the non-folded case the result is allocated *before* `b ∧ c`, but
    the constraint for `b ∧ c` precedes the final majority constraint. -/
def maj : Bit → Bit → Bit → Program Bit
  | .literal a, .literal b, .literal c => pure (.literal (majority a b c))
  | .literal false, b, c => b.and c
  | a, .literal false, c => a.and c
  | a, b, .literal false => a.and b
  | a, b, .literal true => invert (a.not.and b.not)
  | a, .literal true, c => invert (a.not.and c.not)
  | .literal true, b, c => invert (b.not.and c.not)
  | a, b, c => majGate a b c

private def Matches (f : Lookup → Bool) (z : Bit) (get : Lookup) : Prop :=
  z.Valid get ∧ z.read get = f get

private theorem positive_match (f : Lookup → Bool) (get : Lookup) (z : Var) :
    Matches f (.positive z) get ↔ get z = bit (f get) := by
  constructor
  · rintro ⟨hv, he⟩
    exact hv.trans (congrArg bit he)
  · intro h
    simp [Matches, Valid, h]

private theorem operands2 {s : Build} {p q : Lookup} {a b : Bit} (h : s.Agrees p q)
    (ha : a.InBounds s) (hb : b.InBounds s) : (a.Valid p ∧ b.Valid p) → a.Valid q ∧ b.Valid q :=
  fun hv => ⟨(valid_agrees h ha).mp hv.1, (valid_agrees h hb).mp hv.2⟩

private theorem operands3 {s : Build} {p q : Lookup} {a b c : Bit} (h : s.Agrees p q)
    (ha : a.InBounds s) (hb : b.InBounds s) (hc : c.InBounds s) :
    (a.Valid p ∧ b.Valid p ∧ c.Valid p) → a.Valid q ∧ b.Valid q ∧ c.Valid q :=
  fun hv => ⟨(valid_agrees h ha).mp hv.1, operands2 h hb hc hv.2⟩

private theorem gate_verified (s : Build) (f : Lookup → Bool) (row : Var → Constraint)
    (pre : Lookup → Prop)
    (scope : s.system.WellFormed → let t := s.pushAux (fun get => bit (f get))
      (row (.aux s.auxCount)).InBounds t.primaryCount t.auxCount)
    (stable : ∀ get next, s.Agrees get next → pre get → pre next ∧ f get = f next)
    (spec : ∀ get, get one = 1 → pre get →
      ((row (.aux s.auxCount)).Holds get ↔ get (.aux s.auxCount) = bit (f get))) :
    Program.Verified s (allocRow f row) pre (Matches f) := by
  apply allocRow_verified s f row pre _ scope
  · intro get h1 hp hr
    exact (positive_match ..).mpr ((spec get h1 hp).mp hr)
  · intro get next h1 hag hp hz
    obtain ⟨hn, he⟩ := stable get next hag hp
    rw [he] at hz
    exact ⟨(spec next h1 hn).mpr hz, (positive_match ..).mpr hz⟩

private theorem andGate_verified (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s) :
    Program.Verified s (andGate a b) (fun get => a.Valid get ∧ b.Valid get)
      (Matches fun get => a.read get && b.read get) := by
  apply gate_verified
  · intro hw
    let f get := bit (a.read get && b.read get)
    let t := s.pushAux f
    have ext := s.extends_pushAux f
    have h1 := ext.inBounds (show s.InBounds one from hw.1)
    exact ⟨a.lc_inBounds t h1 (ha.mono ext), b.lc_inBounds t h1 (hb.mono ext),
      by simp [andRow, LC.InBounds, Var.InBounds, Build.pushAux]⟩
  · exact fun _ _ h hp => ⟨operands2 h ha hb hp, by rw [read_agrees h ha, read_agrees h hb]⟩
  · intro get h1 hp
    have ea : a.eval get = bit (a.read get) := hp.1
    have eb : b.eval get = bit (b.read get) := hp.2
    simpa only [andRow, Constraint.Holds, eval_lc _ _ h1, ea, eb,
      LC.eval_cons, eval_nil, one_mul, add_zero] using
      Sapling.Circuit.and_row (a.read get) (b.read get) (get (.aux s.auxCount))

private theorem xorGate_verified (s : Build) (a b : Var) (ha : s.InBounds a) (hb : s.InBounds b) :
    Program.Verified s (xorGate a b) (fun get => (positive a).Valid get ∧ (positive b).Valid get)
      (Matches fun get => readBit (get a) ^^ readBit (get b)) := by
  apply gate_verified
  · intro _
    let f (get : Lookup) := bit (readBit (get a) ^^ readBit (get b))
    have he := s.extends_pushAux f
    have ht (v : Var) (hv : s.InBounds v) := he.inBounds hv
    have hz : (s.pushAux f).InBounds (.aux s.auxCount) := Nat.lt_succ_self _
    exact ⟨by simpa [xorRow, LC.InBounds] using ht a ha,
      by simpa [xorRow, LC.InBounds] using ht b hb,
      by simpa [xorRow, LC.InBounds, or_imp, forall_and] using And.intro (ht a ha) (And.intro (ht b hb) hz)⟩
  · exact fun _ _ h hp => ⟨operands2 h (b := positive b) (a := positive a) ha hb hp,
      by rw [h a ha, h b hb]⟩
  · intro get _ hp
    have va : get a = bit (readBit (get a)) := hp.1
    have vb : get b = bit (readBit (get b)) := hp.2
    simpa only [xorRow, Constraint.Holds, LC.eval_cons, eval_nil, one_mul, neg_one_mul, add_zero,
      ← va, ← vb, two_mul, sub_eq_add_neg, add_assoc] using
      Sapling.Circuit.xor_row (readBit (get a)) (readBit (get b)) (get (.aux s.auxCount))

private theorem ch_equation (a b c : Bool) (z : Fr) :
    (bit b - bit c) * bit a = z - bit c ↔ z = bit (choose a b c) := by
  cases a <;> cases b <;> cases c <;> simp [bit, choose] <;> constructor <;> intro h <;>
    first | linear_combination h | linear_combination -h

private theorem chGate_verified (s : Build) (a b c : Bit)
    (ha : a.InBounds s) (hb : b.InBounds s) (hc : c.InBounds s) :
    Program.Verified s (chGate a b c) (fun get => a.Valid get ∧ b.Valid get ∧ c.Valid get)
      (Matches fun get => choose (a.read get) (b.read get) (c.read get)) := by
  apply gate_verified
  · intro hw
    let f get := bit (choose (a.read get) (b.read get) (c.read get))
    let t := s.pushAux f
    have e := s.extends_pushAux f
    have h1 := e.inBounds (show s.InBounds one from hw.1)
    have cs := c.scale_inBounds t (-1) h1 (hc.mono e)
    have bs := b.lc_inBounds t h1 (hb.mono e)
    have as := a.lc_inBounds t h1 (ha.mono e)
    have zs : (wire (.aux s.auxCount)).InBounds t.primaryCount t.auxCount := by
      simp [LC.InBounds, t, Build.pushAux, Var.InBounds]
    exact ⟨fun u hu => (List.mem_append.mp hu).elim (bs u) (cs u), as,
      fun u hu => (List.mem_append.mp hu).elim (zs u) (cs u)⟩
  · exact fun _ _ h hp => ⟨operands3 h ha hb hc hp,
      by rw [read_agrees h ha, read_agrees h hb, read_agrees h hc]⟩
  · intro get h1 hp
    have ea : a.eval get = bit (a.read get) := hp.1
    have eb : b.eval get = bit (b.read get) := hp.2.1
    have ec : c.eval get = bit (c.read get) := hp.2.2
    simpa only [chRow, Constraint.Holds, eval_append, eval_lc _ _ h1, eval_scale _ _ _ h1,
      LC.eval_cons, eval_nil, one_mul, neg_one_mul, add_zero, ea, eb, ec, sub_eq_add_neg] using
        ch_equation (a.read get) (b.read get) (c.read get) (get (.aux s.auxCount))

private theorem invert_verified {s : Build} {p : Program Bit} {pre : Lookup → Prop} {f : Lookup → Bool}
    (h : Program.Verified s p pre (Matches f)) :
    Program.Verified s (invert p) pre (Matches fun get => !f get) :=
  h.bind (Program.Verified.pure fun get hg => ⟨not_valid.mpr hg.1, by rw [read_not, hg.2]⟩)

private theorem invert_inBounds {s : Build} {p : Program Bit}
    (h : (p.run s).1.InBounds (p.run s).2) : ((invert p).run s).1.InBounds ((invert p).run s).2 :=
  not_inBounds.mpr h

private theorem invert_shape {p : Program Bit} (h : Program.ShapeEq p p) :
    Program.ShapeEq (invert p) (invert p) := h.bind fun z => Program.ShapeEq.pure z.not

private theorem invert_primaryCount (s : Build) (p : Program Bit)
    (h : (p.run s).2.primaryCount = s.primaryCount) :
    ((invert p).run s).2.primaryCount = s.primaryCount := h

@[simp] theorem and_primaryCount (s : Build) (a b : Bit) :
    ((a.and b).run s).2.primaryCount = s.primaryCount := by
  cases a <;> cases b <;> bit_cases <;> rfl

@[simp] theorem xor_primaryCount (s : Build) (a b : Bit) :
    ((a.xor b).run s).2.primaryCount = s.primaryCount := by
  cases a <;> cases b <;> bit_cases <;> rfl

@[simp] theorem or_primaryCount (s : Build) (a b : Bit) :
    ((a.or b).run s).2.primaryCount = s.primaryCount := invert_primaryCount _ _ (and_primaryCount ..)

@[simp] theorem ch_primaryCount (s : Build) (a b c : Bit) :
    ((a.ch b c).run s).2.primaryCount = s.primaryCount := by
  cases a <;> cases b <;> cases c <;> bit_cases <;> rfl

@[simp] theorem maj_primaryCount (s : Build) (a b c : Bit) :
    ((a.maj b c).run s).2.primaryCount = s.primaryCount := by
  cases a <;> cases b <;> cases c <;> bit_cases <;> rfl

theorem and_inBounds (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s) :
    ((a.and b).run s).1.InBounds ((a.and b).run s).2 := by
  cases a <;> cases b <;> bit_cases <;> simp only [and, Program.run_pure]
  all_goals first | exact ha | exact hb | exact allocRow_inBounds s _ _

theorem and_shape (a b : Bit) : Program.ShapeEq (a.and b) (a.and b) := by
  cases a <;> cases b <;> bit_cases <;> simp only [and]
  all_goals first | exact Program.ShapeEq.pure _ | exact allocRow_shape _ _ _

theorem and_verified (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s) :
    Program.Verified s (a.and b) (fun get => a.Valid get ∧ b.Valid get)
      (fun z get => z.Valid get ∧ z.read get = (a.read get && b.read get)) := by
  cases a <;> cases b <;> bit_cases <;> simp only [and]
  all_goals first
    | exact Program.Verified.pure fun get hp =>
        ⟨by first | exact hp.1 | exact hp.2, by simp⟩
    | exact andGate_verified s _ _ ha hb
    | apply Program.Verified.mono (andGate_verified s _ _ hb ha)
      · exact fun _ hp => ⟨hp.2, hp.1⟩
      · exact fun _ _ hz => ⟨hz.1, by rw [hz.2, Bool.and_comm]⟩

theorem xor_inBounds (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s) :
    ((a.xor b).run s).1.InBounds ((a.xor b).run s).2 := by
  cases a <;> cases b <;> bit_cases <;> simp only [xor, invert, Program.run_bind,
    Program.run_pure, not_inBounds]
  all_goals first | exact ha | exact hb | exact allocRow_inBounds s _ _

theorem xor_shape (a b : Bit) : Program.ShapeEq (a.xor b) (a.xor b) := by
  cases a <;> cases b <;> bit_cases <;> simp only [xor]
  all_goals first
    | exact Program.ShapeEq.pure _
    | exact allocRow_shape _ _ _
    | exact invert_shape (allocRow_shape _ _ _)

private theorem readBit_ite (x : Fr) : readBit x = if x = 1 then true else false := by
  by_cases h : x = 1 <;> simp [readBit, h]

theorem xor_verified (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s) :
    Program.Verified s (a.xor b) (fun get => a.Valid get ∧ b.Valid get)
      (fun z get => z.Valid get ∧ z.read get = (a.read get ^^ b.read get)) := by
  cases a <;> cases b <;> bit_cases <;> simp only [xor]
  all_goals first
    | exact Program.Verified.pure fun get hp =>
        ⟨by first | exact hp.1 | exact hp.2 | exact literal_valid _ _ |
          exact not_valid.mpr hp.1 | exact not_valid.mpr hp.2, by simp⟩
    | exact xorGate_verified s _ _ ha hb
    | refine (xorGate_verified s _ _ ha hb).mono ?_ ?_
      · exact fun _ hp => ⟨not_valid.mp hp.1, not_valid.mp hp.2⟩
      · intro _ _ hz
        refine ⟨hz.1, ?_⟩
        rw [hz.2]
        simp only [read, readBit_ite]
        repeat' first | rfl | split
    | refine (invert_verified (xorGate_verified s _ _ ha hb)).mono ?_ ?_
      · exact fun _ hp => ⟨hp.1, not_valid.mp hp.2⟩
      · intro _ _ hz
        refine ⟨hz.1, ?_⟩
        rw [hz.2]
        simp only [read, readBit_ite]
        repeat' first | rfl | split
    | refine (invert_verified (xorGate_verified s _ _ hb ha)).mono ?_ ?_
      · exact fun _ hp => ⟨hp.2, not_valid.mp hp.1⟩
      · intro _ _ hz
        refine ⟨hz.1, ?_⟩
        rw [hz.2]
        simp only [read, readBit_ite]
        repeat' first | rfl | split

theorem or_inBounds (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s) :
    ((a.or b).run s).1.InBounds ((a.or b).run s).2 :=
  invert_inBounds (and_inBounds s a.not b.not (not_inBounds.mpr ha) (not_inBounds.mpr hb))

theorem or_shape (a b : Bit) : Program.ShapeEq (a.or b) (a.or b) := invert_shape (and_shape a.not b.not)

private theorem fold_and (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s)
    {pre : Lookup → Prop} {f : Lookup → Bool}
    (valid : ∀ get, pre get → a.Valid get ∧ b.Valid get)
    (value : ∀ get, (a.read get && b.read get) = f get) :
    Program.Verified s (a.and b) pre (Matches f) :=
  (and_verified s a b ha hb).mono valid (fun _ get h => ⟨h.1, h.2.trans (value get)⟩)

private theorem fold_not_and (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s)
    {pre : Lookup → Prop} {f : Lookup → Bool}
    (valid : ∀ get, pre get → a.Valid get ∧ b.Valid get)
    (value : ∀ get, (!(a.read get && b.read get)) = f get) :
    Program.Verified s (invert (a.and b)) pre (Matches f) :=
  (invert_verified (and_verified s a b ha hb)).mono valid
    (fun _ get h => ⟨h.1, h.2.trans (value get)⟩)

theorem or_verified (s : Build) (a b : Bit) (ha : a.InBounds s) (hb : b.InBounds s) :
    Program.Verified s (a.or b) (fun get => a.Valid get ∧ b.Valid get)
      (fun z get => z.Valid get ∧ z.read get = (a.read get || b.read get)) := by
  apply fold_not_and s a.not b.not (not_inBounds.mpr ha) (not_inBounds.mpr hb)
  · exact fun _ hp => ⟨not_valid.mpr hp.1, not_valid.mpr hp.2⟩
  · intro get
    rw [read_not, read_not]
    cases a.read get <;> cases b.read get <;> rfl

theorem ch_inBounds (s : Build) (a b c : Bit) (ha : a.InBounds s) (hb : b.InBounds s) (hc : c.InBounds s) :
    ((a.ch b c).run s).1.InBounds ((a.ch b c).run s).2 := by
  cases a <;> cases b <;> cases c <;> bit_cases <;> simp only [ch, Program.run_pure]
  all_goals first
    | exact hc
    | trivial
    | exact allocRow_inBounds s _ _

theorem ch_shape (a b c : Bit) : Program.ShapeEq (a.ch b c) (a.ch b c) := by
  cases a <;> cases b <;> cases c <;> bit_cases <;> simp only [ch]
  all_goals first
    | exact Program.ShapeEq.pure _
    | exact allocRow_shape _ _ _
    | exact invert_shape (and_shape _ _)

set_option maxHeartbeats 500000 in
theorem ch_verified (s : Build) (a b c : Bit)
    (ha : a.InBounds s) (hb : b.InBounds s) (hc : c.InBounds s) :
    Program.Verified s (a.ch b c) (fun get => a.Valid get ∧ b.Valid get ∧ c.Valid get)
      (fun z get => z.Valid get ∧ z.read get = choose (a.read get) (b.read get) (c.read get)) := by
  cases a <;> cases b <;> cases c <;> bit_cases <;> simp only [ch]
  all_goals first
    | exact chGate_verified s _ _ _ ha hb hc
    | exact Program.Verified.pure fun get hp =>
        ⟨by first | exact literal_valid _ _ | exact hp.2.2, by simp [choose]⟩
    | apply fold_and
    | apply fold_not_and
  all_goals first
    | exact ha | exact hb | exact hc
    | intro get hp
      constructor <;> first
        | exact hp.1 | exact hp.2.1 | exact hp.2.2
        | exact not_valid.mpr hp.1 | exact not_valid.mpr hp.2.1 | exact not_valid.mpr hp.2.2
    | intro get
      simp only [not, read, choose, readBit_ite]
      repeat' first | rfl | split

private theorem majority_equation (a b c : Bool) (z : Fr) :
    (2 * bit (b && c) - bit b - bit c) * bit a = bit (b && c) - z ↔
      z = bit (majority a b c) := by
  cases a <;> cases b <;> cases c <;> simp [bit, majority] <;> constructor <;> intro h <;>
    first | linear_combination h | linear_combination -h

private theorem majRow_holds (get : Lookup) (h1 : get one = 1) (a b c bc : Bit) (z : Var)
    (ha : a.Valid get) (hb : b.Valid get) (hc : c.Valid get)
    (hbc : Matches (fun get => b.read get && c.read get) bc get) :
    (majRow a b c bc z).Holds get ↔ get z = bit (majority (a.read get) (b.read get) (c.read get)) := by
  have ea : a.eval get = bit (a.read get) := ha
  have eb : b.eval get = bit (b.read get) := hb
  have ec : c.eval get = bit (c.read get) := hc
  have eqbc : bc.eval get = bit (b.read get && c.read get) := hbc.1.trans (congrArg bit hbc.2)
  simpa only [majRow, Constraint.Holds, eval_append, eval_lc _ _ h1, eval_scale _ _ _ h1,
    ea, eb, ec, eqbc, LC.eval_cons, eval_nil, neg_one_mul, add_zero, two_mul, sub_eq_add_neg] using
    majority_equation (a.read get) (b.read get) (c.read get) (get z)

private theorem append_bounds {s : Build} {a b : LC}
    (ha : a.InBounds s.primaryCount s.auxCount) (hb : b.InBounds s.primaryCount s.auxCount) :
    (a ++ b).InBounds s.primaryCount s.auxCount :=
  fun t ht => (List.mem_append.mp ht).elim (ha t) (hb t)

private theorem majRow_scope (s : Build) (a b c bc : Bit) (z : Var)
    (h1 : s.InBounds one) (ha : a.InBounds s) (hb : b.InBounds s) (hc : c.InBounds s)
    (hbc : bc.InBounds s) (hz : s.InBounds z) :
    (majRow a b c bc z).InBounds s.primaryCount s.auxCount := by
  have hh := bc.lc_inBounds s h1 hbc
  exact ⟨append_bounds (append_bounds (append_bounds hh hh) (b.scale_inBounds s (-1) h1 hb))
      (c.scale_inBounds s (-1) h1 hc), a.lc_inBounds s h1 ha,
    append_bounds hh (by simpa [LC.InBounds] using hz)⟩

private theorem majGate_verified (s : Build) (a b c : Bit)
    (ha : a.InBounds s) (hb : b.InBounds s) (hc : c.InBounds s) :
    Program.Verified s (majGate a b c) (fun get => a.Valid get ∧ b.Valid get ∧ c.Valid get)
      (Matches fun get => majority (a.read get) (b.read get) (c.read get)) := by
  let f (get : Lookup) := majority (a.read get) (b.read get) (c.read get)
  let t := s.pushAux (fun get => bit (f get))
  let z := Var.aux s.auxCount
  let bc := ((b.and c).run t).1
  let u := ((b.and c).run t).2
  let r := majRow a b c bc z
  have e : s.Extends t := s.extends_pushAux _
  have fit (hs : s.Fits) : t.Fits := Build.fits_pushAux hs _
  have step := and_verified t b c (hb.mono e) (hc.mono e)
  have ex : s.Extends u := e.trans step.extends fit
  have iz : t.InBounds z := Nat.lt_succ_self _
  have uwf (hs : s.system.WellFormed) : u.system.WellFormed :=
    step.scoped (Build.scoped_pushAux hs _)
  have rscope (hs : s.system.WellFormed) : r.InBounds u.primaryCount u.auxCount := by
    exact majRow_scope u a b c bc z (uwf hs).1 (ha.mono ex) (hb.mono ex) (hc.mono ex)
      (and_inBounds t b c (hb.mono e) (hc.mono e)) (step.extends.inBounds iz)
  refine ⟨ex.trans (u.extends_pushRow r) (step.fits ∘ fit), step.fits ∘ fit,
    fun hw => Build.scoped_pushRow (uwf hw) (rscope hw), ?_, ?_⟩
  · intro get h1 hr hp
    obtain ⟨hu, hr⟩ := (Build.rowsHold_pushRow u r get).mp hr
    exact (positive_match f get z).mpr ((majRow_holds get h1 a b c bc z hp.1 hp.2.1 hp.2.2
      (step.sound get h1 hu hp.2)).mp hr)
  · intro hw hs hr hp
    have ht := fit hs
    have htrows := (Build.rows_agree (e.agrees hs) hw).mp hr
    have htpre := operands3 (e.agrees hs) ha hb hc hp
    obtain ⟨hu, hurows, hbc⟩ := step.complete (Build.scoped_pushAux hw _) ht htrows htpre.2
    have hag := ex.agrees hs
    have hupre := operands3 hag ha hb hc hp
    have hz : u.assignment.get z = bit (f u.assignment.get) := by
      rw [← step.extends.agrees ht z iz, Build.get_pushAux hs]
      unfold f
      rw [read_agrees hag ha, read_agrees hag hb, read_agrees hag hc]
    have hr' : r.Holds u.assignment.get :=
      (majRow_holds u.assignment.get hu.one a b c bc z hupre.1 hupre.2.1 hupre.2.2 hbc).mpr hz
    exact ⟨hu, (Build.rowsHold_pushRow u r _).mpr ⟨hurows, hr'⟩, (positive_match f _ z).mpr hz⟩

private theorem majGate_shape (a b c : Bit) : Program.ShapeEq (majGate a b c) (majGate a b c) :=
  (Program.ShapeEq.allocAux _ _).bind fun z => (and_shape b c).bind fun bc =>
    (Program.ShapeEq.emit (majRow a b c bc z)).bind fun _ => Program.ShapeEq.pure (positive z)

theorem maj_inBounds (s : Build) (a b c : Bit) (ha : a.InBounds s) (hb : b.InBounds s) (hc : c.InBounds s) :
    ((a.maj b c).run s).1.InBounds ((a.maj b c).run s).2 := by
  cases a <;> cases b <;> cases c <;> bit_cases <;>
    simp only [maj, majGate, and, andGate, not, invert, Program.run_bind, Program.run_pure,
      Program.run_emit, Program.run_allocAux, run_allocRow, InBounds, Build.pushRow, Build.pushAux,
      Build.InBounds, Var.InBounds, Nat.lt_succ_self]
  all_goals first | exact ha | exact hb | exact hc | omega

set_option maxHeartbeats 600000 in
theorem maj_shape (a b c : Bit) : Program.ShapeEq (a.maj b c) (a.maj b c) := by
  cases a <;> cases b <;> cases c <;> bit_cases <;> simp only [maj]
  all_goals first
    | exact Program.ShapeEq.pure _
    | exact majGate_shape _ _ _
    | exact and_shape _ _
    | exact invert_shape (and_shape _ _)

set_option maxHeartbeats 500000 in
theorem maj_verified (s : Build) (a b c : Bit)
    (ha : a.InBounds s) (hb : b.InBounds s) (hc : c.InBounds s) :
    Program.Verified s (a.maj b c) (fun get => a.Valid get ∧ b.Valid get ∧ c.Valid get)
      (fun z get => z.Valid get ∧ z.read get = majority (a.read get) (b.read get) (c.read get)) := by
  cases a <;> cases b <;> cases c <;> bit_cases <;> simp only [maj]
  all_goals first
    | exact majGate_verified s _ _ _ ha hb hc
    | exact Program.Verified.pure fun get _ => ⟨literal_valid _ _, rfl⟩
    | apply fold_and
    | apply fold_not_and
  all_goals first
    | exact ha | exact hb | exact hc
    | intro get hp
      constructor <;> first
        | exact hp.1 | exact hp.2.1 | exact hp.2.2
        | exact not_valid.mpr hp.1 | exact not_valid.mpr hp.2.1 | exact not_valid.mpr hp.2.2
    | intro get
      simp only [not, read, majority, readBit_ite]
      repeat' first | rfl | split

inductive EqualityError where
  | inconsistentConstants
  deriving DecidableEq, Repr

/-- Bellman's equality assertion has no allocation. Two disagreeing
    constants fail synthesis rather than appending an unsatisfiable row. -/
def equalityRow : Bit → Bit → Except EqualityError (Option Constraint)
  | .literal a, .literal b => if a = b then .ok none else .error .inconsistentConstants
  | .literal true, b | b, .literal true =>
    .ok (some ⟨[], [], wire one ++ b.scale (-1)⟩)
  | .literal false, b | b, .literal false => .ok (some ⟨[], [], b.lc⟩)
  | a, b => .ok (some ⟨[], [], a.lc ++ b.scale (-1)⟩)

def enforceEqual (a b : Bit) : Except EqualityError (Program Unit) :=
  (equalityRow a b).map (fun r => r.elim (pure ()) emit)

theorem equalityRow_iff (a b : Bit) (get : Lookup) (h1 : get one = 1) {r : Option Constraint}
    (hr : equalityRow a b = .ok r) :
    r.elim True (Constraint.Holds get) ↔ a.eval get = b.eval get := by
  cases a <;> cases b <;> bit_cases <;> simp [equalityRow] at hr <;> subst r
  all_goals
    simp [Constraint.Holds, eval_append, eval_lc _ _ h1, eval_scale _ _ _ h1,
      h1, bit, eq_comm, ← sub_eq_add_neg, sub_eq_zero]
  all_goals
    constructor <;> intro he <;> first | linear_combination he | linear_combination -he

theorem enforceEqual_sound (s : Build) (a b : Bit) {p : Program Unit}
    (hp : a.enforceEqual b = .ok p) (get : Lookup) (h1 : get one = 1)
    (hr : (p.run s).2.RowsHold get) : a.eval get = b.eval get := by
  unfold enforceEqual at hp
  cases h : equalityRow a b with
  | error e => simp [h, Except.map] at hp
  | ok r =>
    cases r with
    | none => exact (equalityRow_iff a b get h1 h).mp trivial
    | some row =>
      simp [h, Except.map, Option.elim] at hp
      subst p
      exact (equalityRow_iff a b get h1 h).mp ((Build.rowsHold_pushRow ..).mp hr).2

end Bit

end Zcash.Pools.Sprout.Circuit
