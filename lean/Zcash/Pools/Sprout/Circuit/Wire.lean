module

public import Zcash.Pools.Sprout.Circuit.Program

@[expose] public section

namespace Zcash.Pools.Sprout.Circuit

open Sapling (Fr)
open Sapling.Circuit (bit readBit readBit_bit)
open Sapling.Circuit.R1CS
open Sapling.Circuit.GadgetRows (one term wire)

/-- Bellman's `Constant`, `Is`, and `Not`, retaining a negation as an
    interpretation of an existing wire, not an allocation. -/
inductive Bit where
  | literal (v : Bool)
  | positive (var : Var)
  | negative (var : Var)
  deriving DecidableEq, Repr

namespace Bit

@[simp] def not : Bit → Bit
  | .literal v => .literal (!v)
  | .positive v => .negative v
  | .negative v => .positive v

def scale (c : Fr) : Bit → LC
  | .literal false => []
  | .literal true => [term one c]
  | .positive v => [term v c]
  | .negative v => [term one c, term v (-c)]

abbrev lc (b : Bit) : LC := b.scale 1

@[simp] def eval (get : Lookup) : Bit → Fr
  | .literal v => bit v
  | .positive v => get v
  | .negative v => 1 - get v

@[simp] def read (get : Lookup) : Bit → Bool
  | .literal v => v
  | .positive v => readBit (get v)
  | .negative v => !readBit (get v)

def Valid (get : Lookup) (b : Bit) : Prop := b.eval get = bit (b.read get)

@[simp] def InBounds (s : Build) : Bit → Prop
  | .literal _ => True
  | .positive v | .negative v => s.InBounds v

@[simp] theorem literal_valid (get : Lookup) (b : Bool) : (literal b).Valid get := rfl

@[simp] theorem not_not (b : Bit) : b.not.not = b := by cases b <;> simp

@[simp] theorem read_not (get : Lookup) (b : Bit) : b.not.read get = !b.read get := by
  cases b <;> simp

@[simp] theorem eval_not (get : Lookup) (b : Bit) : b.not.eval get = 1 - b.eval get := by
  cases b with
  | literal v => cases v <;> simp [bit]
  | positive _ => rfl
  | negative _ => simp

@[simp] theorem not_valid {get : Lookup} {b : Bit} : b.not.Valid get ↔ b.Valid get := by
  unfold Valid
  rw [eval_not, read_not]
  have hb (v : Bool) : bit (!v) = 1 - bit v := by cases v <;> simp [bit]
  rw [hb]
  constructor
  · intro h
    simpa using congrArg (fun x : Fr => 1 - x) h
  · exact congrArg (fun x : Fr => 1 - x)

@[simp] theorem not_inBounds {s : Build} {b : Bit} : b.not.InBounds s ↔ b.InBounds s := by
  cases b <;> simp

theorem InBounds.mono {s t : Build} {b : Bit} (hb : b.InBounds s) (h : s.Extends t) : b.InBounds t := by
  cases b
  · trivial
  · exact h.inBounds hb
  · exact h.inBounds hb

theorem eval_agrees {s : Build} {p q : Lookup} {b : Bit} (h : s.Agrees p q) (hb : b.InBounds s) :
    b.eval p = b.eval q := by
  cases b
  · rfl
  · exact h _ hb
  · simp [h _ hb]

theorem read_agrees {s : Build} {p q : Lookup} {b : Bit} (h : s.Agrees p q) (hb : b.InBounds s) :
    b.read p = b.read q := by
  cases b
  · rfl
  · simp [h _ hb]
  · simp [h _ hb]

theorem valid_agrees {s : Build} {p q : Lookup} {b : Bit} (h : s.Agrees p q) (hb : b.InBounds s) :
    b.Valid p ↔ b.Valid q := by
  unfold Valid
  rw [eval_agrees h hb, read_agrees h hb]

theorem eval_scale (b : Bit) (c : Fr) (get : Lookup) (h1 : get (.primary 0) = 1) :
    (b.scale c).eval get = c * b.eval get := by
  cases b with
  | literal v => cases v <;> simp [scale, bit, h1]
  | positive _ => simp [scale]
  | negative _ => simp [scale, h1, sub_eq_add_neg, mul_add]

theorem eval_lc (b : Bit) (get : Lookup) (h1 : get (.primary 0) = 1) :
    b.lc.eval get = b.eval get := by simpa using b.eval_scale 1 get h1

theorem scale_inBounds (b : Bit) (s : Build) (c : Fr) (h1 : s.InBounds (.primary 0))
    (hb : b.InBounds s) : (b.scale c).InBounds s.primaryCount s.auxCount := by
  cases b with
  | literal v => cases v <;> simp [scale, LC.InBounds, h1]
  | positive _ => simpa [scale, LC.InBounds] using hb
  | negative _ => simpa [scale, LC.InBounds, or_imp, forall_and, h1] using hb

theorem lc_inBounds (b : Bit) (s : Build) (h1 : s.InBounds (.primary 0))
    (hb : b.InBounds s) : b.lc.InBounds s.primaryCount s.auxCount := b.scale_inBounds s 1 h1 hb

/-- Allocate the result first, then append exactly one row. -/
def allocRow (value : Lookup → Bool) (row : Var → Constraint) : Program Bit := do
  let v ← allocAux (fun get => bit (value get))
  emit (row v)
  pure (.positive v)

@[simp] theorem run_allocRow (s : Build) (value : Lookup → Bool) (row : Var → Constraint) :
    (allocRow value row).run s = (.positive (.aux s.auxCount),
      (s.pushAux (fun get => bit (value get))).pushRow (row (.aux s.auxCount))) := rfl

theorem allocRow_shape (f g : Lookup → Bool) (row : Var → Constraint) :
    Program.ShapeEq (allocRow f row) (allocRow g row) :=
  (Program.ShapeEq.allocAux _ _).bind fun v => (Program.ShapeEq.emit (row v)).bind fun _ =>
    Program.ShapeEq.pure (positive v)

theorem allocRow_inBounds (s : Build) (f : Lookup → Bool) (row : Var → Constraint) :
    ((allocRow f row).run s).1.InBounds ((allocRow f row).run s).2 := Nat.lt_succ_self _

theorem allocRow_read (s : Build) (f : Lookup → Bool) (row : Var → Constraint) (hs : s.Fits) :
    ((allocRow f row).run s).1.read ((allocRow f row).run s).2.assignment.get =
      f s.assignment.get := by
  change readBit ((s.pushAux (fun get => bit (f get))).assignment.get (.aux s.auxCount)) = _
  rw [Build.get_pushAux hs, readBit_bit]

theorem allocRow_verified (s : Build) (value : Lookup → Bool) (row : Var → Constraint)
    (pre : Lookup → Prop) (post : Bit → Lookup → Prop)
    (scope : s.system.WellFormed → let t := s.pushAux (fun get => bit (value get))
      (row (.aux s.auxCount)).InBounds t.primaryCount t.auxCount)
    (sound : ∀ get, get one = 1 → pre get → (row (.aux s.auxCount)).Holds get →
      post (.positive (.aux s.auxCount)) get)
    (complete : ∀ get next, next one = 1 → s.Agrees get next → pre get →
      next (.aux s.auxCount) = bit (value get) →
        (row (.aux s.auxCount)).Holds next ∧ post (.positive (.aux s.auxCount)) next) :
    Program.Verified s (allocRow value row) pre post := by
  let f (get : Lookup) := bit (value get)
  let t := s.pushAux f
  let r := row (.aux s.auxCount)
  have he := s.extends_pushAux f
  refine ⟨he.trans (t.extends_pushRow r) (Build.fits_pushAux · f), (Build.fits_pushAux · f),
    fun hw => Build.scoped_pushRow (Build.scoped_pushAux hw f) (scope hw), ?_, ?_⟩
  · intro get h1 hr hp
    exact sound get h1 hp ((Build.rowsHold_pushRow t r get).mp hr).2
  · intro hw hs hr hp
    have ht : t.Fits := Build.fits_pushAux hs f
    have hh := he.agrees hs
    have hold := complete _ _ ht.one hh hp (Build.get_pushAux hs f)
    have htrows := (Build.rows_agree hh hw).mp hr
    exact ⟨ht, (Build.rowsHold_pushRow t r _).mpr ⟨htrows, hold.1⟩, hold.2⟩

/-- Bellman's input Boolean allocation; witness values are not structural. -/
def alloc (value : Lookup → Bool) : Program Bit :=
  allocRow value Sapling.Circuit.GadgetRows.boolean

theorem alloc_shape (f g : Lookup → Bool) : Program.ShapeEq (alloc f) (alloc g) :=
  allocRow_shape f g Sapling.Circuit.GadgetRows.boolean

theorem alloc_inBounds (s : Build) (f : Lookup → Bool) :
    ((alloc f).run s).1.InBounds ((alloc f).run s).2 := allocRow_inBounds ..

@[simp] theorem alloc_primaryCount (s : Build) (f : Lookup → Bool) :
    ((alloc f).run s).2.primaryCount = s.primaryCount := rfl

theorem alloc_read (s : Build) (f : Lookup → Bool) (hs : s.Fits) :
    ((alloc f).run s).1.read ((alloc f).run s).2.assignment.get = f s.assignment.get :=
  allocRow_read s f _ hs

theorem alloc_verified (s : Build) (f : Lookup → Bool) :
    Program.Verified s (alloc f) (fun _ => True) (fun z get => z.Valid get) := by
  apply allocRow_verified
  · intro hw
    have h1 : s.InBounds one := hw.1
    have hx : (s.pushAux (fun get => bit (f get))).InBounds (.aux s.auxCount) := Nat.lt_succ_self _
    have ho := (s.extends_pushAux (fun get => bit (f get))).inBounds h1
    simp [Sapling.Circuit.GadgetRows.boolean, Constraint.InBounds, LC.InBounds, hx, ho, or_imp, forall_and]
  · intro get h1 _ h
    exact ((Sapling.Circuit.GadgetRows.boolean_holds get h1 _).mp h).symm
  · intro get next h1 _ _ hz
    rw [Sapling.Circuit.GadgetRows.boolean_holds next h1]
    simp [Valid, hz]

/-- Bellman's conditional allocation takes an underlying positive stop wire. -/
def allocConditionally (value : Lookup → Bool) (stop : Var) : Program Bit :=
  allocRow value (Sapling.Circuit.GadgetRows.conditionalBoolean stop)

theorem allocConditionally_shape (f g : Lookup → Bool) (stop : Var) :
    Program.ShapeEq (allocConditionally f stop) (allocConditionally g stop) :=
  allocRow_shape f g (Sapling.Circuit.GadgetRows.conditionalBoolean stop)

theorem allocConditionally_verified (s : Build) (f : Lookup → Bool) (stop : Var) (hb : s.InBounds stop) :
    Program.Verified s (allocConditionally f stop)
      (fun get => (positive stop).Valid get ∧ (readBit (get stop) = true → f get = false))
      (fun z get => z.Valid get ∧ (readBit (get stop) = true → z.read get = false)) := by
  apply allocRow_verified
  · intro hw
    let t := s.pushAux (fun get => bit (f get))
    let e := s.extends_pushAux (fun get => bit (f get))
    have h1 : t.InBounds one := e.inBounds hw.1
    have hs : t.InBounds stop := e.inBounds hb
    have hx : t.InBounds (.aux s.auxCount) := Nat.lt_succ_self _
    exact ⟨by simpa [Sapling.Circuit.GadgetRows.conditionalBoolean, LC.InBounds, or_imp, forall_and]
        using And.intro h1 (And.intro hs hx),
      by simpa [Sapling.Circuit.GadgetRows.conditionalBoolean, LC.InBounds] using hx,
      by simp [Sapling.Circuit.GadgetRows.conditionalBoolean, LC.InBounds]⟩
  · intro get h1 hp hr
    have h := (Sapling.Circuit.GadgetRows.conditional_boolean_holds get h1 stop _ hp.1.symm).mp hr
    exact ⟨h.1.symm, h.2⟩
  · intro get next h1 hag hp hz
    have hs : next stop = bit (readBit (next stop)) := by rw [← hag stop hb]; exact hp.1
    have hstop (h : readBit (next stop) = true) : f get = false := hp.2 (by rwa [hag stop hb])
    have hv : (positive (.aux s.auxCount)).Valid next := by simp [Valid, hz]
    have hc : readBit (next stop) = true → (positive (.aux s.auxCount)).read next = false := by
      intro h
      simpa only [read, hz, readBit_bit] using hstop h
    exact ⟨(Sapling.Circuit.GadgetRows.conditional_boolean_holds next h1 stop _ hs.symm).mpr
      ⟨hv.symm, hc⟩, hv, hc⟩

end Bit

end Zcash.Pools.Sprout.Circuit