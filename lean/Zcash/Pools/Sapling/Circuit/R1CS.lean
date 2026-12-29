module

public import Zcash.Pools.Sapling.CircuitInputs

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit.R1CS

/-- The two namespaces in Bellman's index type. Only `.primary 0` is the
    distinguished constant-one wire. -/
inductive Var where
  | primary (index : Nat)
  | aux (index : Nat)
  deriving DecidableEq, Repr

def Var.InBounds (primaryCount auxCount : Nat) : Var → Prop
  | .primary i => i < primaryCount
  | .aux i => i < auxCount

instance (p n : Nat) (v : Var) : Decidable (v.InBounds p n) :=
  match v with
  | .primary i => inferInstanceAs (Decidable (i < p))
  | .aux i => inferInstanceAs (Decidable (i < n))

structure Term where
  var : Var
  coeff : Fr
  deriving DecidableEq

/-- Keep the recorder's ordered terms as-is, including duplicates and zeros. -/
abbrev LC := List Term

namespace LC

def eval (lookup : Var → Fr) (lc : LC) : Fr :=
  lc.foldl (fun acc t => acc + t.coeff * lookup t.var) 0

def InBounds (primaryCount auxCount : Nat) (lc : LC) : Prop :=
  ∀ t ∈ lc, t.var.InBounds primaryCount auxCount

def checkBounds (primaryCount auxCount : Nat) (lc : LC) : Bool :=
  lc.all fun t => decide (t.var.InBounds primaryCount auxCount)

@[simp] theorem checkBounds_eq_true (p n : Nat) (lc : LC) :
    lc.checkBounds p n = true ↔ lc.InBounds p n := by
  simp [checkBounds, InBounds]

@[simp] theorem eval_cons (lookup : Var → Fr) (t : Term) (lc : LC) :
    eval lookup (t :: lc) = t.coeff * lookup t.var + eval lookup lc := by
  have step (items : LC) (init : Fr) :
      items.foldl (fun acc t => acc + t.coeff * lookup t.var) init =
        init + items.foldl (fun acc t => acc + t.coeff * lookup t.var) 0 := by
    induction items generalizing init with
    | nil => simp
    | cons h rest ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + h.coeff * lookup h.var), ih (h.coeff * lookup h.var), add_assoc]
  simpa only [eval, List.foldl_cons, zero_add] using step lc (t.coeff * lookup t.var)

end LC

structure Constraint where
  a : LC
  b : LC
  c : LC
  deriving DecidableEq

namespace Constraint

def Holds (lookup : Var → Fr) (row : Constraint) : Prop :=
  row.a.eval lookup * row.b.eval lookup = row.c.eval lookup

instance (lookup : Var → Fr) (row : Constraint) : Decidable (row.Holds lookup) :=
  inferInstanceAs (Decidable (_ = _))

def InBounds (p n : Nat) (row : Constraint) : Prop :=
  row.a.InBounds p n ∧ row.b.InBounds p n ∧ row.c.InBounds p n

def checkBounds (p n : Nat) (row : Constraint) : Bool :=
  row.a.checkBounds p n && row.b.checkBounds p n && row.c.checkBounds p n

@[simp] theorem checkBounds_eq_true (p n : Nat) (row : Constraint) :
    row.checkBounds p n = true ↔ row.InBounds p n := by
  simp [checkBounds, InBounds, and_assoc]

end Constraint

structure System where
  primaryCount : Nat
  auxCount : Nat
  rows : List Constraint
  deriving DecidableEq

namespace System

def WellFormed (system : System) : Prop :=
  0 < system.primaryCount ∧
  ∀ row ∈ system.rows, row.InBounds system.primaryCount system.auxCount

def checkBounds (system : System) : Bool :=
  decide (0 < system.primaryCount) &&
    system.rows.all (Constraint.checkBounds system.primaryCount system.auxCount)

@[simp] theorem checkBounds_eq_true (system : System) :
    system.checkBounds = true ↔ system.WellFormed := by
  simp [checkBounds, WellFormed]

end System

/-- Arrays support random access to the actual numbered wires. In particular,
    checking a full Spend assignment must not scan the witness for each term. -/
structure Assignment where
  primary : Array Fr
  aux : Array Fr
  deriving DecidableEq

namespace Assignment

/-- Total lookup for evaluation; `Fits` and the row bounds ensure that no
    accepted constraint ever uses the out-of-bounds default. -/
def get (assignment : Assignment) : Var → Fr
  | .primary i => assignment.primary[i]?.getD 0
  | .aux i => assignment.aux[i]?.getD 0

def Fits (assignment : Assignment) (system : System) : Prop :=
  assignment.primary.size = system.primaryCount ∧
  assignment.aux.size = system.auxCount ∧ assignment.primary[0]? = some 1

instance (assignment : Assignment) (system : System) : Decidable (assignment.Fits system) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Exactly the assigned primary vector, including the one in slot zero. -/
def publicInputs (assignment : Assignment) : List Fr := assignment.primary.toList

/-- Assemble the sole leading one with the exact selected SDK explicit queue,
    independently of the size or generation method of the auxiliary vector. -/
def forInput (kind : SaplingCircuitKind) (input : kind.Inputs) (aux : Array Fr) : Assignment :=
  ⟨(kind.primary input).toArray, aux⟩

@[simp] theorem publicInputs_forInput (kind : SaplingCircuitKind) (input : kind.Inputs)
    (aux : Array Fr) : (forInput kind input aux).publicInputs = kind.primary input := by
  simp [forInput, publicInputs]

end Assignment

/-- Satisfaction concerns arbitrary field assignments. It does not assert
    that they originate from a wallet/witness constructor or have semantic meaning. -/
def Satisfied (system : System) (assignment : Assignment) : Prop :=
  system.WellFormed ∧ assignment.Fits system ∧
    ∀ row ∈ system.rows, row.Holds assignment.get

def check (system : System) (assignment : Assignment) : Bool :=
  system.checkBounds && decide (assignment.Fits system) &&
    system.rows.all (fun row => decide (row.Holds assignment.get))

@[simp] theorem check_eq_true (system : System) (assignment : Assignment) :
    check system assignment = true ↔ Satisfied system assignment := by
  simp [check, Satisfied, and_assoc]

end Zcash.Pools.Sapling.Circuit.R1CS
