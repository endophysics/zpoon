module

@[expose] public section

namespace Zcash.Accounting.PoolEffects

/-- The closed inventory of transaction-flow coordinates.  Its order is the
one used by checked schedules and never stands for an extensible registry. -/
inductive Coordinate where
  | transparent
  | sprout
  | sapling
  | orchard
  | ironwood
  deriving DecidableEq, BEq, Repr

namespace Coordinate

/-- Canonical checked-schedule order. -/
def all : List Coordinate := [.transparent, .sprout, .sapling, .orchard, .ironwood]

theorem all_exact : all = [.transparent, .sprout, .sapling, .orchard, .ironwood] := rfl

theorem all_complete (coordinate : Coordinate) : coordinate ∈ all := by
  cases coordinate <;> simp [all]

theorem all_nodup : all.Nodup := by
  decide

end Coordinate

/-- A named product keeps all existing coordinates present even when a value is
zero. -/
structure Coordinates (α : Type u) where
  transparent : α
  sprout : α
  sapling : α
  orchard : α
  ironwood : α

namespace Coordinates

def map (f : α → β) (coordinates : Coordinates α) : Coordinates β :=
  ⟨f coordinates.transparent, f coordinates.sprout, f coordinates.sapling,
    f coordinates.orchard, f coordinates.ironwood⟩

def zipWith (f : α → β → γ) (left : Coordinates α) (right : Coordinates β) : Coordinates γ :=
  ⟨f left.transparent right.transparent, f left.sprout right.sprout,
    f left.sapling right.sapling, f left.orchard right.orchard,
    f left.ironwood right.ironwood⟩

end Coordinates

/-- Gross public flow at one transaction coordinate.  `release` enters the
transaction from the stored pool; `deposit` enters the stored pool. -/
structure Flow where
  release : Int
  deposit : Int
  deriving Repr, DecidableEq

namespace Flow

def delta (flow : Flow) : Int := flow.deposit - flow.release

/-- The public flow represented by a signed serialized balancing value. -/
def ofBalance (balance : Int) : Flow :=
  { release := max balance 0, deposit := max (-balance) 0 }

theorem ofBalance_delta (balance : Int) : (ofBalance balance).delta = -balance := by
  simp only [ofBalance, delta, Int.max_def]
  split <;> omega

end Flow

abbrev Contributions := Coordinates Flow
abbrev Deltas := Coordinates Int

namespace Deltas

def zero : Deltas := ⟨0, 0, 0, 0, 0⟩

def add (left right : Deltas) : Deltas := Coordinates.zipWith (· + ·) left right

def total (deltas : Deltas) : Int :=
  deltas.transparent + deltas.sprout + deltas.sapling + deltas.orchard + deltas.ironwood

def sum : List Deltas → Deltas
  | [] => zero
  | delta :: deltas => add delta (sum deltas)

theorem add_zero (deltas : Deltas) : add deltas zero = deltas := by
  cases deltas
  simp [add, zero, Coordinates.zipWith]

theorem zero_add (deltas : Deltas) : add zero deltas = deltas := by
  cases deltas
  simp [add, zero, Coordinates.zipWith]

theorem add_assoc (first second third : Deltas) :
    add (add first second) third = add first (add second third) := by
  cases first
  cases second
  cases third
  simp [add, Coordinates.zipWith, Int.add_assoc]

theorem zero_total : zero.total = 0 := rfl

theorem add_total (left right : Deltas) : (add left right).total = left.total + right.total := by
  simp [add, total, Coordinates.zipWith]
  omega

theorem sum_total (deltas : List Deltas) : (sum deltas).total = (deltas.map total).sum := by
  induction deltas with
  | nil => rfl
  | cons delta deltas ih =>
      simp only [sum, List.map_cons, List.sum_cons, add_total, ih]

end Deltas

namespace Contributions

def empty : Contributions := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

def deltas (contributions : Contributions) : Deltas :=
  Coordinates.map Flow.delta contributions

theorem empty_deltas : empty.deltas = Deltas.zero := rfl

theorem empty_total : empty.deltas.total = 0 := rfl

end Contributions

/-- The six issued-value coordinates.  Deferred funding is block-level rather
than an ordinary transaction coordinate. -/
structure IssuedBalances where
  transparent : Int
  sprout : Int
  sapling : Int
  orchard : Int
  ironwood : Int
  deferred : Int

namespace IssuedBalances

def pools (balances : IssuedBalances) : Deltas :=
  ⟨balances.transparent, balances.sprout, balances.sapling, balances.orchard, balances.ironwood⟩

def total (balances : IssuedBalances) : Int := balances.pools.total + balances.deferred

end IssuedBalances

/-- The NSM reserve is deliberately outside issued supply. -/
structure LedgerBalances where
  issued : IssuedBalances
  reserve : Int

end Zcash.Accounting.PoolEffects
