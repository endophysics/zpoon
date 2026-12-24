module

public import Zcash.Experimental.NU8.Resources.Collector

@[expose] public section

namespace Zcash.Runtime.NU8CostIO
open Zcash.Experimental.NU8.Resources

abbrev World := ST.Internal.Void IO.RealWorld

/-- Entries count invocations even on an empty job inventory. A diagnosed
PQ program has an additional internal replay and diagnostic loop, both
charged by its driver, not another call to the policy checker. -/
inductive Site where
  | legacy | pq | old | check | authorize
  deriving DecidableEq

inductive Axis where
  | entries (site : Site)
  | script (unit : Collector.Unit)
  | extracted
  | retainTests | retainedRecords | retainedEvents

abbrev Cost := Axis → Nat
def zero : Cost := fun _ => 0
def add (a b : Cost) : Cost := fun i => a i + b i
def Below (a b : Cost) := ∀ i, a i ≤ b i

def visit (site : Site) (cost : Collector.Cost) (bytes : Nat) : Cost
  | .entries s => if site = s then 1 else 0
  | .script u => cost u
  | .extracted => bytes
  | _ => 0

def retained (work : Cost) (tested records slots : Nat) : Cost
  | .retainTests => tested
  | .retainedRecords => records
  | .retainedEvents => slots
  | i => work i

def inventory (work : Cost) (jobs : Nat) : Cost := retained work jobs jobs (work (.script .events))

theorem plus {a b c d} (h : Below a b) (k : Below c d) : Below (add a c) (add b d) :=
  fun i => Nat.add_le_add (h i) (k i)

theorem left {a b} (h : Below a b) (c : Cost) : Below a (add b c) :=
  fun i => Nat.le_trans (h i) (Nat.le_add_right ..)

/-- An annotation of an IO program. `validAt` is for reply association,
never a claim about cost. `spent` is indexed by the initial token. Binds
pass the *returned* token and value, not a separately supplied continuation.
No IO token is created, discarded on error, or inspected by a worker. -/
structure Action (α : Type) (cap : Cost) where
  code : IO α
  validAt : World → Prop
  spent : World → Cost → Prop
  bound : ∀ s, validAt s → ∃ n, spent s n ∧ Below n cap

namespace Action
variable {α β : Type} {a b : Cost}

/-- Unpriced here: the surrounding observer, primitive calls, and stages
with independent cost coordinates. The actual IO outcome is kept intact. -/
def other (x : IO α) : Action α a where
  code := x
  validAt _ := True
  spent _ n := n = zero
  bound _ _ := ⟨_,rfl,fun _ => Nat.zero_le _⟩

def call (site : Site) (code : IO α) (input : World → Prop)
    (meter : World → Collector.Cost → Prop) (cap : Collector.Cost) (actual limit : Nat)
    (bytes : actual ≤ limit)
    (ok : ∀ s, input s → ∃ n, meter s n ∧ Collector.Below n cap) :
    Action α (visit site cap limit) where
  code := code
  validAt := input
  spent s w := ∃ n, meter s n ∧ w = visit site n actual
  bound s valid := by
    obtain ⟨n,h,k⟩ := ok s valid
    refine ⟨_,⟨n,h,rfl⟩,?_⟩
    intro i
    cases i with
    | entries => exact Nat.le_refl _
    | script u => exact k u
    | extracted => exact bytes
    | _ => exact Nat.le_refl _

/-- Count actual `retain` tests (including the first refusal), records
pushed and their event slots. These survive a later abort, unlike a count
obtained by measuring only the returned transcript. -/
def collecting (site : Site) (code : IO α) (input : World → Prop)
    (meter : World → Collector.Cost → Prop)
    (hold : World → Collector.Cost → Nat → Nat → Nat → Prop)
    (cap : Collector.Cost) (jobs actual limit : Nat) (bytes : actual ≤ limit)
    (ok : ∀ s, input s → ∃ n, meter s n ∧ Collector.Below n cap)
    (bounded : ∀ {s n}, meter s n → ∃ tested records slots, hold s n tested records slots ∧
      tested ≤ jobs ∧ records ≤ tested ∧ slots ≤ n .events) :
    Action α (inventory (visit site cap limit) jobs) where
  code := code
  validAt := input
  spent s w := ∃ n tested records slots, meter s n ∧ hold s n tested records slots ∧
    w = retained (visit site n actual) tested records slots
  bound s valid := by
    obtain ⟨n,h,k⟩ := ok s valid
    obtain ⟨tested,records,slots,held,tests,kept,count⟩ := bounded h
    refine ⟨_,⟨n,tested,records,slots,h,held,rfl⟩,?_⟩
    intro i
    cases i with
    | entries => exact Nat.le_refl _
    | script u => exact k u
    | extracted => exact bytes
    | retainTests => exact tests
    | retainedRecords => exact Nat.le_trans kept tests
    | retainedEvents => exact Nat.le_trans count (k .events)

/-- A setup action may fail before any job is reached. -/
def before (x : IO α) (f : α → Action β b) : Action β b where
  code := x >>= fun v => (f v).code
  validAt s := match x s with
    | .error .. => True
    | .ok v next => (f v).validAt next
  spent s n := match x s with
    | .error .. => n = zero
    | .ok v next => (f v).spent next n
  bound s valid := by
    cases h : x s with
    | error => exact ⟨zero,rfl,fun _ => Nat.zero_le _⟩
    | ok v next => simp only [h] at valid ⊢; exact (f v).bound next valid

/-- On an exceptional exit the prefix work survives. A catch handler here
only classifies the saved backend error; it never restarts a driver. -/
def recover (x : Action α a) (handler : IO.Error → IO α) : Action α a :=
  { x with code := tryCatch x.code handler }

def after (x : Action α a) (f : α → IO β) : Action β a :=
  ⟨x.code >>= f,x.validAt,x.spent,x.bound⟩

def seq (x : Action α a) (f : α → Action β b) : Action β (add a b) where
  code := x.code >>= fun v => (f v).code
  validAt s := x.validAt s ∧ match x.code s with
    | .error .. => True
    | .ok v next => (f v).validAt next
  spent s n := match x.code s with
    | .error .. => x.spent s n
    | .ok v next => ∃ j k, x.spent s j ∧ (f v).spent next k ∧ n = add j k
  bound s valid := by
    obtain ⟨hx,hf⟩ := valid
    obtain ⟨j,hj,bj⟩ := x.bound s hx
    cases h : x.code s with
    | error => exact ⟨j,by simpa only [h] using hj, left bj b⟩
    | ok v next =>
      simp only [h] at hf ⊢
      obtain ⟨k,hk,bk⟩ := (f v).bound next hf
      exact ⟨_,⟨j,k,hj,hk,rfl⟩,plus bj bk⟩

theorem entered {site code input meter cap actual limit bytes ok s n}
    (h : (call (α := α) site code input meter cap actual limit bytes ok).spent s n) :
    n (.entries site) = 1 := by
  obtain ⟨_,_,rfl⟩ := h
  simp [visit]

end Action
end Zcash.Runtime.NU8CostIO
