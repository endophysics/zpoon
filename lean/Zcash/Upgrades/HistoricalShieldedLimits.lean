module

public import Zcash.Transaction.Historical

@[expose] public section

namespace Zcash.Upgrades.Historical

open Zcash.Validation.Historical

/-- The decoded shielded components counted by the NU7 block budget. These are
projection fields, so a coinbase and disabled or padded Actions are retained. -/
structure Nu7ShieldedCounts where
  orchardActions : Nat
  ironwoodActions : Nat
  saplingSpends : Nat
  saplingOutputs : Nat
  joinSplits : Nat
  deriving DecidableEq, BEq

namespace Nu7ShieldedCounts

def zero : Nu7ShieldedCounts := ⟨0, 0, 0, 0, 0⟩

def add (left right : Nu7ShieldedCounts) : Nu7ShieldedCounts :=
  ⟨left.orchardActions + right.orchardActions,
    left.ironwoodActions + right.ironwoodActions,
    left.saplingSpends + right.saplingSpends,
    left.saplingOutputs + right.saplingOutputs,
    left.joinSplits + right.joinSplits⟩

def sharedActions (counts : Nu7ShieldedCounts) : Nat :=
  counts.orchardActions + counts.ironwoodActions + counts.saplingSpends +
    counts.saplingOutputs + 2 * counts.joinSplits

end Nu7ShieldedCounts

/-- One transaction's exact decoded contribution. `actionCount` measures every
serialized Action, independently of its enable flags. -/
def nu7TransactionShieldedCounts (transaction : Transaction) : Nu7ShieldedCounts :=
  ⟨Zcash.Pools.Orchard.Historical.actionCount transaction.orchard,
    Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood,
    transaction.saplingSpends.length,
    transaction.saplingCommitments.length,
    transaction.joinSplits.length⟩

/-- Tail-recursive count over the actual decoded transaction sequence. No
adapter-provided aggregate is accepted, and no coinbase is filtered out. -/
def countNu7ShieldedBudgetFrom (initial : Nu7ShieldedCounts) (transactions : List Transaction) :
    Nu7ShieldedCounts :=
  transactions.foldl (fun counts transaction =>
    counts.add (nu7TransactionShieldedCounts transaction)) initial

def countNu7ShieldedBudget (transactions : List Transaction) : Nu7ShieldedCounts :=
  countNu7ShieldedBudgetFrom .zero transactions

/-- Mathematical source total over the decoded projection. It states each
component directly, rather than reusing the executable fold or its Boolean
check. -/
def sourceNu7ShieldedCounts : List Transaction → Nu7ShieldedCounts
  | [] => ⟨0, 0, 0, 0, 0⟩
  | transaction :: transactions =>
      let remaining := sourceNu7ShieldedCounts transactions
      ⟨Zcash.Pools.Orchard.Historical.actionCount transaction.orchard + remaining.orchardActions,
        Zcash.Pools.Orchard.Historical.actionCount transaction.ironwood + remaining.ironwoodActions,
        transaction.saplingSpends.length + remaining.saplingSpends,
        transaction.saplingCommitments.length + remaining.saplingOutputs,
        transaction.joinSplits.length + remaining.joinSplits⟩

/-- ZIP-218's NU7 shielded limits, with every individual provision left visible
in the source predicate. Each JoinSplit consumes two slots of the shared limit.
Orchard and Ironwood remain source-visible provisions, but their bounds are
coupled to the shared bound; their distinguishability is component-isolated
rather than an impossible separate whole-block acceptance difference. -/
def SourceNu7ShieldedBudget (transactions : List Transaction) : Prop :=
  let counts := sourceNu7ShieldedCounts transactions
  counts.orchardActions ≤ 330 ∧
    counts.ironwoodActions ≤ 330 ∧
      counts.saplingSpends + counts.saplingOutputs ≤ 300 ∧
        counts.joinSplits = 0 ∧ counts.sharedActions ≤ 330

/-- Fast executable check over the decoded transaction list. -/
def checkNu7ShieldedBudget (transactions : List Transaction) : Bool :=
  let counts := countNu7ShieldedBudget transactions
  decide (counts.orchardActions ≤ 330) &&
    decide (counts.ironwoodActions ≤ 330) &&
      decide (counts.saplingSpends + counts.saplingOutputs ≤ 300) &&
        decide (counts.joinSplits = 0) && decide (counts.sharedActions ≤ 330)

private theorem countNu7ShieldedBudgetFrom_source (initial : Nu7ShieldedCounts) :
    ∀ transactions : List Transaction,
      countNu7ShieldedBudgetFrom initial transactions =
        initial.add (sourceNu7ShieldedCounts transactions) := by
  intro transactions
  induction transactions generalizing initial with
  | nil =>
      simp [countNu7ShieldedBudgetFrom, sourceNu7ShieldedCounts, Nu7ShieldedCounts.add]
  | cons transaction transactions tail =>
      change countNu7ShieldedBudgetFrom
          (initial.add (nu7TransactionShieldedCounts transaction)) transactions =
        initial.add (sourceNu7ShieldedCounts (transaction :: transactions))
      rw [tail]
      simp [sourceNu7ShieldedCounts, nu7TransactionShieldedCounts, Nu7ShieldedCounts.add,
        Nat.add_assoc]

theorem countNu7ShieldedBudget_eq_source (transactions : List Transaction) :
    countNu7ShieldedBudget transactions = sourceNu7ShieldedCounts transactions := by
  simpa [countNu7ShieldedBudget, Nu7ShieldedCounts.add, Nu7ShieldedCounts.zero] using
    countNu7ShieldedBudgetFrom_source .zero transactions

theorem checkNu7ShieldedBudget_iff_source (transactions : List Transaction) :
    checkNu7ShieldedBudget transactions = true ↔ SourceNu7ShieldedBudget transactions := by
  simp [checkNu7ShieldedBudget, SourceNu7ShieldedBudget, countNu7ShieldedBudget_eq_source,
    and_assoc]

/-- The shared bound makes the separately stated Orchard bound redundant, but
that clause remains a direct part of the source rule. -/
theorem nu7SharedBudget_implies_orchardBound (counts : Nu7ShieldedCounts)
    (shared : counts.sharedActions ≤ 330) : counts.orchardActions ≤ 330 := by
  unfold Nu7ShieldedCounts.sharedActions at shared
  omega

/-- The shared bound makes the separately stated Ironwood bound redundant, but
that clause remains a direct part of the source rule. -/
theorem nu7SharedBudget_implies_ironwoodBound (counts : Nu7ShieldedCounts)
    (shared : counts.sharedActions ≤ 330) : counts.ironwoodActions ≤ 330 := by
  unfold Nu7ShieldedCounts.sharedActions at shared
  omega

theorem sourceNu7ShieldedBudget_global_implies_orchardBound (transactions : List Transaction)
    (accepted : SourceNu7ShieldedBudget transactions) :
    (sourceNu7ShieldedCounts transactions).orchardActions ≤ 330 :=
  nu7SharedBudget_implies_orchardBound _ accepted.2.2.2.2

theorem sourceNu7ShieldedBudget_global_implies_ironwoodBound (transactions : List Transaction)
    (accepted : SourceNu7ShieldedBudget transactions) :
    (sourceNu7ShieldedCounts transactions).ironwoodActions ≤ 330 :=
  nu7SharedBudget_implies_ironwoodBound _ accepted.2.2.2.2

/-- A branch-bound V5 or V6 projection cannot carry JoinSplits. This is the
encoding consequence that makes the explicit NU7 JoinSplit clause redundant
for branch-well-formed modern transactions. -/
theorem validBranch_v5_v6_noJoinSplits {branch : Nat} {transaction : Transaction}
    (modern : SourceModernAuthorization transaction)
    (wellFormed : validBranch branch transaction = true) : transaction.joinSplits = [] := by
  have flagged := (usesModernAuthorization_iff_source transaction).mpr modern
  cases splits : transaction.joinSplits with
  | nil => rfl
  | cons joinSplit joinSplits =>
      simp [validBranch, flagged, splits] at wellFormed

end Zcash.Upgrades.Historical
