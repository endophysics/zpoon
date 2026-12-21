module

public import Zcash.Experimental.NU8.Acceptance.HistoryProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.History.Tests

open Zcash.Experimental.NU8.ShieldedState
open Zcash.Validation.Historical.CheckedHistory

def field : Field := ⟨0, ⟨0, 32⟩, 0⟩
def emptyBundle : Bundle := ⟨0, none, [], []⟩
def spendBundle : Bundle := ⟨0, none, [field], []⟩
def outputBundle : Bundle := ⟨0, none, [], [field]⟩
def bothBundle : Bundle := ⟨0, none, [field], [field]⟩
def row (ordinal : Nat) (sap orchard iron : Option Bundle) : Events :=
  ⟨ordinal, ⟨ByteArray.empty, 0, 0⟩, 7, false, sap, orchard, iron⟩

/-- Presence and zero balances do not invent activity, and a transaction with
both sides contributes exactly once rather than twice. -/
example : countActivities activity
    [row 0 (some emptyBundle) none none,
     row 1 (some bothBundle) (some outputBundle) none,
     row 2 (some spendBundle) (some bothBundle) (some spendBundle)] =
    ⟨2, 2, 1⟩ := by decide

/-- An empty list cannot be substituted for an actual occurrence. -/
example (b : Block.Row) : associated [b] [] = false := rfl

/-- NU8's V3 cache has 326-byte entries even though the historical-only
branch registry does not know this new branch. -/
example : epoch.branch = Zcash.Network.NU8.branchId ∧ epoch.format.entryBytes = 326 := by decide

def wrongBranch : Zcash.Commitments.Historical.History := ⟨0, 0, 0, 0, #[]⟩

example : importCache epoch 600 600 wrongBranch = .error .branch := rfl

/-- The selected format always carries all three post-block roots. -/
example (s : State) (b : Block.Result) (rows : List Events) (roots : PoolRoots) :
    (fields s b rows roots).ironwood = some ⟨roots.ironwood, (countActivities activity rows).ironwood⟩ := rfl

/-- Substituting an Ironwood root changes the represented leaf, including
when there are no Ironwood actions. -/
example (s : State) (b : Block.Result) (rows : List Events) (roots : PoolRoots)
    (other : Zcash.Types.Hash32) (different : other ≠ roots.ironwood) :
    fields s b rows { roots with ironwood := other } ≠ fields s b rows roots := by
  intro same
  have observed := congrArg (fun x => x.ironwood.map (·.root)) same
  simp [fields] at observed
  exact different observed

end Zcash.Experimental.NU8.Acceptance.History.Tests
