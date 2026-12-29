module

import Zcash.Chain.Historical.SproutLifecycle.Fresh
import Zcash.Pools.Sprout.HistoricalExec
meta import Zcash.Pools.Sprout.HistoricalExec

namespace Zcash.Chain.Historical.Branch

open Zcash.Types Zcash.Pools.Sprout Zcash.Validation.Historical
open Statement (Holds)
open MixedBlockValidation (CheckedJoinSplit)

/-- The same original checked call cannot consume one (secret, rho) twice,
even if both old values are zero and neither slot enforces its path. -/
example {p script path} (history : SproutHistory p script path)
    {i j : Nat} {edge : Edge} {tx : JoinSplitPlan.TransactionCalls} {call : JoinSplitPlan.ProofCall}
    {w : Statement.Witness}
    (blockAt : path.records.reverse[i]? = some edge)
    (rowAt : (SproutSource.fromOriginal edge.result.commitments.projection)[j]? = some call.site)
    (checked : CheckedJoinSplit p.blake edge.result tx call) (holds : Holds call.input.inputs w) :
    ((w.old 0).secret, (w.old 0).note.rho) ≠ ((w.old 1).secret, (w.old 1).note.rho) :=
  history.nullifier_preimage_ne blockAt rowAt 0 checked holds blockAt rowAt 1 checked holds (by simp)

private def nf (n : Nat) : Hash32 := BitVec.ofNat 256 n

private def row (first second : Nat) : JoinSplit where
  vpubOld := 0
  vpubNew := 0
  anchor := nf 99
  nullifiers := (nf first, nf second)
  commitments := (nf 10, nf 11)

private def insertRows (table : HashSet) (rows : List JoinSplit) : Except String HashSet :=
  addSproutNullifiers "repeated nullifier" table rows

private def check (label : String) (expected : Except String (List Nat))
    (result : Except String HashSet) : IO Unit := do
  let observed := result.map fun keys =>
    [1, 2, 3, 4, 5].filterMap fun n => keys[nf n]?.map BitVec.toNat
  let same := match observed, expected with
    | .ok observed, .ok expected => observed == expected
    | .error observed, .error expected => observed == expected
    | _, _ => false
  unless same do throw (IO.userError s!"{label}: expected {repr expected}, observed {repr observed}")
  IO.println s!"{label}: {repr observed}"

#eval do
  -- Same candidate and anchor: stale table accepts, owning parent rejects.
  let proposed := row 3 1
  check "old cut" (.ok [1, 3]) (insertRows ∅ [proposed])
  let parent ← IO.ofExcept (insertRows ∅ [row 1 2])
  check "current parent" (.error "repeated nullifier") (insertRows parent [proposed])
  check "same row, second slot" (.error "repeated nullifier") (insertRows ∅ [row 1 1])
  check "prior candidate row" (.error "repeated nullifier") (insertRows ∅ [row 1 2, proposed])
  -- The failed candidate's first key is still available for the continuation.
  check "healthy continuation" (.ok [1, 2, 3, 4]) (insertRows parent [row 3 4])
  -- Each alternative suffix independently inserts key 2 on the same cut.
  let cut ← IO.ofExcept (insertRows ∅ [row 1 4])
  let first := insertRows cut [row 2 3]
  check "first suffix" (.ok [1, 2, 3, 4]) first
  let branch ← IO.ofExcept first
  check "repeat on extended suffix" (.error "repeated nullifier") (insertRows branch [row 2 5])
  check "alternative from shared cut" (.ok [1, 2, 4, 5]) (insertRows cut [row 2 5])

end Zcash.Chain.Historical.Branch
