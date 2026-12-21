module

import Zcash.Experimental.NU8.Acceptance.History
import Zcash.Experimental.NU8.Policy.SigopsExec
meta import Zcash.Experimental.NU8.Acceptance.History
meta import Zcash.Experimental.NU8.Policy.SigopsExec

open Zcash.Types Zcash.Commitments.History
open Zcash.Experimental.NU8.Acceptance.History

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def extract {α ε : Type} [Repr ε] (x : Except ε α) : IO α :=
  match x with
  | .ok value => pure value
  | .error e => throw (IO.userError (reprStr e))

private def fields (root : Nat) : LeafInput :=
  { blockHash := BitVec.ofNat 256 77, time := 123, bits := 0x1f001000, height := 600,
    sapling := ⟨BitVec.ofNat 256 root, 1⟩,
    orchard := some ⟨BitVec.ofNat 256 22, 0⟩,
    ironwood := some ⟨BitVec.ofNat 256 33, 0⟩ }

/-- Use the actual node constructor, MMR append and root plans. The only
    experimental difference is selecting the predecessor rather than installed
    Sapling cut before calling makeLeaf. No optional comparator is involved. -/
public def main : IO Unit := do
  let installed ← extract (makeLeaf .v3 (fields 12))
  let stale ← extract (makeLeaf .v3 (fields 11))
  let good ← extract (Plan.eval Zcash.Primitives.Blake2b256.Model.hash (appendPlan epoch Frontier.empty installed))
  let bad ← extract (Plan.eval Zcash.Primitives.Blake2b256.Model.hash (appendPlan epoch Frontier.empty stale))
  let goodRoot ← extract (Plan.eval Zcash.Primitives.Blake2b256.Model.hash (rootPlan epoch good))
  let badRoot ← extract (Plan.eval Zcash.Primitives.Blake2b256.Model.hash (rootPlan epoch bad))
  require (installed.sapling.firstRoot == BitVec.ofNat 256 12) "installed root not carried into leaf"
  require (stale.sapling.firstRoot == BitVec.ofNat 256 11) "stale root not carried into leaf"
  require (decide (goodRoot ≠ badRoot)) "wrong-cut construction did not separate"
  IO.println "wrong-cut: detected by installed-root witness and constructed MMR root; comparator absent"
  let pq : Zcash.Experimental.NU8.Authorization.PQ.Resource := ⟨0, 0, ⟨0, 15624⟩, 3, 1⟩
  let charge : Zcash.Experimental.NU8.Policy.Charges := ⟨10, 4, pq.sigops, pq.dynamic, pq.span.length⟩
  require (pq.budget == 2 && pq.sigops == 2 && charge.total == 16)
    "actual resource cap or charge total disagrees with frozen arithmetic"
  require (charge.total != charge.legacy + charge.p2sh)
    "omitting PQ contribution did not separate"
  IO.println "PQ metering: actual resource cap=2 and total=16; omission would produce 14 (arithmetic component only)"
