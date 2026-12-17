module

import Zcash.Commitments.History.CacheExec
import Zcash.Runtime.SignatureDigest.Blake2b
import Zcash.Validation.Historical.HistoryStaged
meta import Zcash.Commitments.History.CacheExec
meta import Zcash.Runtime.SignatureDigest.Blake2b
meta import Zcash.Validation.Historical.HistoryStaged

namespace Tests.HistoryMmrComponent

open Lean Zcash.Commitments.History Zcash.Types
open Zcash.Commitments.Historical (History HistoryPeak)
open Zcash.Runtime.LegacyIdentity (encodeHex)
open Zcash.Primitives.Blake2b256.Batch (Reply Request)
open Zcash.Validation.Historical

private def ensure (condition : Bool) (problem : String) : IO Unit := do
  unless condition do throw (IO.userError problem)

private def extractOk (result : Except Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (reprStr error))

private def repeated (byte : Nat) : Hash32 :=
  BitVec.ofNat 256 (byte * ((2 ^ 256 - 1) / 255))

private def fixtureLeaf (format : Zcash.Commitments.History.Format) (i : Nat) : Node :=
  let pool (k : Nat) : PoolSummary :=
    let root := repeated (80 + 16 * k + i)
    ⟨root, root, (i + k) % 3⟩
  ⟨repeated i, 100 - i, 100 - i, 0x1f001000 + i, 0x1f001000 + i, pool 0, i + 3,
    i + 10, i + 10, if format = .v1 then none else some (pool 1),
    if format = .v3 then some (pool 2) else none⟩

private abbrev Trace := IO.Ref (List Json)

private def exchange (backend : String) (trace : Trace) (_ : HashCall) (request : Request) :
    IO (Except HistoryStaged.Error (List Reply)) := do
  match ← (Zcash.Runtime.SignatureDigest.exchange backend trace [request]).run with
  | .ok replies => pure (.ok replies)
  | .error _ => pure (.error .transportFailure)

private def runOk (backend : String) (trace : Trace) (job : Nat) (phase : HistoryStaged.Phase)
    (plan : Plan α) : IO α := do
  match ← HistoryStaged.run (exchange backend trace) job phase plan with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"history job {job}: {reprStr error}")

private def runRejection (backend : String) (trace : Trace) (job : Nat) (phase : HistoryStaged.Phase)
    (plan : Plan α) (expected : Error) (calls : Nat) (name : String) : IO String := do
  let before := (← trace.get).length
  match ← HistoryStaged.run (exchange backend trace) job phase plan with
  | .ok _ => throw (IO.userError s!"accepted malformed history: {name}")
  | .error error =>
    ensure (decide (error = .history expected)) s!"{name}: {reprStr error} rather than {reprStr expected}"
    ensure ((← trace.get).length == before + calls) s!"{name}: wrong number of primitive calls"
    pure name

private def peakJson (peak : HistoryPeak) : Json := Json.mkObj [
  ("index", toJson peak.index), ("entry", toJson (encodeHex peak.entry))]

private def snapshot (history : History) : Json := Json.mkObj [
  ("leafCount", toJson history.leafCount), ("nodeCount", toJson history.nodeCount),
  ("root", toJson (encodeHex history.root.toWireBytes)), ("peaks", toJson (history.peaks.map peakJson))]

private def replaceFirst (history : History) (replace : HistoryPeak → HistoryPeak) : History :=
  { history with peaks := history.peaks.modify 0 replace }

private def patchByte (history : History) (offset : Nat) (byte : UInt8) : History :=
  replaceFirst history fun peak => { peak with entry := peak.entry.set! offset byte }

private def badCompact (history : History) : History :=
  replaceFirst history fun peak =>
    -- An internal entry has nine prefix bytes. Replace height 10's one-byte
    -- representation with a nonminimal three-byte representation; retain width.
    let entry := peak.entry
    { peak with entry := entry.extract 0 153 ++ ⟨#[253, 10, 0]⟩ ++ entry.extract 154 (entry.size - 2) }

private def checkCache (backend : String) (trace : Trace) (epoch : Epoch) (history : History) : IO Json := do
  let #[first, second, third] := history.peaks | throw (IO.userError "expected three cache peaks at eleven leaves")
  let malformed : List (String × History × Error × Nat) := [
    ("kind", patchByte history 0 1, .entryKind, 0),
    ("width", replaceFirst history fun p => {p with entry := p.entry.extract 0 (p.entry.size - 1)}, .entryWidth, 0),
    ("child", patchByte history 1 11, .entryKind, 0),
    ("padding", replaceFirst history fun p => {p with entry := p.entry.set! (p.entry.size - 1) 1}, .entryPadding, 0),
    ("range", patchByte history 153 11, .range, 0),
    ("noncanonical", badCompact history, .node .nonCanonical, 0),
    ("position", replaceFirst history fun p => {p with index := p.index + 1}, .geometry, 0),
    ("duplicate", { history with peaks := #[first, first, third] }, .geometry, 0),
    ("order", { history with peaks := #[second, first, third] }, .geometry, 0),
    ("branch", { history with branchId := history.branchId + 1 }, .branch, 0),
    ("stale_root", { history with root := history.root ^^^ 1 }, .rootMismatch, 3),
    ("metadata", patchByte history 41 99, .rootMismatch, 3)]
  let mut verdicts := #[]
  let mut job := 300
  for (name, broken, error, calls) in malformed do
    let verdict ← runRejection backend trace job .parent (importPlan epoch 10 20 broken) error calls name
    verdicts := verdicts.push verdict
    job := job + 1
  -- A different well-formed cache with its recomputed root is deliberately
  -- accepted; local import is not a proof of the cache's accepted ancestry.
  let supplied ← extractOk (importPeaks epoch 10 20 (patchByte history 41 99))
  let root ← runOk backend trace 312 .parent (rootPlan epoch supplied)
  ensure (decide (root ≠ history.root)) "metadata substitution did not change root"
  let selfConsistent ← extractOk (exportHistory epoch supplied root)
  let imported ← runOk backend trace 313 .parent (importPlan epoch 10 20 selfConsistent)
  ensure (decide (imported = supplied)) "self-consistent supplied history did not round-trip"
  pure (toJson (verdicts.push "self_consistent_not_ancestry"))

private def checkCapacity (backend : String) (trace : Trace) (epoch : Epoch) : IO Json := do
  let n : Nat := 2 ^ 31
  let node := { fixtureLeaf epoch.format 0 with lastHeight := n + 9 }
  let full : Frontier := ⟨n, 0xffffffff, [⟨⟨0, 31, 0xfffffffe⟩, node⟩]⟩
  let root ← runOk backend trace 400 .parent (rootPlan epoch full)
  let history ← extractOk (exportHistory epoch full root)
  let imported ← runOk backend trace 401 .parent (importPlan epoch 10 (n + 9) history)
  ensure (decide (full = imported)) "capacity fixture did not round-trip"
  let leaf := { fixtureLeaf epoch.format 1 with firstHeight := n + 10, lastHeight := n + 10 }
  let verdict ← runRejection backend trace 402 .next (appendPlan epoch imported leaf) .capacity 0 "append_capacity"
  pure (Json.mkObj [("cache", snapshot history), ("verdict", toJson verdict)])

/-- Negative shape lane. Keep healthy typed peaks and use the exact same
parent-message and staged hash endpoints, but group the bag from the right. -/
private def bagRight (epoch : Epoch) (stop : Nat) (left : Peak) : List Peak → Plan Node
  | [] => pure left.node
  | next :: rest => do
    let right ← bagRight epoch stop next rest
    parentPlan epoch .bag left.layout.start (stop - left.layout.start) left.node right

private def rootRight (epoch : Epoch) (frontier : Frontier) : Plan Hash32 := do
  let first :: rest := frontier.peaks | .fail .empty
  let root ← bagRight epoch frontier.leafCount first rest
  let bytes ← nodeBytesPlan epoch root
  let digest ← Plan.request ⟨epoch, .root, 0, frontier.leafCount, bytes⟩
  pure (Hash32.ofWireBytes32 digest.val digest.property)

private def observe (backend : String) (version : Nat) (epoch : Epoch) (publicCache : Bool) : IO Json := do
  let trace ← IO.mkRef []
  let checkpoints : List Nat := [1, 2, 7, 8, 9, 11, 31, 32, 33, 64]
  let mut frontier := Frontier.empty
  let mut snapshots := #[]
  let mut controls := Json.null
  let mut mutant := Json.null
  for i in [:if publicCache then 33 else 64] do
    let n := i + 1
    frontier ← runOk backend trace n .next (appendPlan epoch frontier (fixtureLeaf epoch.format i))
    if checkpoints.contains n then
      let root ← runOk backend trace (100 + n) .next (rootPlan epoch frontier)
      let history ← if publicCache then extractOk (exportHistory epoch frontier root) else do
        -- The frozen synthetic domains are not configured historical branches.
        -- Observe the versioned entry bytes, without claiming public cache admission.
        let peaks ← extractOk (Cache.writePeaks epoch.format 10 (peakLayout n) frontier.peaks #[])
        pure ⟨epoch.branch.toNat, frontier.leafCount, frontier.nodeCount, root, peaks⟩
      if publicCache && (n == 11 || n == 33) then
        let imported ← runOk backend trace (200 + n) .parent (importPlan epoch 10 (9 + n) history)
        ensure (decide (imported = frontier)) s!"v{version}/{n}: imported frontier differs"
        let exported ← extractOk (exportHistory epoch imported root)
        ensure (decide (exported = history)) s!"v{version}/{n}: re-export changed cache bytes"
      if publicCache && n == 11 then
        controls ← checkCache backend trace epoch history
        if version == 3 then
          let wrong ← runOk backend trace 500 .next (rootRight epoch frontier)
          ensure (decide (wrong ≠ root)) "11-leaf right-fold mutation did not change root"
          mutant := toJson (encodeHex wrong.toWireBytes)
      snapshots := snapshots.push (snapshot history)
  let capacity ← if publicCache && version == 3 then checkCapacity backend trace epoch else pure Json.null
  let requests ← (← trace.get).reverse.toArray.mapM fun row =>
    match row.getObjVal? "requests" with
    | .ok requests => pure requests
    | .error error => throw (IO.userError error)
  pure (Json.mkObj [
    ("version", toJson version), ("branch", toJson epoch.branch.toNat), ("publicCache", toJson publicCache),
    ("snapshots", toJson snapshots), ("requests", toJson requests), ("cacheControls", controls),
    ("capacity", capacity), ("rightBag", mutant)])

end Tests.HistoryMmrComponent

open Tests.HistoryMmrComponent
open Zcash.Commitments.History (Format)

public def main (args : List String) : IO Unit := do
  let [backend] := args | throw (IO.userError "usage: historical_history_component BLAKE2B_BACKEND")
  let epochs : List (Format × UInt32) := [(.v1, 0xf5b9230b), (.v2, 0xc2d6d0b4), (.v3, 0x37a5165b)]
  let mut observations := #[]
  for ((format, branch), i) in epochs.zipIdx do
    let version := i + 1
    observations := observations.push (← observe backend version ⟨format, 0x10203040 + UInt32.ofNat version⟩ false)
    observations := observations.push (← observe backend version ⟨format, branch⟩ true)
  IO.println (Lean.toJson observations).compress
