module

import Tests.HistoricalGenesisFixtures
import Zcash.Runtime.Historical.LocalDeliveryNeed
import Zcash.Runtime.Historical.WorkerPublicationProofs
import all Zcash.Runtime.ReportRefinementDelivery
meta import Tests.HistoricalGenesisFixtures
meta import Zcash.Runtime.Historical.LocalDeliveryNeed
meta import Zcash.Runtime.Historical.WorkerPublicationProofs
meta import Zcash.Runtime.ReportRefinementSchedule

namespace Tests.HistoricalResourceEnvelope

open Zcash.Validation.Historical
open Zcash.Runtime.Historical.BranchProbe.WorkerAttempt.LocalDelivery
open Zcash.Runtime.Historical.BranchProbe.WorkerPublication
open Tests.HistoricalGenesisFixtures

private def fill (n : Nat) (byte : UInt8 := 0) : ByteArray := ⟨Array.replicate n byte⟩

-- The exact same decoded spending transaction is entered against two cuts.
-- Both lock scripts are true (the longer one first drops a pushed zero).
private def raw : ByteArray :=
  fill 141 ++ ⟨#[1,1,0,0,0,1]⟩ ++ fill 32 1 ++ ⟨#[0,0,0,0,0,255,255,255,255,1,1]⟩ ++
    fill 7 ++ ⟨#[1,81]⟩ ++ fill 4

private def parentDemand : Bool := Id.run do
  let .ok committed := MixedBlockCommitments.decodeExact Zcash.Primitives.Sha256.hash
    Zcash.Primitives.Blake2b256.hash ⟨raw,0,raw.size⟩ | return false
  let [tx] := committed.projection.block.transactions | return false
  let [input] := tx.inputs | return false
  let parent (script : ByteArray) : UtxoTable :=
    (∅ : UtxoTable).insert input.point ⟨input.point, ⟨1,script⟩, 1, false, 1⟩
  let .ok (_,small,1,false) := spendInputs controlConsensus 150 tx (parent ⟨#[81]⟩) tx.inputs | return false
  let .ok (_,large,1,false) := spendInputs controlConsensus 150 tx (parent ⟨#[0,117,81]⟩) tx.inputs | return false
  let cheap := scriptFootprint [small]
  let costly := scriptFootprint [large]
  let session := Capacity.total [cheap,costly]
  let balance := session.spend cheap
  return cheap.spentScripts == 1 && costly.spentScripts == 3 &&
    decide (cheap.Covers cheap) && !(decide (costly.Covers cheap)) &&
    session.spentScripts == 4 && session.scratch == 3 && session.retained == 4 &&
    decide (costly.Covers balance) && !(decide (costly.Covers { balance with spentScripts := balance.spentScripts - 1 }))

#guard parentDemand

-- The final decision's separator is not free, and the previous two
-- acknowledgements have already consumed their nonrefundable prefix.
private def spoolBoundary : Bool :=
  let rows : CommandRows := ⟨[["123".toUTF8],["45".toUTF8]],["6".toUTF8]⟩
  let extent := rows.quota 0
  let need : Capacity := { spool := extent, output := extent }
  extent == 8 && (rows.attempts.foldl rowCharge 0 == 6) &&
    decide (need.Covers { spool := 8, output := 8 }) &&
    !(decide (need.Covers { spool := 7, output := 8 })) &&
    !(decide (need.Covers { spool := 8, output := 7 }))

#guard spoolBoundary

-- The terminal frame's bytes also consume the real cumulative output
-- allowance. A sink with room for all prior frames alone is not adequate.
private def framedBoundary : Bool := Id.run do
  let outcome := Zcash.Runtime.Historical.BranchProbe.historicalOutcome 42 [99,100] (some "workPublish")
    "published" 2 true
  let series := Zcash.Runtime.Report.Series.object [
    ("attempts", .text "[123,45,6]"),
    ("diagnostics", .text "{}")]
  let report : Zcash.Runtime.ReportRefinement.SelectedReport := ⟨outcome,40,series.document⟩
  let prior := Zcash.Runtime.ReportRefinement.tracePrefixExtent report series.fragments
  let ending := Zcash.Runtime.Report.completeFrame outcome prior.bytes prior.highWater
  let budget := Zcash.Runtime.ReportRefinement.reportStorage outcome
    (Zcash.Runtime.ReportRefinement.traceExtent report series.fragments)
  let fits (storage : Zcash.Runtime.ReportRefinement.ReportStorage) : Bool :=
    @decide (Zcash.Runtime.ReportRefinement.FrameFits storage prior.wireBytes ending) (by
      unfold Zcash.Runtime.ReportRefinement.FrameFits
      infer_instance)
  return fits budget && !(fits { budget with wireBytes := budget.wireBytes - 1 })

#guard framedBoundary

end Tests.HistoricalResourceEnvelope
