module

public import Zcash.Experimental.NU8.Selection.Path
import Zcash.Chain.Historical.Monetary.Losses

public section
namespace Zcash.Runtime.NU8MonetaryReadback

open Lean Zcash.Experimental.NU8 Zcash.Chain Zcash.Chain.Historical
open Zcash.Validation.Historical (sourceBlockSubsidy)
open Zcash.Types

/-- The witness-free readback names the actual retained physical assets and
all independently installed public coordinates. It makes no claim to know
private openings or their cut discrepancies. -/
def balances (s : Acceptance.State) : Json := Json.mkObj [
  ("height",toJson s.height), ("tip",.str s.tip.displayHex),
  ("profile",.str s.profile.profileSha256),
  ("typedCoinValue",toJson (Monetary.typedCoinValue s)),
  ("transparent",toJson s.transparentValueBalance), ("frozenSprout",toJson s.sprout.valueBalance),
  ("sapling",toJson s.sapling.valueBalance), ("orchard",toJson s.orchard.valueBalance),
  ("ironwood",toJson s.ironwood.valueBalance), ("deferred",toJson s.deferredValueBalance),
  ("fdldf",toJson s.fdldf), ("storedReserve",toJson s.nsmValueBalance)]

private def exactEdge (e : Acceptance.RetainedCore.Edge) : Json :=
  let old := e.before.view
  let next := e.checked.after
  let fingerprint := (next.prefix[next.height]?).map (·.rawSha256.displayHex)
  Json.mkObj [
    ("generation",toJson e.issued), ("receivedAt",toJson e.source.receivedAt),
    ("height",toJson next.height), ("parent",.str old.tip.displayHex),
    ("block",.str next.tip.displayHex), ("fingerprint",toJson fingerprint),
    ("skippedOutputValue",toJson e.checked.skippedOutputs),
    ("scheduledIssuance",toJson (sourceBlockSubsidy old.profile.consensus next.height)),
    ("deferredDelta",toJson (next.deferredValueBalance - old.deferredValueBalance)),
    ("fdldfDelta",toJson (next.fdldf - old.fdldf)),
    ("reserveDelta",toJson (next.nsmValueBalance - old.nsmValueBalance)),
    ("publicLedgerDelta",toJson (next.balances.issued + next.nsmValueBalance -
      (old.balances.issued + old.nsmValueBalance))),
    ("attemptTickets",toJson e.checked.assurance.tickets)]

/-- Prefix lengths provide the comparison boundary, not a purported cut
opening. Selection's fixed replay root and the candidate's actual retained
historical path determine exactly which suffix to report. -/
def report (root past : Branch.Path) (phase : Acceptance.RetainedCore.Phase)
    (recent : List Acceptance.RetainedCore.Edge) : Json :=
  let historical := (past.records.take (past.records.length - root.records.length)).reverse
  let hs := historical.foldl (fun (skipped,loss) e =>
    (skipped + Historical.Monetary.skippedOutputValue e.result.commitments.projection.block,
     loss + Historical.Monetary.claimLoss e)) (0,0)
  let ms := recent.foldl (fun acc e => acc + e.checked.skippedOutputs) 0
  let seed := storedNsmSeedCredit root.state.profile.consensus
  let installed := balances phase.view
  let predecessor := match phase with
    | .historical s =>
      if s.profile.consensus.activations.nu8 == some (s.height + 1) then installed else .null
    | .modern _ => balances (Acceptance.embed past.state)
  Json.mkObj [
    ("historicalRoot",.str root.state.tip.displayHex), ("historicalRootHeight",toJson root.state.height),
    ("historicalTip",.str past.state.tip.displayHex), ("historicalHeight",toJson past.state.height),
    ("activationPredecessor",predecessor),
    ("selected",installed), ("historicalSkippedOutputValue",toJson hs.1),
    ("modernSkippedOutputValue",toJson ms), ("historicalClaimLoss",toJson hs.2),
    ("storedSeedCredit",toJson (seed past.state.height - seed root.state.height)),
    ("historicalSources",toJson (historical.map fun e => e.result.commitments.projection.block.rawSha256.displayHex)),
    ("modernEdges",toJson (recent.reverse.map exactEdge))]

def image (root : Branch.Path) (i : Selection.Image) : Json :=
  report root i.past i.phase i.recent

end Zcash.Runtime.NU8MonetaryReadback
