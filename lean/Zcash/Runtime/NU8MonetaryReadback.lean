module

public import Zcash.Experimental.NU8.Selection.Path
import Zcash.Chain.Historical.Monetary.Losses
public import Zcash.Runtime.NU8Report

public section
namespace Zcash.Runtime.NU8MonetaryReadback

open Lean Zcash.Experimental.NU8 Zcash.Chain Zcash.Chain.Historical
open Zcash.Validation.Historical (sourceBlockSubsidy)
open Zcash.Types
open NU8Report (Document array object value chronological)

/-- The witness-free readback names the actual retained physical assets and
all independently installed public coordinates. It makes no claim to know
private openings or their cut discrepancies. -/
private def balanceFields (height : Nat) (tip : Hash32) (profile : String)
    (typed transparent frozenSprout sapling orchard ironwood deferred fdldf reserve : Int) : Document :=
  object [("height",value height),("tip",value tip.displayHex),("profile",value profile),
    ("typedCoinValue",value typed),("transparent",value transparent),("frozenSprout",value frozenSprout),
    ("sapling",value sapling),("orchard",value orchard),("ironwood",value ironwood),
    ("deferred",value deferred),("fdldf",value fdldf),("storedReserve",value reserve)]

def balances : Acceptance.RetainedCore.Phase → Document
  | .historical s =>
    balanceFields s.height s.tip s.profile.profileSha256 (s.utxos.foldl (fun n _ u => n + u.output.value) 0)
      s.transparentValueBalance s.sprout.valueBalance s.sapling.valueBalance s.orchard.valueBalance
      s.ironwood.valueBalance s.deferredValueBalance 0 s.nsmValueBalance
  | .modern s =>
    balanceFields s.height s.tip s.profile.profileSha256 (Monetary.typedCoinValue s)
      s.transparentValueBalance s.sprout.valueBalance s.sapling.valueBalance s.orchard.valueBalance
      s.ironwood.valueBalance s.deferredValueBalance s.fdldf s.nsmValueBalance

private def exactEdge (e : Acceptance.RetainedCore.Edge) : Document :=
  let next := e.checked.after
  let fingerprint := (next.prefix[next.height]?).map (·.rawSha256.displayHex)
  let fields (oldTip : Hash32) (oldDeferred oldFdldf oldReserve oldIssued scheduled : Int) :=
    object [
      ("generation",value e.issued),("receivedAt",value e.source.receivedAt),
      ("height",value next.height),("parent",value oldTip.displayHex),("block",value next.tip.displayHex),
      ("fingerprint",value fingerprint),("skippedOutputValue",value e.checked.skippedOutputs),
      ("scheduledIssuance",value scheduled),
      ("deferredDelta",value (next.deferredValueBalance - oldDeferred)),
      ("fdldfDelta",value (next.fdldf - oldFdldf)),("reserveDelta",value (next.nsmValueBalance - oldReserve)),
      ("publicLedgerDelta",value (next.balances.issued + next.nsmValueBalance - (oldIssued + oldReserve))),
      ("attemptTickets",array fun emit => do for ticket in e.checked.assurance.tickets do emit (value ticket))]
  match e.before with
  | .modern s => fields s.tip s.deferredValueBalance s.fdldf s.nsmValueBalance s.balances.issued
      (sourceBlockSubsidy s.profile.consensus next.height)
  | .historical s => fields s.tip s.deferredValueBalance 0 s.nsmValueBalance
      ({ physical := ⟨s.transparentValueBalance,s.sprout.valueBalance,s.sapling.valueBalance,
          s.orchard.valueBalance,s.ironwood.valueBalance⟩,
         deferred := s.deferredValueBalance, fdldf := 0 } : Fees.Balances).issued
      (sourceBlockSubsidy s.profile.consensus next.height)

/-- Prefix lengths provide the comparison boundary, not a purported cut
opening. Selection's fixed replay root and the candidate's actual retained
historical path determine exactly which suffix to report. -/
def report (root past : Branch.Path) (phase : Acceptance.RetainedCore.Phase)
    (recent : List Acceptance.RetainedCore.Edge) : Document :=
  let count := past.records.length - root.records.length
  let hs := foldRecent past.records count (0,0) fun (skipped,loss) e =>
    (skipped + Historical.Monetary.skippedOutputValue e.result.commitments.projection.block,
     loss + Historical.Monetary.claimLoss e)
  let ms := recent.foldl (fun acc e => acc + e.checked.skippedOutputs) 0
  let seed := storedNsmSeedCredit root.state.profile.consensus
  let installed := balances phase
  let predecessor := match phase with
    | .historical s =>
      if s.profile.consensus.activations.nu8 == some (s.height + 1) then installed else NU8Report.json .null
    | .modern _ => balances (.historical past.state)
  object [
    ("historicalRoot",value root.state.tip.displayHex),("historicalRootHeight",value root.state.height),
    ("historicalTip",value past.state.tip.displayHex),("historicalHeight",value past.state.height),
    ("activationPredecessor",predecessor),
    ("selected",installed),("historicalSkippedOutputValue",value hs.1),
    ("modernSkippedOutputValue",value ms),("historicalClaimLoss",value hs.2),
    ("storedSeedCredit",value (seed past.state.height - seed root.state.height)),
    ("historicalSources",array fun emit => NU8Report.chronologicalPrefix past.records count fun e =>
      emit (value e.result.commitments.projection.block.rawSha256.displayHex)),
    ("modernEdges",array fun emit => chronological recent (emit ∘ exactEdge))]
where
  foldRecent : List Branch.Edge → Nat → Int × Int →
      ((Int × Int) → Branch.Edge → Int × Int) → Int × Int
    | e :: es, n + 1, total, f => foldRecent es n (f total e) f
    | _, _, total, _ => total

def image (root : Branch.Path) (i : Selection.Image) : Document :=
  report root i.past i.phase i.recent

end Zcash.Runtime.NU8MonetaryReadback
