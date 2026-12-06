import Lean.Data.Json
import Zcash.Chain.Historical.Spec
import Zcash.Validation.Historical.Exec
import Zcash.Validation.Historical.PoolStateEffectsSpec

namespace Tests.CrossPoolAccountingSource

open Lean
open Zcash.Types Zcash.Network.Historical Zcash.Upgrades.Historical
open Zcash.Primitives.Historical
open Zcash.Validation.Historical
open Zcash.Chain.Historical

/-! Independently authored public-flow and checked-stage observations.  These
are supplied arithmetic components, not byte, native, or accepted-history
claims. -/

private def configured : Consensus :=
  ⟨⟨0, 0, "", 0, ByteArray.empty, 0, ByteArray.empty⟩,
   ⟨some 1, some 2, some 3, some 4, some 5, some 6,
    some 7, some 8, some 9, some 10, none⟩,
   ⟨200, 9, 1, 17, 16, 32, 150, 75, true, none⟩,
   ⟨100, 100, 0, 100, 200, 100, false, #[], 1, #[], #[]⟩,
   ⟨0, none, 0, false, none⟩, none, none⟩

private def profile (zebra : Bool := true) : Profile :=
  ⟨"cross-pool-accounting", "", configured, zebra⟩

private def header : Block := ⟨0, 0, 0, 4, 0, 0x0300ffff, 0, 0, 0, []⟩

private structure Flow where
  release : Int
  deposit : Int
  delta : Int
  deriving Inhabited

private def transparentFlow (inputs outputs : Int) : Flow :=
  ⟨inputs, outputs, outputs - inputs⟩

private def sproutFlow (old new : Int) : Flow :=
  ⟨new, old, old - new⟩

private def signedFlow (balance : Int) : Flow :=
  if 0 ≤ balance then ⟨balance, 0, -balance⟩ else ⟨0, -balance, -balance⟩

private def totalDelta : List Flow → Int
  | [] => 0
  | flow :: rest => flow.delta + totalDelta rest

private def modernFlows : List Flow :=
  [transparentFlow 0 0, sproutFlow 0 0, signedFlow 0, signedFlow 7, signedFlow (-6)]

private def modernFlowCorrect : Bool :=
  modernFlows.length == 5 &&
    modernFlows[0]!.release == 0 && modernFlows[0]!.deposit == 0 && modernFlows[0]!.delta == 0 &&
    modernFlows[1]!.release == 0 && modernFlows[1]!.deposit == 0 && modernFlows[1]!.delta == 0 &&
    modernFlows[2]!.release == 0 && modernFlows[2]!.deposit == 0 && modernFlows[2]!.delta == 0 &&
    modernFlows[3]!.release == 7 && modernFlows[3]!.deposit == 0 && modernFlows[3]!.delta == -7 &&
    modernFlows[4]!.release == 0 && modernFlows[4]!.deposit == 6 && modernFlows[4]!.delta == 6 &&
      totalDelta modernFlows == -1

private def ironwoodDeposit : Transaction :=
  ⟨0, 6, true, 0xd884b698, 0, 100, 0, [], [], by decide, [], 0, [], [],
    some (branchId .nu6_3), some 0, none,
    some ⟨false, true, -6, 0, [⟨1, 2⟩], 4992, false⟩⟩

private def withSprout (values : List (Int × Int)) : Transaction :=
  { ironwoodDeposit with
    joinSplits := values.map (fun (deposit, release) => ⟨deposit, release, 0, (0, 0), (0, 0)⟩)
    ironwood := none }

private def stageGrossDTORejected : Bool :=
  let tx := withSprout [(100, 0), (99, 0), (0, 100), (0, 100)]
  sourceShieldedIn configured tx == none && transactionShieldedIn configured tx == none &&
    sourceValueOut configured tx == none && transactionValueOut configured tx == none

private def stageGrossDTOBoundary : Bool :=
  let tx := withSprout [(0, 100), (99, 0)]
  sourceShieldedIn configured tx == some 100 && transactionShieldedIn configured tx == some 100 &&
    sourceValueOut configured tx == some 99 && transactionValueOut configured tx == some 99

private def stageGrossRejected : Bool :=
  sourceSumMoney configured [100, 100] == none && sumMoney configured [100, 100] == none

private def stageGrossPositive : Bool :=
  sourceSumMoney configured [100] == some 100 && sumMoney configured [100] == some 100

private def stageOperandRejected : Bool :=
  sourceCheckedAdd configured 100 1 == none && checkedAdd configured 100 1 == none

private def stageFeeBounded : Bool :=
  sourceCheckedAdd configured 99 1 == some 100 && checkedAdd configured 99 1 == some 100

private def stageSignedRejected : Bool :=
  sourceCheckedSignedSub configured 80 (-30) == none && checkedSignedSub configured 80 (-30) == none

private def stagePrefixOn : Bool :=
  blockPoolPrefixInRange (profile true) 10 101 0 0 0 0 == false

private def stagePrefixOff : Bool :=
  blockPoolPrefixInRange (profile false) 10 101 0 0 0 0 == true


private def suppliedHistory (era : Era) (leaves : Nat) : Zcash.Commitments.Historical.History :=
  let branch := branchId era
  ⟨branch, leaves, 2 * leaves - 1, 71,
    #[⟨2 * leaves - 2, ⟨Array.replicate (Zcash.Commitments.Historical.entryBytes branch) 0⟩⟩]⟩
private def stateWith (transparent sprout sapling orchard ironwood deferred reserve : Int) : State :=
  let initial := genesisState (profile true) header 1
  { initial with
    height := 9
    history := some (suppliedHistory .nu6_2 1)
    transparentValueBalance := transparent
    sprout := { initial.sprout with valueBalance := sprout }
    sapling := { initial.sapling with valueBalance := sapling }
    orchard := { initial.orchard with valueBalance := orchard }
    ironwood := { initial.ironwood with valueBalance := ironwood }
    deferredValueBalance := deferred
    nsmValueBalance := reserve }

-- This DTO has no authorization premise. The ordinary checker must insert
-- the same action nullifier independently, even in the output-only bundle.
private def zeroValueModern : Transaction :=
  { ironwoodDeposit with
    orchard := some ⟨true, true, 0, 21, [⟨11, 12⟩], 4992, false⟩
    ironwood := some ⟨false, true, 0, 31, [⟨11, 13⟩], 4992, false⟩ }

private def namespaceParent : State :=
  let state := stateWith 0 0 0 7 9 0 0
  { state with
    orchard := { state.orchard with
      anchors := state.orchard.anchors.insert 21 21
      nullifiers := state.orchard.nullifiers.insert 22 22 }
    ironwood := { state.ironwood with
      anchors := state.ironwood.anchors.insert 31 31
      nullifiers := state.ironwood.nullifiers.insert 32 32 } }

private def namespaceTrial (transaction : Transaction) : Except RejectReason Fold :=
  let before := namespaceParent
  let fold := ordinaryFoldAfterCoinbase before (withSprout []) before.utxos 0
    before.orchard.nullifiers before.ironwood.nullifiers
  applyOrdinary before (policy configured 10 .nu6_3) 10 0 fold transaction

private def namespaceInstalled : Bool :=
  match namespaceTrial zeroValueModern with
  | .error _ => false
  | .ok fold =>
      fold.fees == 0 && fold.orchardValueDelta == 0 && fold.ironwoodValueDelta == 0 &&
      fold.orchardNullifiers.contains 11 && fold.orchardNullifiers.contains 22 &&
      !fold.orchardNullifiers.contains 32 && fold.ironwoodNullifiers.contains 11 &&
      fold.ironwoodNullifiers.contains 32 && !fold.ironwoodNullifiers.contains 22

private def namespaceEvents : Bool :=
  match PoolStateEffects.sourcePoolOccurrences 1 [zeroValueModern] with
  | [events] =>
      events.transactionIndex == 1 && events.orchardNullifiers == [11] &&
      events.ironwoodNullifiers == [11] && events.orchardCommitments == [12] &&
      events.ironwoodCommitments == [13]
  | _ => false

private def wrongNamespaceAnchorRejected : Bool :=
  let ironwood := zeroValueModern.ironwood.map fun bundle => { bundle with anchor := 21 }
  match namespaceTrial { zeroValueModern with ironwood } with
  | .error .unknownAnchor => true
  | _ => false

private def duplicateInNamespaceRejected : Bool :=
  let ironwood := zeroValueModern.ironwood.map fun bundle => { bundle with actions := [⟨32, 13⟩] }
  match namespaceTrial { zeroValueModern with ironwood } with
  | .error .duplicateNullifier => true
  | _ => false

private def preparedWith (before : State) (transparent sprout sapling orchard ironwood deferred : Int) : Prepared :=
  { block := { header with transactions := [withSprout []] }
    before
    era := .nu6_3
    candidateUtxos := before.utxos
    candidateSproutNullifiers := before.sprout.nullifiers
    candidateSaplingNullifiers := before.sapling.nullifiers
    scriptContexts := []
    feeTotal := 0
    deferredNetChange := deferred
    sproutDelta := sprout
    saplingDelta := sapling
    transparentDelta := transparent
    sproutCommitments := 0
    saplingCommitments := 0
    jobs := []
    candidateOrchardNullifiers := before.orchard.nullifiers
    orchardDelta := orchard
    orchardCommitments := 0
    candidateIronwoodNullifiers := before.ironwood.nullifiers
    ironwoodDelta := ironwood
    ironwoodCommitments := 0 }

-- Supplied completion fields isolate the real installation checker without
-- pretending the candidate was prepared from raw bytes or authorized.
private def installed (before : State) (transparent sprout sapling orchard ironwood deferred : Int) :
    Except RejectReason State :=
  let prepared := preparedWith before transparent sprout sapling orchard ironwood deferred
  let history := if prepared.effective.history.required then
    some (suppliedHistory prepared.era (if prepared.effective.history.reset then 1 else 2)) else none
  acceptPrepared prepared {
    sigops := 0
    sprout := before.sprout.current
    sapling := before.sapling.current
    trace := []
    history
    recovered := []
    orchard := before.orchard.current
    ironwood := before.ironwood.current
    blockCommitment := some header.commitment
  }

private def amountRejected : Except RejectReason State → Bool
  | .error .amount => true
  | _ => false

private def installedIndividualRejected : Bool :=
  amountRejected (installed (stateWith 0 0 0 0 0 0 0) (-1) 0 0 0 0 0)

private def installedTotalRejected : Bool :=
  let before := stateWith 100 0 0 0 0 0 0
  amountRejected (installed before 0 0 0 0 0 1) &&
    match installed before 0 0 0 0 0 0 with
    | .ok after => after.transparentValueBalance == 100 && after.deferredValueBalance == 0
    | .error _ => false

private def installedDeferredAmount : Int :=
  match installed (stateWith 20 10 10 10 10 9 0) 0 0 0 0 0 1 with
  | .ok after => after.deferredValueBalance
  | .error _ => -1

private def installedDeferredOnce : Bool :=
  installedDeferredAmount == 10

/-! `SourceDeferredPreDebit` intentionally asks whether the predecessor could
cover a disbursement.  The selected operational path installs a signed net
change.  This bounded witness records the non-equivalence without treating the
stronger predecessor predicate as an executable acceptance rule. -/
private def predecessorCoversDisbursement (previous disbursement : Int) : Bool :=
  0 ≤ previous - disbursement

private def preDebitDistinguished : Bool :=
  predecessorCoversDisbursement 9 10 == false && 9 + 1 == 10

private def issuedState : State := stateWith 10 7 0 0 0 3 99

private def flowJson (flow : Flow) : Json := Json.mkObj [
  ("release", toJson flow.release), ("deposit", toJson flow.deposit), ("delta", toJson flow.delta)]

private def observation (stage outcome : String) (fields : List (String × Json)) : Json :=
  Json.mkObj (("scope", .str "supplied-public-accounting-component") ::
    ("stage", .str stage) :: ("outcome", .str outcome) :: fields)

private def outcome (accepted : Bool) : String := if accepted then "accepted" else "rejected"

private def report : Json := Json.mkObj [
  ("schema", .str "zpoon.cross-pool-accounting-source.v1"),
  ("cases", Json.mkObj [
    ("complete-contribution-inventory", observation "contribution-readback" (outcome modernFlowCorrect) [
      ("flows", .arr (modernFlows.toArray.map flowJson)), ("total_delta", toJson (totalDelta modernFlows)),
      ("fee", toJson (1 : Int))]),
    ("ironwood-source-execution", observation "transaction-value-out"
      (outcome (sourceValueOut configured ironwoodDeposit == some 6 &&
        transactionValueOut configured ironwoodDeposit == some 6)) [
        ("source_correct", toJson (sourceValueOut configured ironwoodDeposit == some 6)),
        ("execution_correct", toJson (transactionValueOut configured ironwoodDeposit == some 6)),
        ("expected_value_out", toJson (6 : Int))]),
    ("gross-sprout-invalid", observation "sprout-gross" (outcome (!stageGrossRejected)) [
      ("source_rejected", toJson stageGrossRejected), ("dto_stages_rejected", toJson stageGrossDTORejected),
      ("release_sum", toJson (200 : Int)), ("deposit_sum", toJson (199 : Int)), ("net_delta", toJson (1 : Int))]),
    ("gross-sprout-boundary", observation "sprout-gross" (outcome stageGrossPositive) [
      ("source_accepted", toJson stageGrossPositive), ("dto_stages_accepted", toJson stageGrossDTOBoundary),
      ("gross", toJson (100 : Int))]),
    ("operand-intermediate-bound", observation "checked-add" (outcome (!stageOperandRejected)) [
      ("source_rejected", toJson stageOperandRejected), ("left", toJson (100 : Int)),
      ("right", toJson (1 : Int))]),
    ("fee-boundary", observation "fee-bound" (outcome stageFeeBounded) [
      ("source_accepted", toJson stageFeeBounded), ("fee", toJson (100 : Int))]),
    ("coinbase-signed-intermediate", observation "coinbase-sapling-subtraction" (outcome (!stageSignedRejected)) [
      ("source_rejected", toJson stageSignedRejected), ("transparent", toJson (80 : Int)),
      ("sapling_balance", toJson (-30 : Int)), ("intermediate", toJson (110 : Int)),
      ("unbounded_final", toJson (90 : Int))]),
    ("signed-prefix-scope-on", observation "pool-prefix" (outcome (!stagePrefixOn)) [
      ("rejected", toJson stagePrefixOn), ("transparent_delta", toJson (101 : Int))]),
    ("signed-prefix-scope-off", observation "pool-prefix" (outcome stagePrefixOff) [
      ("accepted", toJson stagePrefixOff), ("transparent_delta", toJson (101 : Int))]),
    ("installed-individual-bound", observation "installed-pools" (outcome (!installedIndividualRejected)) [
      ("rejected", toJson installedIndividualRejected), ("transparent_after", toJson (-1 : Int))]),
    ("zero-balance-modern-namespaces", observation "ordinary-namespaces" (outcome namespaceInstalled) [
      ("equal_bytes_in_both", toJson namespaceInstalled), ("ordered_zero_value_events", toJson namespaceEvents),
      ("wrong_pool_anchor_rejected", toJson wrongNamespaceAnchorRejected),
      ("within_pool_duplicate_rejected", toJson duplicateInNamespaceRejected)]),
    ("installed-total-bound", observation "installed-pools" (outcome (!installedTotalRejected)) [
      ("rejected", toJson installedTotalRejected), ("total_after", toJson (101 : Int))]),
    ("deferred-installed-once", observation "installed-pools" (outcome installedDeferredOnce) [
      ("accepted", toJson installedDeferredOnce), ("before", toJson (9 : Int)),
      ("net_change", toJson (1 : Int)), ("after", toJson installedDeferredAmount)]),
    ("deferred-predebit-unresolved", observation "deferred-predebit" (outcome preDebitDistinguished) [
      ("predebit_holds", toJson (predecessorCoversDisbursement 9 10)),
      ("operational_after", toJson (10 : Int))]),
    ("issued-retains-frozen-sprout", observation "issued-ledger" 
      (outcome (trackedLedgerValue issuedState = 20)) [
        ("issued", toJson (trackedLedgerValue issuedState)), ("sprout", toJson (7 : Int)),
        ("reserve", toJson issuedState.nsmValueBalance), ("reserve_in_issued", toJson false)])])]

example : modernFlowCorrect = true := by decide
example : stageGrossRejected = true ∧ stageGrossPositive = true := by decide
example : stageOperandRejected = true ∧ stageFeeBounded = true ∧ stageSignedRejected = true := by decide
example : stagePrefixOn = true ∧ stagePrefixOff = true := by decide
set_option maxRecDepth 4096 in
example : installedIndividualRejected = true ∧ installedTotalRejected = true ∧ installedDeferredOnce = true := by decide
example : preDebitDistinguished = true ∧ trackedLedgerValue issuedState = 20 := by decide
example : sourceValueOut configured ironwoodDeposit = some 6 ∧
    transactionValueOut configured ironwoodDeposit = some 6 := by decide

end Tests.CrossPoolAccountingSource

open Tests.CrossPoolAccountingSource in
def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println report.compress; return 0
  | _ => IO.eprintln "cross_pool_accounting_source_probe"; return 2
