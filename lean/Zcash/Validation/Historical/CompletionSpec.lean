module

public import Zcash.Validation.Historical.AdmissionSpec

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Types
open Zcash.Network.Historical
open Zcash.Upgrades.Historical
open Zcash.Commitments.Historical
open Zcash.Primitives.Historical

/-- The ordered receipt obligations left after checking Sapling proof and
signature authorization locally. Recovery and the Sapling tree append are
distinct jobs and remain in this inventory. -/
def Prepared.residualSaplingJobs (prepared : Prepared) : List Job :=
  prepared.jobs.filter fun job => job.kind != .sapling

@[simp]
theorem Prepared.mem_residualSaplingJobs {prepared : Prepared} {job : Job} :
    job ∈ prepared.residualSaplingJobs ↔ job ∈ prepared.jobs ∧ job.kind ≠ .sapling := by
  simp only [Prepared.residualSaplingJobs, List.mem_filter]
  exact and_congr_right (fun _ => by cases job.kind <;> decide)

/-- The receipt-side description of a recovered Sapling output. This is a
proposition over the projected output rather than a call to the finalization
checker. -/
def SourceRecoveredOutput (consensus : Consensus) (height : Nat)
    (output : RecoveredOutput) : Prop :=
  SourceMoney consensus output.value ∧
    output.plaintextVersion = (if activeAt consensus.activations.canopy height then 2 else 1)

/-- The exact ZIP-209 turnstile cases. In particular, Sprout positivity is
required only after the configured checkpoint (or when no checkpoint exists),
while the checkpoint height has an exact hash-and-value requirement. -/
def SourceTurnstile (prepared : Prepared) : Prop :=
  let consensus := prepared.before.profile.consensus
  let height := prepared.before.height + 1
  let nextSproutBalance := prepared.before.sprout.valueBalance + prepared.sproutDelta
  let nextSaplingBalance := prepared.before.sapling.valueBalance + prepared.saplingDelta
  consensus.exceptions.zip209Enabled = true →
    nextSaplingBalance ≥ 0 ∧
      match consensus.exceptions.sproutBalanceCheckpoint with
      | none => nextSproutBalance ≥ 0
      | some checkpoint =>
          if checkpoint.height = height then
            checkpoint.blockHash = prepared.block.hash ∧ checkpoint.value = nextSproutBalance
          else if checkpoint.height < height then nextSproutBalance ≥ 0 else True

/-- The six proposed installed coordinates at a Zebra-backed transition.
Their nonnegative domains make the total's lower bound automatic. This is a
local check, not a premise about the parent or the network's issuance. -/
def SourceInstalledPoolAmounts (prepared : Prepared) : Prop :=
  let before := prepared.before
  let consensus := before.profile.consensus
  let transparent := before.transparentValueBalance + prepared.transparentDelta
  let sprout := before.sprout.valueBalance + prepared.sproutDelta
  let sapling := before.sapling.valueBalance + prepared.saplingDelta
  let orchard := before.orchard.valueBalance + prepared.orchardDelta
  let ironwood := before.ironwood.valueBalance + prepared.ironwoodDelta
  let deferred := before.deferredValueBalance + prepared.deferredNetChange
  SourceZebraPoolScope before.profile (before.height + 1) →
    SourceMoney consensus transparent ∧ SourceMoney consensus sprout ∧ SourceMoney consensus sapling ∧
      SourceMoney consensus orchard ∧ SourceMoney consensus ironwood ∧ SourceMoney consensus deferred ∧
        transparent + sprout + sapling + orchard + ironwood + deferred ≤ consensus.subsidy.maxMoney

/-- ZIP-271's stronger source-level intermediate-balance condition. It is
specified independently of execution: the operational checker installs the
signed net delta and intentionally does not use this predicate. -/
def SourceDeferredPreDebit (prepared : Prepared) : Prop :=
  ∃ remaining, SourceMoney prepared.before.profile.consensus remaining ∧
    prepared.before.deferredValueBalance =
      sourceDeferredDisbursement prepared.before.profile.consensus (prepared.before.height + 1) + remaining

/-- The receipt-independent portion of the Sprout completion rule. A block
without Sprout commitments must retain both the current root and frontier. -/
def SourceSproutUnchanged (prepared : Prepared) (completion : Completion) : Prop :=
  prepared.sproutCommitments = 0 →
    completion.sprout.root = prepared.before.sprout.current.root ∧
      completion.sprout.frontier = prepared.before.sprout.current.frontier

/-- Ordered Sprout anchor-trace semantics. The intermediate tree table is
cleared on a transaction boundary, so a same-transaction anchor may refer to
an earlier trace output but never to an output from a different transaction. -/
def SourceSproutTraceGo (state : State) (currentTx : Option Nat)
    (intermediates : Std.TreeMap Hash32 TreeState compare) :
    List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit) → List AnchorTrace → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | (txIndex, joinSplitIndex, joinSplit) :: joinSplits, trace :: traces =>
      trace.txIndex = txIndex ∧ trace.joinSplitIndex = joinSplitIndex ∧
        trace.inputRoot = joinSplit.anchor ∧
          let active := if currentTx = some txIndex then intermediates else ∅
          ∃ input,
            (match active[trace.inputRoot]? with
            | some chosen => chosen = input
            | none => state.sprout.anchors[trace.inputRoot]? = some input) ∧
              input.frontier = trace.inputFrontier ∧
                SourceSproutTraceGo state (some txIndex)
                  (active.insert trace.outputRoot {
                    root := trace.outputRoot
                    frontier := trace.outputFrontier
                    leafCount := input.leafCount + 2
                  }) joinSplits traces

def SourceSproutTrace (state : State) (joinSplits : List (Nat × Nat × Zcash.Pools.Sprout.JoinSplit))
    (traces : List AnchorTrace) : Prop :=
  SourceSproutTraceGo state none ∅ joinSplits traces

/-- With commitments, the exact ordered trace (including the known historical
and same-transaction anchors) is required; without commitments, the current
tree is preserved instead. -/
def SourceSproutCompletion (prepared : Prepared) (completion : Completion) : Prop :=
  SourceSproutUnchanged prepared completion ∧
    (prepared.sproutCommitments ≠ 0 →
      SourceSproutTrace prepared.before (semanticAllJoinSplits prepared.block.transactions) completion.trace)

/-- A receipt-derived completion is a semantic fold of the exact requested
receipt sequence. Unlike `completeReceipts`, it contains no success guard:
the independent `SourceReceiptShape` premise supplies the receipt contract,
while every output field is tied to the matching receipt that supplied it. -/
def SourceReceiptCompletion (prepared : Prepared) :
    List Job → List Receipt → Nat → Completion → Prop
  | [], [], sigops, completion =>
      completion = {
        sigops
        sprout := prepared.before.sprout.current
        sapling := prepared.before.sapling.current
        trace := []
        history := none
        recovered := []
        orchard := prepared.before.orchard.current
        ironwood := prepared.before.ironwood.current
      }
  | job :: jobs, receipt :: receipts, sigops, completion =>
      SourceReceiptShape prepared job receipt ∧
        ∃ tail, SourceReceiptCompletion prepared jobs receipts (sigops + receipt.sigops) tail ∧
          match job.kind with
          | .sproutAppend =>
              ∃ root frontier, receipt.sproutRoot = some root ∧ receipt.sproutFrontier = some frontier ∧
                completion = { tail with sprout := {
                  root
                  frontier
                  leafCount := prepared.before.sprout.current.leafCount + prepared.sproutCommitments
                } }
          | .saplingAppend =>
              ∃ root frontier, receipt.saplingRoot = some root ∧ receipt.saplingFrontier = some frontier ∧
                completion = { tail with sapling := {
                  root
                  frontier
                  leafCount := prepared.before.sapling.current.leafCount + prepared.saplingCommitments
                } }
          | .orchardAppend =>
              ∃ root frontier, receipt.orchardRoot = some root ∧ receipt.orchardFrontier = some frontier ∧
                completion = { tail with orchard := {
                  root
                  frontier
                  leafCount := prepared.before.orchard.current.leafCount + prepared.orchardCommitments
                } }
          | .ironwoodAppend =>
              ∃ root frontier, receipt.ironwoodRoot = some root ∧ receipt.ironwoodFrontier = some frontier ∧
                completion = { tail with ironwood := {
                  root
                  frontier
                  leafCount := prepared.before.ironwood.current.leafCount + prepared.ironwoodCommitments
                } }
          | .ironwoodVerify => completion = tail
          | .historyAuthCommitment =>
              completion = { tail with blockCommitment := receipt.blockCommitment }
          | .orchardCoinbaseRecovery =>
              completion = { tail with orchardRecovered := receipt.recoveredOutputs }
          | .ironwoodCoinbaseRecovery =>
              completion = { tail with ironwoodRecovered := receipt.recoveredOutputs }
          | .sproutAnchorTrace =>
              completion = { tail with trace := receipt.anchorTrace }
          | .historyAppend =>
              ∃ history, receipt.history = some history ∧ completion = { tail with history := some history }
          | .coinbaseRecovery =>
              completion = { tail with recovered := receipt.recoveredOutputs }
          | _ => completion = tail
  | _, _, _, _ => False

/-- The receipt-independent empty-Sapling-append rule, including the older eras
where no Sapling append request is scheduled. -/
def SourceSaplingEmptyAppend (prepared : Prepared) (completion : Completion) : Prop :=
  prepared.saplingCommitments = 0 →
    completion.sapling.root = prepared.before.sapling.current.root ∧
      completion.sapling.frontier = prepared.before.sapling.current.frontier

/-- The complete state installation performed after all completion-side checks.
This is intentionally spelled independently of `acceptPrepared`, including
header retention, accumulated work, both trees, anchors, and raw-prefix
provenance. -/
def SourceCompletionEffects (prepared : Prepared) (completion : Completion) (after : State) : Prop :=
  let before := prepared.before
  let height := before.height + 1
  let work := (workFor prepared.block.nBits).getD 0
  let header : HeaderRecord := {
    hash := prepared.block.hash
    time := prepared.block.time
    nBits := prepared.block.nBits
    work
  }
  after.profile = before.profile ∧ after.height = height ∧ after.tip = prepared.block.hash ∧
    after.chainWork = before.chainWork + work ∧
      (if before.headers.size < Zcash.Header.Historical.historicalHeaderCapacity then
          after.headers = before.headers.push header
        else after.headers = (before.headers.extract 1 before.headers.size).push header) ∧
        after.utxos = prepared.candidateUtxos ∧
          after.sprout.current = completion.sprout ∧
            after.sprout.anchors = before.sprout.anchors.insert completion.sprout.root completion.sprout ∧
              after.sprout.nullifiers = prepared.candidateSproutNullifiers ∧
                after.sprout.valueBalance = before.sprout.valueBalance + prepared.sproutDelta ∧
                  after.sapling.active = !(prepared.era = .sprout || prepared.era = .overwinter) ∧
                    after.sapling.current = completion.sapling ∧
                      after.sapling.anchors = before.sapling.anchors.insert
                        completion.sapling.root completion.sapling.root ∧
                        after.sapling.nullifiers = prepared.candidateSaplingNullifiers ∧
                          after.sapling.valueBalance = before.sapling.valueBalance + prepared.saplingDelta ∧
                            after.transparentValueBalance =
                              before.transparentValueBalance + prepared.transparentDelta ∧
                              after.deferredValueBalance =
                                before.deferredValueBalance + prepared.deferredNetChange ∧
                                after.prefix = before.prefix.insert height {
                                  height
                                  blockHash := prepared.block.hash
                                  rawSha256 := prepared.block.rawSha256
                                } ∧ after.nsmValueBalance = prepared.nextNsmValueBalance

/-- Canopy's old-root-before-reset rule is applicable only when the history
epoch is both required and reset at this height. Reachable Canopy preparation
supplies those activation facts; keeping them explicit avoids claiming a reset
for a malformed, manufactured `Prepared`. -/
def SourceCanopyOldRootBeforeReset (prepared : Prepared) (after : State) : Prop :=
  historyRequired prepared.before.profile.consensus (prepared.before.height + 1) = true →
    historyResets prepared.before.profile.consensus (prepared.before.height + 1) = true →
      CanopyOldRootBeforeReset prepared after

/-- Exact Orchard effects. In predecessor eras no Orchard coordinate can
change; every Orchard-capable epoch installs the finalized tree and ordered
transaction effects with the other pools. -/
def SourceOrchardEffects (prepared : Prepared) (completion : Completion) (after : State) : Prop :=
  let before := prepared.before.orchard
  completion.orchard.leafCount = before.current.leafCount + prepared.orchardCommitments ∧
    (prepared.orchardCommitments = 0 → completion.orchard = before.current) ∧
    if prepared.era.hasOrchard then
      after.orchard.active = true ∧ after.orchard.current = completion.orchard ∧
        after.orchard.anchors = before.anchors.insert completion.orchard.root completion.orchard.root ∧
          after.orchard.nullifiers = prepared.candidateOrchardNullifiers ∧
            after.orchard.valueBalance = before.valueBalance + prepared.orchardDelta
    else after.orchard = before

/-- Ironwood has a separate tree and indexes despite sharing Orchard's action
format. Before NU6.3 its entire coordinate is retained. -/
def SourceIronwoodEffects (prepared : Prepared) (completion : Completion) (after : State) : Prop :=
  let before := prepared.before.ironwood
  completion.ironwood.leafCount = before.current.leafCount + prepared.ironwoodCommitments ∧
    (prepared.ironwoodCommitments = 0 → completion.ironwood = before.current) ∧
    if prepared.era.hasIronwood then
      after.ironwood.active = true ∧ after.ironwood.current = completion.ironwood ∧
        after.ironwood.anchors = before.anchors.insert completion.ironwood.root completion.ironwood.root ∧
          after.ironwood.nullifiers = prepared.candidateIronwoodNullifiers ∧
            after.ironwood.valueBalance = before.valueBalance + prepared.ironwoodDelta
    else after.ironwood = before

/-- An Orchard epoch reset commits the parent history before its first
history leaf is installed. This also applies at NU7 with History V3. -/
def SourceOrchardEpochCommitmentBeforeReset (prepared : Prepared) (completion : Completion) (after : State) : Prop :=
  prepared.era.hasOrchard →
    historyRequired prepared.before.profile.consensus (prepared.before.height + 1) = true →
      historyResets prepared.before.profile.consensus (prepared.before.height + 1) = true →
        (∃ oldHistory, prepared.before.history = some oldHistory ∧
          completion.blockCommitment = some prepared.block.commitment) ∧
        (∃ newHistory, after.history = some newHistory ∧ newHistory.branchId = branchId prepared.era ∧
          newHistory.leafCount = 1)

/-- Completion-side semantics that do not treat a successful executable guard
as a semantic clause. Receipt derivation is supplied separately, so roots,
history, and recovery data cannot be manufactured independently of the exact
receipt sequence. -/
def SourceCompletionRules (prepared : Prepared) (completion : Completion) (after : State) : Prop :=
  completion.sigops ≤ Zcash.Types.maxBlockSigops ∧
    SourceSproutCompletion prepared completion ∧
      SourceSaplingEmptyAppend prepared completion ∧
        SourceHeaderCommitment prepared completion.sapling.root completion.blockCommitment ∧
          SourceHistoryHandoff prepared after ∧
            SourceCanopyOldRootBeforeReset prepared after ∧
              (∀ output ∈ completion.recovered,
                SourceRecoveredOutput prepared.before.profile.consensus
                  (prepared.before.height + 1) output) ∧
                (∃ coinbase, prepared.block.transactions.head? = some coinbase ∧
                  SourceFundingSatisfied prepared.before.profile.consensus
                    (prepared.before.height + 1) prepared.totalSubsidy coinbase completion.recovered) ∧
                  SourceTurnstile prepared ∧ SourceCompletionEffects prepared completion after ∧
                    SourceOrchardEffects prepared completion after ∧
                      SourceMoney prepared.before.profile.consensus (prepared.before.orchard.valueBalance + prepared.orchardDelta) ∧
                        SourceMoney prepared.before.profile.consensus
                          (prepared.before.deferredValueBalance + prepared.deferredNetChange) ∧
                        SourceInstalledPoolAmounts prepared ∧
                        (∀ output ∈ completion.orchardRecovered,
                          SourceMoney prepared.before.profile.consensus output.value ∧ output.plaintextVersion = 2) ∧
                          SourceOrchardEpochCommitmentBeforeReset prepared completion after ∧
                            SourceIronwoodEffects prepared completion after ∧
                              SourceMoney prepared.before.profile.consensus
                                (prepared.before.ironwood.valueBalance + prepared.ironwoodDelta) ∧
                              (∀ output ∈ completion.ironwoodRecovered,
                                SourceMoney prepared.before.profile.consensus output.value ∧
                                  output.plaintextVersion = 3) ∧
                                SourceMoney prepared.before.profile.consensus prepared.nextNsmValueBalance

end Zcash.Validation.Historical
