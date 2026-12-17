module

public import Zcash.Network.Historical
public import Zcash.Transaction.Historical

@[expose] public section

namespace Zcash.Accounting.Historical

/-- ZIP-208 and ZIP-218 emission timing. `nu7Height` is absent for a
legacy cutoff deployment, so its pre-NU7 schedule remains unchanged. -/
structure Emission where
  blossom : Bool
  blossomHeight : Nat
  nu7Height : Option Nat := none
  deriving DecidableEq, BEq

@[inline] def emissionAt (blossom : Bool) (activation : Option Nat)
    (nu7Height : Option Nat := none) : Emission :=
  ⟨blossom, activation.getD 0, nu7Height⟩

/-- A reward schedule with legacy founders payments or funding streams.
`exactCoinbase` activates the NU6 equality independently of stream expiry. -/
structure RewardRules where
  emission : Emission
  funding : Bool
  exactCoinbase : Bool
  deriving DecidableEq, BEq

/-- The single checked reward trace passed from preparation to finalization.
`totalSubsidy` includes any NSM reissuance, while `deferredNetChange` remains
the independent pre-existing deferred-pool coordinate. -/
structure CheckedReward where
  claim : Bool
  deferredNetChange : Int
  totalSubsidy : Int
  nextNsmValueBalance : Int
  deriving DecidableEq, BEq

structure FundingObligation where
  streamId : Nat
  recipient : Zcash.Network.Historical.FundingRecipient
  value : Int
  deriving DecidableEq, BEq

end Zcash.Accounting.Historical

namespace Zcash.Validation.Historical

open Zcash.Accounting.Historical Zcash.Network.Historical

def blossomSpacingRatio : Nat := 2

/-- The scheduled halving index. At NU7 the elapsed pre-NU7 schedule is
scaled by three before the remaining heights are counted in the triple
interval; this preserves partial progress rather than restarting a period. -/
def halving (schedule : Emission) (subsidy : Subsidy) (height : Nat) : Nat :=
  let shift := subsidy.slowStartInterval / 2
  if schedule.blossom then
    let blossom := schedule.blossomHeight
    match schedule.nu7Height with
    | some activation =>
      if activation ≤ height then
        let elapsedAtActivation :=
          (blossom - shift) * blossomSpacingRatio + (activation - blossom)
        (nu7SpacingRatio * elapsedAtActivation + (height - activation)) /
          (nu7SpacingRatio * subsidy.postBlossomHalvingInterval)
      else
        ((blossom - shift) * blossomSpacingRatio + (height - blossom)) /
          subsidy.postBlossomHalvingInterval
    | none =>
      ((blossom - shift) * blossomSpacingRatio + (height - blossom)) /
        subsidy.postBlossomHalvingInterval
  else (height - shift) / subsidy.preBlossomHalvingInterval

def halvingHeight (schedule : Emission) (subsidy : Subsidy) (index : Nat) : Nat :=
  let shift := subsidy.slowStartInterval / 2
  if schedule.blossom then
    let blossom := schedule.blossomHeight
    subsidy.postBlossomHalvingInterval * index - blossomSpacingRatio * (blossom - shift) + blossom
  else subsidy.preBlossomHalvingInterval * index + shift

/-- Scheduled subsidy only: additional NSM subsidy is computed from a
validated parent reserve by the checked reward transition. -/
def blockSubsidy (schedule : Emission) (subsidy : Subsidy) (height : Nat) : Int :=
  let shift := subsidy.slowStartInterval / 2
  if height < shift then (subsidy.maxSubsidy / subsidy.slowStartInterval) * height
  else if height < subsidy.slowStartInterval then (subsidy.maxSubsidy / subsidy.slowStartInterval) * (height + 1)
  else
    let postBlossomBase := subsidy.maxSubsidy / blossomSpacingRatio
    let base :=
      if schedule.blossom then
        match schedule.nu7Height with
        | some activation => if activation ≤ height then postBlossomBase / nu7SpacingRatio else postBlossomBase
        | none => postBlossomBase
      else subsidy.maxSubsidy
    let halvings := halving schedule subsidy height
    if halvings ≥ 64 then 0 else base / (2 ^ halvings)

def lastFoundersHeight (schedule : Emission) (subsidy : Subsidy) : Nat :=
  halvingHeight schedule subsidy 1 - 1

def foundersPayment (rules : RewardRules) (subsidy : Subsidy) (height : Nat) : Option Output :=
  if rules.funding || height = 0 || height > lastFoundersHeight rules.emission subsidy then none
  else
    let founders := subsidy.founders
    if founders.isEmpty then none else
      let preLast := subsidy.preBlossomHalvingInterval + subsidy.slowStartInterval / 2 - 1
      let adjusted := if rules.emission.blossom then
        let blossom := rules.emission.blossomHeight
        blossom + (height - blossom) / blossomSpacingRatio
      else height
      let interval := (preLast + founders.size) / founders.size
      match founders[adjusted / interval]? with
      | none => none
      | some founder => some { value := blockSubsidy rules.emission subsidy height / 5, scriptPubKey := founder.scriptPubKey }

/-- A required direct coinbase output. Deferred obligations never construct a
payment and therefore cannot be mistaken for an address-bearing destination. -/
structure FundingPayment where
  streamId : Nat
  recipient : FundingAddress
  value : Int
  deriving DecidableEq, BEq

/-- A direct funding payment and a fixed lockbox payment share the one
coinbase-output inventory, but a lockbox payout deliberately carries no
funding-stream identity. -/
inductive CoinbaseOutputObligation where
  | funding (payment : FundingPayment)
  | lockbox (disbursement : LockboxDisbursement)
  deriving DecidableEq, BEq

/-- Each stream is independently floored from the exact total subsidy; no
aggregate numerator is used. -/
def fundingShare (totalSubsidy : Int) (stream : FundingStream) : Int :=
  (totalSubsidy * stream.numerator) / stream.denominator

def activeFundingObligation (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) (stream : FundingStream) : Option FundingObligation :=
  if !rules.funding || !fundingStreamActive stream height || totalSubsidy = 0 then none
  else (fundingRecipientAt consensus stream height).map fun recipient =>
    { streamId := stream.id, recipient, value := fundingShare totalSubsidy stream }

/-- Multiplicity and stream identity are retained even if two direct outputs
have equal recipient and value. -/
def activeFundingObligations (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : List FundingObligation :=
  consensus.subsidy.fundingStreams.toList.foldl (init := []) fun obligations stream =>
    match activeFundingObligation rules consensus height totalSubsidy stream with
    | none => obligations
    | some obligation => obligation :: obligations

def activeFundingPayments (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : List FundingPayment :=
  (activeFundingObligations rules consensus height totalSubsidy).foldl (init := []) fun payments obligation =>
    match obligation.recipient with
    | .direct recipient =>
        { streamId := obligation.streamId, recipient, value := obligation.value } :: payments
    | .deferred => payments

/-- ZIP-271 lockbox obligations occur only at the configured NU6.1 height. -/
def scheduledLockboxDisbursements (consensus : Consensus) (height : Nat) :
    List LockboxDisbursement :=
  if consensus.activations.nu6_1 = some height then consensus.subsidy.lockboxDisbursements.toList else []

/-- All coinbase-output obligations draw from one occurrence inventory, using
the already checked total subsidy rather than independently rescheduling it. -/
def activeCoinbaseOutputObligations (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : List CoinbaseOutputObligation :=
  (activeFundingPayments rules consensus height totalSubsidy).map .funding ++
    (if rules.exactCoinbase then (scheduledLockboxDisbursements consensus height).map .lockbox else [])

def deferredContribution (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : Int :=
  if !rules.exactCoinbase then 0
  else
    (activeFundingObligations rules consensus height totalSubsidy).foldl (init := 0) fun total obligation =>
      match obligation.recipient with
      | .direct _ => total
      | .deferred => total + obligation.value

/-- The fixed NU6.1 activation payout is distinct from a funding contribution. -/
def deferredDisbursement (rules : RewardRules) (consensus : Consensus) (height : Nat) : Int :=
  if !rules.exactCoinbase then 0
  else (scheduledLockboxDisbursements consensus height).foldl (init := 0)
    fun total disbursement => total + disbursement.value

/-- Pure signed deferred-pool delta. Checked construction is deliberately
separate so the executable retains the source evaluation order. -/
def deferredNetChange (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : Int :=
  deferredContribution rules consensus height totalSubsidy - deferredDisbursement rules consensus height

/-- Exact NU6 coinbase equality uses total subsidy and the miner's post-NSM
fee entitlement. Earlier rules retain the inherited upper bound. -/
def coinbaseClaim (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy coinbaseValue minerFees : Int) : Bool :=
  if rules.exactCoinbase then
    coinbaseValue + deferredNetChange rules consensus height totalSubsidy =
      totalSubsidy + minerFees
  else coinbaseValue ≤ totalSubsidy + minerFees
end Zcash.Validation.Historical
