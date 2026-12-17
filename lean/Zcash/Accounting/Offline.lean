module

public import Zcash.Upgrades.Offline

@[expose] public section

namespace Zcash.Accounting.Offline

open Zcash.Upgrades.Offline

/-- The projected coinbase pool effects needed for the configured NSM subsidy equation. -/
structure SubsidyContext where
  parentNsm : Nat
  minerFees : Nat
  transparentOutputs : Int
  saplingValueBalance : Int
  orchardValueBalance : Int
  ironwoodValueBalance : Int
  deferredPoolChange : Int
  childNsm : Nat
  deriving Repr, DecidableEq

def maxMoney : Nat := 2_100_000_000_000_000
def maxBlockSubsidy : Nat := 1_250_000_000

def coinbaseOutputValue (context : SubsidyContext) : Int :=
  context.transparentOutputs - context.saplingValueBalance - context.orchardValueBalance -
    context.ironwoodValueBalance + context.deferredPoolChange

def preBlossomHalvingInterval : Nat := Zcash.Network.Offline.preBlossomHalvingInterval
def postBlossomHalvingInterval : Nat := Zcash.Network.Offline.postBlossomHalvingInterval
def postNu7HalvingInterval : Nat := postBlossomHalvingInterval * 3
def nsmActivationHeight : Nat := Zcash.Network.Offline.activationHeight .nu7
def nsmInitialBalance : Nat := Zcash.Network.Offline.nsmInitialBalance
def nsmReissuanceHeight : Nat := Zcash.Network.Offline.nsmReissuanceHeight
def ln2Scaled : Nat := 6_931_680_000
def blockSubsidyFractionDenominator : Nat := 10_000_000_000

def blossomActivationHeight : Nat := Zcash.Network.Offline.activationHeight .blossom

/-- `Halving(height)` after Zebra's Blossom and ZIP-218 scaling. -/
def halving (height : Nat) : Nat :=
  let blossom := blossomActivationHeight
  if height < blossom then height / preBlossomHalvingInterval
  else if height < nsmActivationHeight then
    (2 * blossom + (height - blossom)) / postBlossomHalvingInterval
  else
    (6 * blossom + 3 * (nsmActivationHeight - blossom) + (height - nsmActivationHeight)) /
      postNu7HalvingInterval

def halvingInterval (height : Nat) : Nat :=
  if height < nsmActivationHeight then postBlossomHalvingInterval else postNu7HalvingInterval

def halvingDivisor (height : Nat) : Option Nat :=
  let index := halving height
  if index < 64 then some (2 ^ index) else none

/-- `ScheduledBlockSubsidy`, with the configured zero slow-start and NU7's second division by 3. -/
def scheduledBlockSubsidy (height : Nat) : Nat :=
  match halvingDivisor height with
  | none => 0
  | some divisor =>
      let base :=
        if height < blossomActivationHeight then maxBlockSubsidy
        else if height < nsmActivationHeight then maxBlockSubsidy / 2
        else maxBlockSubsidy / 2 / 3
      base / divisor

def nsmTracked (height : Nat) : Bool := decide (nsmActivationHeight ≤ height)
def nsmReissuanceActive (height : Nat) : Bool := decide (nsmReissuanceHeight ≤ height)
def nsmSeed (height : Nat) : Nat := if height = nsmActivationHeight then nsmInitialBalance else 0
def nsmFractionNumerator (height : Nat) : Nat := ln2Scaled / halvingInterval height

def ceilDiv (numerator denominator : Nat) : Nat :=
  if denominator = 0 then 0 else (numerator + denominator - 1) / denominator

/-- `NSMFeeContribution`: floor(6 * fees / 10), written overflow-free as in Zebra. -/
def nsmFeeContribution (height fees : Nat) : Nat :=
  if nsmTracked height then fees / 10 * 6 + fees % 10 * 6 / 10 else 0

def nsmValueBefore (height parentNsm : Nat) : Nat := parentNsm + nsmSeed height

def additionalBlockSubsidy (height parentNsm : Nat) : Nat :=
  if nsmReissuanceActive height then
    ceilDiv (nsmValueBefore height parentNsm * nsmFractionNumerator height)
      blockSubsidyFractionDenominator
  else 0

def expectedBlockSubsidy (height parentNsm : Nat) : Nat :=
  scheduledBlockSubsidy height + additionalBlockSubsidy height parentNsm

def expectedNsmAfter (height parentNsm fees : Nat) : Nat :=
  if nsmTracked height then
    nsmValueBefore height parentNsm - additionalBlockSubsidy height parentNsm +
      nsmFeeContribution height fees
  else 0

def claimableMinerFees (height fees : Nat) : Nat := fees - nsmFeeContribution height fees

/-- Exact configured-profile subsidy and pool-balance rule. Funding streams and lockbox
outputs are absent, so their deferred pool change is fixed to zero. -/
def SubsidyAccepted (height : Nat) (context : SubsidyContext) : Prop :=
  context.parentNsm ≤ maxMoney ∧ context.minerFees ≤ maxMoney ∧ context.childNsm ≤ maxMoney ∧
    context.deferredPoolChange = 0 ∧
      -(maxMoney : Int) ≤ coinbaseOutputValue context ∧ coinbaseOutputValue context ≤ maxMoney ∧
        (if height < nsmActivationHeight then context.parentNsm = 0 else True) ∧
          coinbaseOutputValue context =
            (expectedBlockSubsidy height context.parentNsm +
              claimableMinerFees height context.minerFees : Nat) ∧
            expectedBlockSubsidy height context.parentNsm +
              claimableMinerFees height context.minerFees ≤ maxMoney ∧
              context.childNsm = expectedNsmAfter height context.parentNsm context.minerFees ∧
                expectedBlockSubsidy height context.parentNsm ≤ maxMoney

instance (height : Nat) (context : SubsidyContext) : Decidable (SubsidyAccepted height context) := by
  unfold SubsidyAccepted
  infer_instance

end Zcash.Accounting.Offline
