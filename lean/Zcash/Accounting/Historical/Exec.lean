module

public import Zcash.Accounting.Historical.Nsm

@[expose] public section

namespace Zcash.Validation.Historical

open Zcash.Network.Historical Zcash.Accounting.Historical

def moneyRange (consensus : Consensus) (value : Int) : Bool :=
  0 ≤ value && value ≤ consensus.subsidy.maxMoney

def signedMoneyRange (consensus : Consensus) (value : Int) : Bool :=
  -consensus.subsidy.maxMoney ≤ value && value ≤ consensus.subsidy.maxMoney

@[inline] def signedPoolAmounts (consensus : Consensus) (transparent sprout sapling orchard ironwood : Int) : Bool :=
  signedMoneyRange consensus transparent && signedMoneyRange consensus sprout &&
    signedMoneyRange consensus sapling && signedMoneyRange consensus orchard &&
      signedMoneyRange consensus ironwood

def checkedSignedAdd (consensus : Consensus) (left right : Int) : Option Int :=
  let total := left + right
  if signedMoneyRange consensus left && signedMoneyRange consensus right &&
      signedMoneyRange consensus total then some total else none

def checkedSignedSub (consensus : Consensus) (left right : Int) : Option Int :=
  let total := left - right
  if signedMoneyRange consensus left && signedMoneyRange consensus right &&
      signedMoneyRange consensus total then some total else none

def checkedAdd (consensus : Consensus) (left right : Int) : Option Int :=
  let total := left + right
  if moneyRange consensus left && moneyRange consensus right && moneyRange consensus total then some total else none

def checkedSub (consensus : Consensus) (left right : Int) : Option Int :=
  let total := left - right
  if moneyRange consensus left && moneyRange consensus right && moneyRange consensus total then some total else none

/-- The reward rule must name the same NU7 deployment as the consensus
parameters. A scheduled cutoff with no parameter object remains legacy. -/
def nsmScheduleValid (rules : RewardRules) (consensus : Consensus) : Bool :=
  match consensus.nu7, consensus.activations.nu7, rules.emission.nu7Height with
  | none, _, none => true
  | some _, some configured, some scheduled =>
      validNu7Parameters consensus && scheduled == configured
  | _, _, _ => false

def nsmActive (rules : RewardRules) (consensus : Consensus) (height : Nat) : Bool :=
  match consensus.nu7, consensus.activations.nu7, rules.emission.nu7Height with
  | some _, some configured, some scheduled => scheduled == configured && configured ≤ height
  | _, _, _ => false

/-- Zebra stores zero before the activation candidate, while ZIP-237 reads
the seed as that candidate's logical parent reserve. -/
def nsmLogicalParentReserve (consensus : Consensus) (height : Nat)
    (storedParentReserve : Int) : Int :=
  match consensus.nu7, consensus.activations.nu7 with
  | some parameters, some activation =>
      if height = activation then parameters.initialNsmValueBalance else storedParentReserve
  | _, _ => storedParentReserve

def nsmReissuanceActive (rules : RewardRules) (consensus : Consensus) (height : Nat) : Bool :=
  match consensus.nu7 with
  | some parameters => nsmActive rules consensus height && parameters.nsmReissuanceHeight ≤ height
  | none => false

def checkedNsmResult (consensus : Consensus) (scheduled fees logicalParentReserve : Int)
    (numerator : Nat) (reissue : Bool) : Option (Int × NsmChange) := do
  let change ← Zcash.Accounting.Historical.checkedNsmTransition consensus.subsidy.maxMoney
    fees logicalParentReserve numerator reissue
  let totalSubsidy ← checkedAdd consensus scheduled change.additionalSubsidy
  some (totalSubsidy, change)

/-- Legacy and pre-activation candidates validate gross fees once, without
performing an NSM split. -/
def checkedPreNsmResult (consensus : Consensus) (scheduled fees : Int) :
    Option (Int × NsmChange) := do
  let totalSubsidy ← checkedAdd consensus scheduled 0
  let minerFees ← checkedSub consensus fees 0
  some (totalSubsidy, {
    minerFees
    feeContribution := 0
    additionalSubsidy := 0
    childReserve := 0
  })

/-- One selected reward path for legacy and NU7 candidates. At activation, it
uses the configured seed only as the logical parent passed to the shared
checked NSM transition; the supplied stored parent must still be zero. -/
def checkedNsmAccounting (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (fees parentReserve : Int) : Option (Int × NsmChange) :=
  if !nsmScheduleValid rules consensus then none
  else
    let scheduled := blockSubsidy rules.emission consensus.subsidy height
    match consensus.nu7, consensus.activations.nu7 with
    | none, _ =>
        if parentReserve = 0 then checkedPreNsmResult consensus scheduled fees else none
    | some _, none => none
    | some _, some activation =>
        if height < activation then
          if parentReserve = 0 then
            checkedPreNsmResult consensus scheduled fees
          else none
        else if height = activation then
          if parentReserve = 0 then
            checkedNsmResult consensus scheduled fees
              (nsmLogicalParentReserve consensus height parentReserve)
              (nsmFractionNumerator consensus) (nsmReissuanceActive rules consensus height)
          else none
        else
          checkedNsmResult consensus scheduled fees parentReserve
            (nsmFractionNumerator consensus) (nsmReissuanceActive rules consensus height)

def sumMoney (consensus : Consensus) : List Int → Option Int
  | [] => some 0
  | value :: values => do
      let rest ← sumMoney consensus values
      checkedAdd consensus value rest

def outputValue (consensus : Consensus) (transaction : Transaction) : Option Int :=
  sumMoney consensus (transaction.outputs.map Output.value)

def transactionValueOut (consensus : Consensus) (transaction : Transaction) : Option Int := do
  let transparent ← outputValue consensus transaction
  let sprout ← sumMoney consensus (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubOld)
  let sapling := if transaction.saplingBalance < 0 then -transaction.saplingBalance else 0
  let withSprout ← checkedAdd consensus transparent sprout
  let withSapling ← checkedAdd consensus withSprout sapling
  let withOrchard ← match transaction.orchard with
    | none => some withSapling
    | some bundle => checkedAdd consensus withSapling (max (-bundle.valueBalance) 0)
  match transaction.ironwood with
  | none => some withOrchard
  | some bundle => checkedAdd consensus withOrchard (max (-bundle.valueBalance) 0)

def transactionShieldedIn (consensus : Consensus) (transaction : Transaction) : Option Int := do
  let sprout ← sumMoney consensus (transaction.joinSplits.map Zcash.Pools.Sprout.JoinSplit.vpubNew)
  let sapling := if transaction.saplingBalance > 0 then transaction.saplingBalance else 0
  let withSapling ← checkedAdd consensus sprout sapling
  let withOrchard ← match transaction.orchard with
    | none => some withSapling
    | some bundle => checkedAdd consensus withSapling (max bundle.valueBalance 0)
  match transaction.ironwood with
  | none => some withOrchard
  | some bundle => checkedAdd consensus withOrchard (max bundle.valueBalance 0)

/-- Zebra's signed coinbase output coordinate: transparent outputs less the
complete Sapling, Orchard, and Ironwood value balances. -/
def coinbaseOutputValue (consensus : Consensus) (coinbase : Transaction) : Option Int := do
  let transparent ← outputValue consensus coinbase
  let sapling ← checkedSignedSub consensus transparent coinbase.saplingBalance
  let orchard ← checkedSignedSub consensus sapling (Zcash.Pools.Orchard.Historical.balance coinbase.orchard)
  checkedSignedSub consensus orchard (Zcash.Pools.Orchard.Historical.balance coinbase.ironwood)

/-- Apply the lockbox debit one configured output at a time. This retains
Zebra's checked subtraction order rather than relying on an aggregate rewrite. -/
def checkedSubtractLockboxDisbursements (consensus : Consensus) :
    Int → List LockboxDisbursement → Option Int
  | total, [] => some total
  | total, disbursement :: disbursements => do
      let next ← checkedSignedSub consensus total disbursement.value
      checkedSubtractLockboxDisbursements consensus next disbursements

/-- Construct the signed deferred delta in the oracle's precise checked order:
begin with the contribution from the already checked total subsidy and debit
each configured lockbox output. -/
def checkedDeferredNetChange (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : Option Int :=
  let contribution := deferredContribution rules consensus height totalSubsidy
  if signedMoneyRange consensus contribution then
    checkedSubtractLockboxDisbursements consensus contribution
      (if rules.exactCoinbase then scheduledLockboxDisbursements consensus height else [])
  else none

/-- Run every reward stage once. The coinbase and funding consumers receive
the same total subsidy and reserve successor; none re-derive the schedule. -/
def checkedCoinbaseClaimAndDelta (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (coinbaseValue fees parentReserve : Int) : Option CheckedReward := do
  let (totalSubsidy, nsm) ← checkedNsmAccounting rules consensus height fees parentReserve
  let deferredNetChange ← checkedDeferredNetChange rules consensus height totalSubsidy
  let _ ← checkedSignedAdd consensus coinbaseValue deferredNetChange
  let _ ← checkedAdd consensus totalSubsidy nsm.minerFees
  some {
    claim := coinbaseClaim rules consensus height totalSubsidy coinbaseValue nsm.minerFees
    deferredNetChange
    totalSubsidy
    nextNsmValueBalance := nsm.childReserve
  }

@[inline] def checkedCoinbaseClaim (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (coinbaseValue fees parentReserve : Int) : Option Bool :=
  (checkedCoinbaseClaimAndDelta rules consensus height coinbaseValue fees parentReserve).map
    CheckedReward.claim

def founderSatisfied (rules : RewardRules) (subsidy : Subsidy) (height : Nat) (coinbase : Transaction) : Bool :=
  match foundersPayment rules subsidy height with
  | none => true
  | some required => coinbase.outputs.any (fun output => output = required)


def shieldedFundingMatch (output : RecoveredOutput) (payment : FundingPayment) : Bool :=
  payment.recipient.kind = .sapling && output.value = payment.value &&
    output.recipient = payment.recipient.scriptPubKey

def transparentFundingMatch (output : Output) (payment : FundingPayment) : Bool :=
  payment.recipient.kind = .transparent && output.value = payment.value &&
    output.scriptPubKey = payment.recipient.scriptPubKey

/-- One removal operation is shared by direct funding and lockbox disbursement
obligations, so a physical output occurrence cannot discharge both. -/
def consumeCoinbaseOutputMatch (predicate : CoinbaseOutputObligation → Bool) :
    List CoinbaseOutputObligation → List CoinbaseOutputObligation :=
  let rec remove : List CoinbaseOutputObligation → Option (List CoinbaseOutputObligation)
    | [] => none
    | obligation :: rest =>
      if predicate obligation then some rest else (remove rest).map (obligation :: ·)
  fun obligations => (remove obligations).getD obligations

def shieldedCoinbaseOutputMatch (output : RecoveredOutput) : CoinbaseOutputObligation → Bool
  | .funding payment => shieldedFundingMatch output payment
  | .lockbox _ => false

def transparentCoinbaseOutputMatch (output : Output) : CoinbaseOutputObligation → Bool
  | .funding payment => transparentFundingMatch output payment
  | .lockbox disbursement =>
      output.value = disbursement.value && output.scriptPubKey = disbursement.scriptPubKey

def fundingSatisfied (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) (coinbase : Transaction) (recovered : List RecoveredOutput) : Bool :=
  let required := activeCoinbaseOutputObligations rules consensus height totalSubsidy
  let afterShielded := recovered.foldl (init := required) fun remaining output =>
    consumeCoinbaseOutputMatch (shieldedCoinbaseOutputMatch output) remaining
  let afterTransparent := coinbase.outputs.foldl (init := afterShielded) fun remaining output =>
    consumeCoinbaseOutputMatch (transparentCoinbaseOutputMatch output) remaining
  afterTransparent.isEmpty

end Zcash.Validation.Historical
