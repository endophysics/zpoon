import Zcash.Accounting.Historical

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
begin with the contribution and debit each configured lockbox output. -/
def checkedDeferredNetChange (rules : RewardRules) (consensus : Consensus) (height : Nat) :
    Option Int :=
  let contribution := deferredContribution rules consensus height
  if signedMoneyRange consensus contribution then
    checkedSubtractLockboxDisbursements consensus contribution
      (if rules.exactCoinbase then scheduledLockboxDisbursements consensus height else [])
  else none

/-- Run every checked coinbase stage once, returning the signed delta actually
used by the claim. -/
def checkedCoinbaseClaimAndDelta (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (coinbaseValue fees : Int) : Option (Bool × Int) := do
  let deferredNetChange ← checkedDeferredNetChange rules consensus height
  let _ ← checkedSignedAdd consensus coinbaseValue deferredNetChange
  let _ ← checkedAdd consensus (blockSubsidy rules.emission consensus.subsidy height) fees
  some (coinbaseClaim rules consensus height coinbaseValue fees, deferredNetChange)

@[inline] def checkedCoinbaseClaim (rules : RewardRules) (consensus : Consensus) (height : Nat)
    (coinbaseValue fees : Int) : Option Bool :=
  (checkedCoinbaseClaimAndDelta rules consensus height coinbaseValue fees).map Prod.fst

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

def fundingSatisfied (rules : RewardRules) (consensus : Consensus) (height : Nat) (coinbase : Transaction)
    (recovered : List RecoveredOutput) : Bool :=
  let required := activeCoinbaseOutputObligations rules consensus height
  let afterShielded := recovered.foldl (init := required) fun remaining output =>
    consumeCoinbaseOutputMatch (shieldedCoinbaseOutputMatch output) remaining
  let afterTransparent := coinbase.outputs.foldl (init := afterShielded) fun remaining output =>
    consumeCoinbaseOutputMatch (transparentCoinbaseOutputMatch output) remaining
  afterTransparent.isEmpty

end Zcash.Validation.Historical
