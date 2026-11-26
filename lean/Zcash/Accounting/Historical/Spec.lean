import Zcash.Accounting.Historical

namespace Zcash.Validation.Historical

open Zcash.Network.Historical Zcash.Accounting.Historical

/-- Inherited Zebra accounting begins at Canopy only for deployments that
select that oracle. Unsupported candidates never reach this transition. -/
def SourceZebraPoolScope (profile : Profile) (height : Nat) : Prop :=
  profile.zebraCompatible = true ∧ sourceActiveAt profile.consensus.activations.canopy height = true

/-- Source-level nonnegative amount domain, independent of the checker. -/
def SourceMoney (consensus : Consensus) (value : Int) : Prop :=
  0 ≤ value ∧ value ≤ consensus.subsidy.maxMoney

def SourceSignedMoney (consensus : Consensus) (value : Int) : Prop :=
  -consensus.subsidy.maxMoney ≤ value ∧ value ≤ consensus.subsidy.maxMoney

def SourceSignedPoolAmounts (consensus : Consensus) (transparent sprout sapling orchard ironwood : Int) : Prop :=
  SourceSignedMoney consensus transparent ∧ SourceSignedMoney consensus sprout ∧
    SourceSignedMoney consensus sapling ∧ SourceSignedMoney consensus orchard ∧
      SourceSignedMoney consensus ironwood

def sourceHalving (consensus : Consensus) (height : Nat) : Nat :=
  let subsidy := consensus.subsidy
  let shift := subsidy.slowStartInterval / 2
  if sourceActiveAt consensus.activations.blossom height then
    let blossom := consensus.activations.blossom.getD 0
    (((blossom - shift) * 2) + (height - blossom)) / subsidy.postBlossomHalvingInterval
  else (height - shift) / subsidy.preBlossomHalvingInterval

def sourceHalvingHeight (consensus : Consensus) (height index : Nat) : Nat :=
  let subsidy := consensus.subsidy
  let shift := subsidy.slowStartInterval / 2
  if sourceActiveAt consensus.activations.blossom height then
    let blossom := consensus.activations.blossom.getD 0
    subsidy.postBlossomHalvingInterval * index - 2 * (blossom - shift) + blossom
  else subsidy.preBlossomHalvingInterval * index + shift

def sourceBlockSubsidy (consensus : Consensus) (height : Nat) : Int :=
  let subsidy := consensus.subsidy
  let shift := subsidy.slowStartInterval / 2
  if height < shift then (subsidy.maxSubsidy / subsidy.slowStartInterval) * height
  else if height < subsidy.slowStartInterval then (subsidy.maxSubsidy / subsidy.slowStartInterval) * (height + 1)
  else
    let base := if sourceActiveAt consensus.activations.blossom height then subsidy.maxSubsidy / 2
      else subsidy.maxSubsidy
    if sourceHalving consensus height ≥ 64 then 0 else base / (2 ^ sourceHalving consensus height)

def sourceLastFoundersHeight (consensus : Consensus) (height : Nat) : Nat :=
  sourceHalvingHeight consensus height 1 - 1

def sourceFoundersPayment (consensus : Consensus) (height : Nat) : Option Output :=
  if sourceActiveAt consensus.activations.canopy height || height = 0 ||
      height > sourceLastFoundersHeight consensus height then none
  else
    let founders := consensus.subsidy.founders
    if founders.isEmpty then none else
      let preLast := consensus.subsidy.preBlossomHalvingInterval + consensus.subsidy.slowStartInterval / 2 - 1
      let adjusted := if sourceActiveAt consensus.activations.blossom height then
        let blossom := consensus.activations.blossom.getD 0
        blossom + (height - blossom) / 2
      else height
      let interval := (preLast + founders.size) / founders.size
      match founders[adjusted / interval]? with
      | none => none
      | some founder => some { value := sourceBlockSubsidy consensus height / 5, scriptPubKey := founder.scriptPubKey }

def SourceFoundersPayment (consensus : Consensus) (height : Nat) (coinbase : Transaction) : Prop :=
  match sourceFoundersPayment consensus height with
  | none => True
  | some required => required ∈ coinbase.outputs


def SourceShieldedFundingMatch (output : RecoveredOutput) (payment : FundingPayment) : Prop :=
  payment.recipient.kind = .sapling ∧ output.value = payment.value ∧
    output.recipient = payment.recipient.scriptPubKey

def SourceTransparentFundingMatch (output : Output) (payment : FundingPayment) : Prop :=
  payment.recipient.kind = .transparent ∧ output.value = payment.value ∧
    output.scriptPubKey = payment.recipient.scriptPubKey



/-- Shared ordered consumption for every transparent-or-recovered coinbase
obligation. The list models occurrences, not a set of destination/value keys. -/
def SourceConsumeCoinbaseOutput (eligible : CoinbaseOutputObligation → Prop) :
    List CoinbaseOutputObligation → List CoinbaseOutputObligation → Prop
  | [], after => after = []
  | obligation :: obligations, after =>
      (eligible obligation ∧ after = obligations) ∨
        (¬ eligible obligation ∧ ∃ remaining,
          SourceConsumeCoinbaseOutput eligible obligations remaining ∧ after = obligation :: remaining)

def SourceShieldedCoinbaseOutputMatch (output : RecoveredOutput) :
    CoinbaseOutputObligation → Prop
  | .funding payment => SourceShieldedFundingMatch output payment
  | .lockbox _ => False

def SourceTransparentCoinbaseOutputMatch (output : Output) :
    CoinbaseOutputObligation → Prop
  | .funding payment => SourceTransparentFundingMatch output payment
  | .lockbox disbursement =>
      output.value = disbursement.value ∧ output.scriptPubKey = disbursement.scriptPubKey

def SourceConsumeCoinbaseOutputs (eligible : α → CoinbaseOutputObligation → Prop) :
    List α → List CoinbaseOutputObligation → List CoinbaseOutputObligation → Prop
  | [], before, after => after = before
  | output :: outputs, before, after =>
      ∃ remaining, SourceConsumeCoinbaseOutput (eligible output) before remaining ∧
        SourceConsumeCoinbaseOutputs eligible outputs remaining after
/-- Independently specified signed ZIP-207 address periods. -/
def sourceFundingAddressPeriod (consensus : Consensus) (height : Nat) : Int :=
  let subsidy := consensus.subsidy
  let shift := subsidy.slowStartInterval / 2
  let first :=
    if sourceActiveAt consensus.activations.blossom height then
      let blossom := consensus.activations.blossom.getD 0
      subsidy.postBlossomHalvingInterval - 2 * (blossom - shift) + blossom
    else subsidy.preBlossomHalvingInterval + shift
  if subsidy.fundingPeriodLength = 0 then 0
  else ((height : Int) + subsidy.postBlossomHalvingInterval - first) / subsidy.fundingPeriodLength

def sourceFundingPeriodIndex (consensus : Consensus) (stream : FundingStream) (height : Nat) : Nat :=
  Int.toNat (sourceFundingAddressPeriod consensus height -
    sourceFundingAddressPeriod consensus stream.startHeight)

def sourceFundingRecipientAt (consensus : Consensus) (stream : FundingStream) (height : Nat) :
    Option FundingRecipient :=
  match stream.recipients[0]? with
  | some FundingRecipient.deferred => some FundingRecipient.deferred
  | _ => stream.recipients[sourceFundingPeriodIndex consensus stream height]?

def sourceFundingShare (subsidy : Int) (stream : FundingStream) : Int :=
  (subsidy * stream.numerator) / stream.denominator

def sourceFundingObligation (consensus : Consensus) (height : Nat)
    (stream : FundingStream) : Option FundingObligation :=
  if !sourceActiveAt consensus.activations.canopy height ||
      !(stream.startHeight ≤ height && height < stream.endHeight) then none
  else
    let subsidy := sourceBlockSubsidy consensus height
    if subsidy = 0 then none
    else (sourceFundingRecipientAt consensus stream height).map fun recipient =>
      { streamId := stream.id, recipient, value := sourceFundingShare subsidy stream }

def SourceFundingObligation (consensus : Consensus) (height : Nat)
    (stream : FundingStream) (obligation : FundingObligation) : Prop :=
  sourceFundingObligation consensus height stream = some obligation

def sourceActiveFundingObligations (consensus : Consensus) (height : Nat) : List FundingObligation :=
  consensus.subsidy.fundingStreams.toList.foldl (init := []) fun obligations stream =>
    match sourceFundingObligation consensus height stream with
    | none => obligations
    | some obligation => obligation :: obligations

def sourceActiveFundingPayments (consensus : Consensus) (height : Nat) : List FundingPayment :=
  (sourceActiveFundingObligations consensus height).foldl (init := []) fun payments obligation =>
    match obligation.recipient with
    | .direct recipient =>
        { streamId := obligation.streamId, recipient, value := obligation.value } :: payments
    | .deferred => payments

/-- Independently stated activation-only disbursement schedule. -/
def sourceScheduledLockboxDisbursements (consensus : Consensus) (height : Nat) :
    List LockboxDisbursement :=
  if consensus.activations.nu6_1 = some height then consensus.subsidy.lockboxDisbursements.toList else []

def sourceActiveCoinbaseOutputObligations (consensus : Consensus) (height : Nat) :
    List CoinbaseOutputObligation :=
  (sourceActiveFundingPayments consensus height).map .funding ++
    (if sourceActiveAt consensus.activations.nu6 height then
      (sourceScheduledLockboxDisbursements consensus height).map .lockbox else [])

def sourceDeferredContribution (consensus : Consensus) (height : Nat) : Int :=
  if !sourceActiveAt consensus.activations.nu6 height then 0
  else
    (sourceActiveFundingObligations consensus height).foldl (init := 0) fun total obligation =>
      match obligation.recipient with
      | .direct _ => total
      | .deferred => total + obligation.value

/-- `L`, the separately scheduled activation disbursement, is never folded
into a contribution-only funding stream. -/
def sourceDeferredDisbursement (consensus : Consensus) (height : Nat) : Int :=
  if !sourceActiveAt consensus.activations.nu6 height then 0
  else (sourceScheduledLockboxDisbursements consensus height).foldl (init := 0)
    fun total disbursement => total + disbursement.value

/-- The operational deferred-coordinate delta, with its explicit sign. -/
def sourceDeferredNetChange (consensus : Consensus) (height : Nat) : Int :=
  sourceDeferredContribution consensus height - sourceDeferredDisbursement consensus height

/-- An independently stated checked subtraction trace. Each scheduled lockbox
output is debited in order, retaining the source's signed intermediate domain. -/
def SourceCheckedDeferredDebits (consensus : Consensus) :
    Int → List LockboxDisbursement → Int → Prop
  | total, [], result => result = total
  | total, disbursement :: disbursements, result =>
      SourceSignedMoney consensus total ∧ SourceSignedMoney consensus disbursement.value ∧
        SourceSignedMoney consensus (total - disbursement.value) ∧
          SourceCheckedDeferredDebits consensus (total - disbursement.value) disbursements result

/-- The source-visible checked stage for `C - L`. It is stronger than merely
bounding the resulting signed delta because it retains every debit stage. -/
def SourceCheckedDeferredNetChange (consensus : Consensus) (height : Nat) : Prop :=
  SourceSignedMoney consensus (sourceDeferredContribution consensus height) ∧
    SourceCheckedDeferredDebits consensus (sourceDeferredContribution consensus height)
      (if sourceActiveAt consensus.activations.nu6 height then
        sourceScheduledLockboxDisbursements consensus height else [])
      (sourceDeferredNetChange consensus height)

def SourceCoinbaseClaim (consensus : Consensus) (height : Nat)
    (coinbaseValue fees : Int) : Prop :=
  if sourceActiveAt consensus.activations.nu6 height then
    coinbaseValue + sourceDeferredNetChange consensus height =
      sourceBlockSubsidy consensus height + fees
  else coinbaseValue ≤ sourceBlockSubsidy consensus height + fees

/-- From the signed `C - L` trace, the claimed sum `Q + δ` must stay in the
signed amount domain and the available sum `B + F` in the nonnegative domain.
The operand domains and the height-selected claim relation are separate facts. -/
structure SourceCheckedCoinbaseClaim (consensus : Consensus) (height : Nat)
    (coinbaseValue fees : Int) : Prop where
  deferred : SourceCheckedDeferredNetChange consensus height
  coinbaseBound : SourceSignedMoney consensus coinbaseValue
  deltaBound : SourceSignedMoney consensus (sourceDeferredNetChange consensus height)
  claimedBound : SourceSignedMoney consensus (coinbaseValue + sourceDeferredNetChange consensus height)
  subsidyBound : SourceMoney consensus (sourceBlockSubsidy consensus height)
  feesBound : SourceMoney consensus fees
  availableBound : SourceMoney consensus (sourceBlockSubsidy consensus height + fees)
  claim : SourceCoinbaseClaim consensus height coinbaseValue fees

def sourceFundingKey (payment : FundingPayment) : Nat × RecipientKind × ByteArray × Int :=
  (payment.streamId, payment.recipient.kind, payment.recipient.scriptPubKey, payment.value)

/-- Funding and activation disbursement obligations are consumed from one
ordered occurrence inventory: recovered Sapling outputs first, then transparent
coinbase outputs. -/
def SourceFundingSatisfied (consensus : Consensus) (height : Nat) (coinbase : Transaction)
    (recovered : List RecoveredOutput) : Prop :=
  ∃ afterShielded afterTransparent,
    SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch recovered
      (sourceActiveCoinbaseOutputObligations consensus height) afterShielded ∧
    SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch coinbase.outputs
      afterShielded afterTransparent ∧ afterTransparent = []

def SourceFundingRequirementsDistinct (consensus : Consensus) (height : Nat) : Prop :=
  ((sourceActiveFundingPayments consensus height).map sourceFundingKey).Nodup

end Zcash.Validation.Historical
