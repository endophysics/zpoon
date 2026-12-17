module

public import Zcash.Accounting.Historical.Nsm

@[expose] public section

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

/-- The independently stated adjusted halving index. When NU7 applies, the
elapsed pre-NU7 interval is expressed in triple-spacing units before the
remaining candidate heights are added. -/
def sourceHalving (consensus : Consensus) (height : Nat) : Nat :=
  let subsidy := consensus.subsidy
  let shift := subsidy.slowStartInterval / 2
  if sourceActiveAt consensus.activations.blossom height then
    let blossom := consensus.activations.blossom.getD 0
    match consensus.nu7, consensus.activations.nu7 with
    | some _, some activation =>
        if activation ≤ height then
          let elapsedAtActivation := (blossom - shift) * 2 + (activation - blossom)
          (nu7SpacingRatio * elapsedAtActivation + (height - activation)) /
            (nu7SpacingRatio * subsidy.postBlossomHalvingInterval)
        else
          ((blossom - shift) * 2 + (height - blossom)) / subsidy.postBlossomHalvingInterval
    | _, _ =>
        ((blossom - shift) * 2 + (height - blossom)) / subsidy.postBlossomHalvingInterval
  else (height - shift) / subsidy.preBlossomHalvingInterval

/-- The explicit arithmetic domain in which the closed-form first-halving
calculation agrees with the schedule. `validDeployment` intentionally does
not imply these premises: legacy scheduled cutoffs may remain outside NU7. -/
structure FundingScheduleCoherent (consensus : Consensus) : Prop where
  preBlossomPositive : 0 < consensus.subsidy.preBlossomHalvingInterval
  postBlossomDouble :
    consensus.subsidy.postBlossomHalvingInterval =
      2 * consensus.subsidy.preBlossomHalvingInterval
  fundingPeriod :
    consensus.subsidy.fundingPeriodLength =
      consensus.subsidy.postBlossomHalvingInterval / 48
  fundingPeriodPositive : 0 < consensus.subsidy.fundingPeriodLength
  blossomAfterShift : ∀ blossom, consensus.activations.blossom = some blossom →
    consensus.subsidy.slowStartInterval / 2 ≤ blossom
  explicitNu7AfterBlossom : ∀ parameters, consensus.nu7 = some parameters →
    ∃ blossom activation, consensus.activations.blossom = some blossom ∧
      consensus.activations.nu7 = some activation ∧ blossom ≤ activation

/-- The first height at which the source schedule reaches halving one. -/
def SourceFirstHalvingHeight (consensus : Consensus) (height : Nat) : Prop :=
  sourceHalving consensus height = 1 ∧
    ∀ earlier, earlier < height → sourceHalving consensus earlier ≠ 1

/-- The signed numerator of ZIP-207's address-period floor. Before activation
the common factor of three is retained so the same expression covers the
partial period carried into explicit NU7. -/
def sourceFundingPeriodNumerator (consensus : Consensus) (first height : Nat) : Int :=
  let phase : Int := (consensus.subsidy.postBlossomHalvingInterval : Int) - first
  match consensus.nu7, consensus.activations.nu7 with
  | some _, some activation =>
      3 * ((height : Int) + phase) - 2 * max 0 ((height : Int) - activation)
  | _, _ => (height : Int) + phase

def sourceFundingPeriodDenominator (consensus : Consensus) : Int :=
  match consensus.nu7, consensus.activations.nu7 with
  | some _, some _ => 3 * (consensus.subsidy.fundingPeriodLength : Int)
  | _, _ => consensus.subsidy.fundingPeriodLength

/-- An independent ZIP-207 address-period meaning. Its witness is a first
halving of the source schedule, rather than a copied candidate-height formula. -/
def SourceFundingAddressPeriod (consensus : Consensus) (height : Nat) (period : Int) : Prop :=
  ∃ first, SourceFirstHalvingHeight consensus first ∧
    period = if (consensus.subsidy.fundingPeriodLength : Int) = 0 then 0
      else sourceFundingPeriodNumerator consensus first height /
        sourceFundingPeriodDenominator consensus

/-- Recipient selection is the nonnegative conversion of the signed
ZIP-207 period difference. -/
def SourceFundingPeriodIndex (consensus : Consensus) (stream : FundingStream)
    (height index : Nat) : Prop :=
  ∃ startPeriod heightPeriod,
    SourceFundingAddressPeriod consensus stream.startHeight startPeriod ∧
      SourceFundingAddressPeriod consensus height heightPeriod ∧
        index = Int.toNat (heightPeriod - startPeriod)

def sourceHalvingHeight (consensus : Consensus) (height index : Nat) : Nat :=
  let subsidy := consensus.subsidy
  let shift := subsidy.slowStartInterval / 2
  if sourceActiveAt consensus.activations.blossom height then
    let blossom := consensus.activations.blossom.getD 0
    subsidy.postBlossomHalvingInterval * index - 2 * (blossom - shift) + blossom
  else subsidy.preBlossomHalvingInterval * index + shift

/-- Scheduled subsidy only. NSM reissuance is a parent-reserve-dependent
component of `sourceTotalBlockSubsidy`, not an alternate schedule. -/
def sourceBlockSubsidy (consensus : Consensus) (height : Nat) : Int :=
  let subsidy := consensus.subsidy
  let shift := subsidy.slowStartInterval / 2
  if height < shift then (subsidy.maxSubsidy / subsidy.slowStartInterval) * height
  else if height < subsidy.slowStartInterval then (subsidy.maxSubsidy / subsidy.slowStartInterval) * (height + 1)
  else
    let postBlossomBase := subsidy.maxSubsidy / 2
    let base :=
      if sourceActiveAt consensus.activations.blossom height then
        match consensus.nu7, consensus.activations.nu7 with
        | some _, some activation => if activation ≤ height then postBlossomBase / nu7SpacingRatio else postBlossomBase
        | _, _ => postBlossomBase
      else subsidy.maxSubsidy
    if sourceHalving consensus height ≥ 64 then 0 else base / (2 ^ sourceHalving consensus height)

def sourceNsmActive (consensus : Consensus) (height : Nat) : Bool :=
  match consensus.nu7, consensus.activations.nu7 with
  | some _, some activation => sourceActiveAt (some activation) height
  | _, _ => false

/-- The stored reserve is zero at the activation candidate, where the seed is
interpreted only as the logical parent used by ZIP-237 arithmetic. -/
def sourceNsmLogicalParentReserve (consensus : Consensus) (height : Nat)
    (storedParentReserve : Int) : Int :=
  match consensus.nu7, consensus.activations.nu7 with
  | some parameters, some activation =>
      if height = activation then parameters.initialNsmValueBalance else storedParentReserve
  | _, _ => storedParentReserve

def sourceNsmReissuanceActive (consensus : Consensus) (height : Nat) : Bool :=
  match consensus.nu7 with
  | none => false
  | some parameters => sourceNsmActive consensus height && parameters.nsmReissuanceHeight ≤ height

/-- ZIP-235's aggregate-fee contribution is delegated to the independent NSM
arithmetic source only once NU7 is active. -/
def sourceNsmFeeContribution (consensus : Consensus) (height : Nat) (fees : Int) : Int :=
  if sourceNsmActive consensus height then nsmFeeContribution fees else 0

def sourceMinerFees (consensus : Consensus) (height : Nat) (fees : Int) : Int :=
  if sourceNsmActive consensus height then nsmMinerFees fees else fees

def sourceNsmNumerator (consensus : Consensus) : Nat :=
  if consensus.nu7.isSome then nsmFractionNumerator consensus else 0

def sourceAdditionalBlockSubsidy (consensus : Consensus) (height : Nat)
    (storedParentReserve : Int) : Int :=
  match consensus.nu7 with
  | none => 0
  | some _ =>
      nsmAdditionalSubsidy (sourceNsmLogicalParentReserve consensus height storedParentReserve)
        (nsmFractionNumerator consensus) (sourceNsmReissuanceActive consensus height)

/-- Total subsidy combines the height-only scheduled component and the
logical-parent-reserve-dependent reissuance component. -/
def sourceTotalBlockSubsidy (consensus : Consensus) (height : Nat)
    (storedParentReserve : Int) : Int :=
  sourceBlockSubsidy consensus height +
    sourceAdditionalBlockSubsidy consensus height storedParentReserve

def sourceNsmReserveDebit (consensus : Consensus) (height : Nat)
    (storedParentReserve : Int) : Int :=
  if sourceNsmActive consensus height then
    sourceNsmLogicalParentReserve consensus height storedParentReserve -
      sourceAdditionalBlockSubsidy consensus height storedParentReserve
  else 0

/-- The stored parent remains zero through the activation candidate. Later
children use the materialized reserve; the activation's seed is logical only. -/
def SourceNsmParentReserve (consensus : Consensus) (height : Nat)
    (storedParentReserve : Int) : Prop :=
  match consensus.nu7, consensus.activations.nu7 with
  | none, _ => storedParentReserve = 0
  | some _, some activation =>
      if height ≤ activation then storedParentReserve = 0
      else SourceMoney consensus storedParentReserve
  | _, _ => False

/-- The stored child reserve is zero before activation. At activation and
later, debit the interpreted parent reserve before adding the aggregate-fee
contribution, including when reissuance begins at activation. -/
def sourceNextNsmValueBalance (consensus : Consensus) (height : Nat)
    (storedParentReserve fees : Int) : Int :=
  match consensus.nu7, consensus.activations.nu7 with
  | none, _ => 0
  | some _, some activation =>
      if height < activation then 0
      else sourceNsmReserveDebit consensus height storedParentReserve +
        sourceNsmFeeContribution consensus height fees
  | _, _ => 0

def sourceNsmExpectedChange (consensus : Consensus) (height : Nat)
    (fees storedParentReserve : Int) : NsmChange :=
  {
    minerFees := sourceMinerFees consensus height fees
    feeContribution := sourceNsmFeeContribution consensus height fees
    additionalSubsidy := sourceAdditionalBlockSubsidy consensus height storedParentReserve
    childReserve := sourceNextNsmValueBalance consensus height storedParentReserve fees
  }

/-- The source counterpart of the one selected reward path. Before NU7 it
checks gross fees unchanged; from activation it delegates every NSM arithmetic
bound and intermediate to the independent shared source trace. -/
def SourceNsmAccounting (consensus : Consensus) (height : Nat)
    (fees storedParentReserve totalSubsidy : Int) (change : NsmChange) : Prop :=
  SourceNsmParentReserve consensus height storedParentReserve ∧
    totalSubsidy = sourceTotalBlockSubsidy consensus height storedParentReserve ∧
      change = sourceNsmExpectedChange consensus height fees storedParentReserve ∧
        (if sourceNsmActive consensus height then
          SourceNsmTransition consensus.subsidy.maxMoney fees
            (sourceNsmLogicalParentReserve consensus height storedParentReserve)
            (sourceNsmNumerator consensus) (sourceNsmReissuanceActive consensus height) change
        else
          SourceMoney consensus fees ∧ SourceMoney consensus (sourceBlockSubsidy consensus height))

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
/-- Operational source accounting uses the one common arithmetic path, so a
source/executor edit cannot create a second candidate-height formula.
`SourceFundingAddressPeriod` is the independent relational ZIP-207 meaning. -/
def sourceFundingAddressPeriod (consensus : Consensus) (height : Nat) : Int :=
  fundingAddressPeriod consensus height

def sourceFundingPeriodIndex (consensus : Consensus) (stream : FundingStream) (height : Nat) : Nat :=
  Int.toNat (sourceFundingAddressPeriod consensus height -
    sourceFundingAddressPeriod consensus stream.startHeight)

def sourceFundingRecipientAt (consensus : Consensus) (stream : FundingStream) (height : Nat) :
    Option FundingRecipient :=
  match stream.recipients[0]? with
  | some FundingRecipient.deferred => some FundingRecipient.deferred
  | _ => stream.recipients[sourceFundingPeriodIndex consensus stream height]?

def sourceFundingShare (totalSubsidy : Int) (stream : FundingStream) : Int :=
  (totalSubsidy * stream.numerator) / stream.denominator

def sourceFundingObligation (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) (stream : FundingStream) : Option FundingObligation :=
  if !sourceActiveAt consensus.activations.canopy height ||
      !(stream.startHeight ≤ height && height < stream.endHeight) || totalSubsidy = 0 then none
  else (sourceFundingRecipientAt consensus stream height).map fun recipient =>
    { streamId := stream.id, recipient, value := sourceFundingShare totalSubsidy stream }

def SourceFundingObligation (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) (stream : FundingStream) (obligation : FundingObligation) : Prop :=
  sourceFundingObligation consensus height totalSubsidy stream = some obligation

def sourceActiveFundingObligations (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : List FundingObligation :=
  consensus.subsidy.fundingStreams.toList.foldl (init := []) fun obligations stream =>
    match sourceFundingObligation consensus height totalSubsidy stream with
    | none => obligations
    | some obligation => obligation :: obligations

def sourceActiveFundingPayments (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : List FundingPayment :=
  (sourceActiveFundingObligations consensus height totalSubsidy).foldl (init := []) fun payments obligation =>
    match obligation.recipient with
    | .direct recipient =>
        { streamId := obligation.streamId, recipient, value := obligation.value } :: payments
    | .deferred => payments

/-- Independently stated activation-only disbursement schedule. -/
def sourceScheduledLockboxDisbursements (consensus : Consensus) (height : Nat) :
    List LockboxDisbursement :=
  if consensus.activations.nu6_1 = some height then consensus.subsidy.lockboxDisbursements.toList else []

def sourceActiveCoinbaseOutputObligations (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : List CoinbaseOutputObligation :=
  (sourceActiveFundingPayments consensus height totalSubsidy).map .funding ++
    (if sourceActiveAt consensus.activations.nu6 height then
      (sourceScheduledLockboxDisbursements consensus height).map .lockbox else [])

def sourceDeferredContribution (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : Int :=
  if !sourceActiveAt consensus.activations.nu6 height then 0
  else
    (sourceActiveFundingObligations consensus height totalSubsidy).foldl (init := 0) fun total obligation =>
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
def sourceDeferredNetChange (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : Int :=
  sourceDeferredContribution consensus height totalSubsidy -
    sourceDeferredDisbursement consensus height

/-- An independently stated checked subtraction trace. Each scheduled lockbox
output is debited in order, retaining the source's signed intermediate domain. -/
def SourceCheckedDeferredDebits (consensus : Consensus) :
    Int → List LockboxDisbursement → Int → Prop
  | total, [], result => result = total
  | total, disbursement :: disbursements, result =>
      SourceSignedMoney consensus total ∧ SourceSignedMoney consensus disbursement.value ∧
        SourceSignedMoney consensus (total - disbursement.value) ∧
          SourceCheckedDeferredDebits consensus (total - disbursement.value) disbursements result

/-- The source-visible checked stage for `C - L`, parameterized by the exact
total subsidy that has already been admitted for this candidate. -/
def SourceCheckedDeferredNetChange (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : Prop :=
  SourceSignedMoney consensus (sourceDeferredContribution consensus height totalSubsidy) ∧
    SourceCheckedDeferredDebits consensus (sourceDeferredContribution consensus height totalSubsidy)
      (if sourceActiveAt consensus.activations.nu6 height then
        sourceScheduledLockboxDisbursements consensus height else [])
      (sourceDeferredNetChange consensus height totalSubsidy)

def SourceCoinbaseClaim (consensus : Consensus) (height : Nat)
    (coinbaseValue fees parentReserve : Int) : Prop :=
  let totalSubsidy := sourceTotalBlockSubsidy consensus height parentReserve
  let minerFees := sourceMinerFees consensus height fees
  if sourceActiveAt consensus.activations.nu6 height then
    coinbaseValue + sourceDeferredNetChange consensus height totalSubsidy =
      totalSubsidy + minerFees
  else coinbaseValue ≤ totalSubsidy + minerFees

/-- The source trace retains the independent, stage-by-stage `NsmCheckedTrace`
inside `nsm`, plus the signed deferred and exact coinbase stages. -/
structure SourceCheckedCoinbaseClaim (consensus : Consensus) (height : Nat)
    (coinbaseValue fees parentReserve : Int) : Prop where
  /-- The checked path's schedule guard rejects malformed active parameters. -/
  parentReserveValid : SourceNsmParentReserve consensus height parentReserve
  nsm : SourceNsmAccounting consensus height fees parentReserve
    (sourceTotalBlockSubsidy consensus height parentReserve)
    (sourceNsmExpectedChange consensus height fees parentReserve)
  deferred : SourceCheckedDeferredNetChange consensus height
    (sourceTotalBlockSubsidy consensus height parentReserve)
  coinbaseBound : SourceSignedMoney consensus coinbaseValue
  deltaBound : SourceSignedMoney consensus
    (sourceDeferredNetChange consensus height (sourceTotalBlockSubsidy consensus height parentReserve))
  claimedBound : SourceSignedMoney consensus
    (coinbaseValue + sourceDeferredNetChange consensus height
      (sourceTotalBlockSubsidy consensus height parentReserve))
  availableBound : SourceMoney consensus
    (sourceTotalBlockSubsidy consensus height parentReserve + sourceMinerFees consensus height fees)
  claim : SourceCoinbaseClaim consensus height coinbaseValue fees parentReserve

def sourceFundingKey (payment : FundingPayment) : Nat × RecipientKind × ByteArray × Int :=
  (payment.streamId, payment.recipient.kind, payment.recipient.scriptPubKey, payment.value)

/-- Funding and activation disbursement obligations are consumed from one
ordered occurrence inventory: recovered Sapling outputs first, then transparent
coinbase outputs, all derived from the checked total subsidy. -/
def SourceFundingSatisfied (consensus : Consensus) (height : Nat) (totalSubsidy : Int)
    (coinbase : Transaction) (recovered : List RecoveredOutput) : Prop :=
  ∃ afterShielded afterTransparent,
    SourceConsumeCoinbaseOutputs SourceShieldedCoinbaseOutputMatch recovered
      (sourceActiveCoinbaseOutputObligations consensus height totalSubsidy) afterShielded ∧
    SourceConsumeCoinbaseOutputs SourceTransparentCoinbaseOutputMatch coinbase.outputs
      afterShielded afterTransparent ∧ afterTransparent = []

def SourceFundingRequirementsDistinct (consensus : Consensus) (height : Nat)
    (totalSubsidy : Int) : Prop :=
  ((sourceActiveFundingPayments consensus height totalSubsidy).map sourceFundingKey).Nodup

end Zcash.Validation.Historical
