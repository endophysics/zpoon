module

public import Std
public import Zcash.Types

@[expose] public section

namespace Zcash.Network.Historical

open Zcash.Types

/-- The consensus genesis projection is supplied by the source-bound deployment,
rather than being a second set of network constants in a worker. -/
structure Genesis where
  blockHash : Hash32
  rawSha256 : Hash32
  rawHex : String
  emptySproutRoot : Hash32
  emptySproutFrontier : ByteArray
  emptySaplingRoot : Hash32
  emptySaplingFrontier : ByteArray
  deriving DecidableEq, BEq

structure Activations where
  overwinter : Option Nat
  sapling : Option Nat
  blossom : Option Nat
  heartwood : Option Nat
  canopy : Option Nat
  nu5 : Option Nat
  nu6 : Option Nat := none
  nu6_1 : Option Nat := none
  /-- `none` in a configured deployment means no scheduled NU6.2, not an unknown height. -/
  nu6_2 : Option Nat := none
  /-- `none` means no scheduled successor to the NU6.2 interval. -/
  nu6_3 : Option Nat := none
  /-- `none` in a configured deployment means no scheduled NU7. -/
  nu7 : Option Nat := none
  /-- A configured NU8 cutoff is unsupported by this historical validator. -/
  nu8 : Option Nat := none
  deriving DecidableEq, BEq

structure Pow where
  equihashN : Nat
  equihashK : Nat
  powLimit : Nat
  averagingWindow : Nat
  maxAdjustUp : Nat
  maxAdjustDown : Nat
  preBlossomSpacing : Nat
  postBlossomSpacing : Nat
  noRetargeting : Bool
  minDifficultyAfterParentHeight : Option Nat
  deriving DecidableEq, BEq

structure Founder where
  address : String
  scriptPubKey : ByteArray
  deriving DecidableEq, BEq

inductive RecipientKind where
  | transparent
  | sapling
  deriving DecidableEq, BEq

/-- A direct funding destination has the legacy recipient fields. Deferred
funding has no address or script and is therefore a separate constructor. -/
structure FundingAddress where
  kind : RecipientKind
  encoded : String
  scriptPubKey : ByteArray
  deriving DecidableEq, BEq

inductive FundingRecipient where
  | direct (address : FundingAddress)
  | deferred
  deriving DecidableEq, BEq

def FundingRecipient.isDeferred : FundingRecipient → Bool
  | .direct _ => false
  | .deferred => true

structure FundingStream where
  id : Nat
  startHeight : Nat
  endHeight : Nat
  numerator : Nat
  denominator : Nat
  recipients : Array FundingRecipient
  deriving DecidableEq, BEq

/-- A fixed transparent coinbase output required only at NU6.1 activation.
Address decoding and the address/script binding are checked by the native profile adapter. -/
structure LockboxDisbursement where
  address : String
  scriptPubKey : ByteArray
  value : Int
  deriving DecidableEq, BEq

structure Subsidy where
  maxMoney : Int
  maxSubsidy : Int
  slowStartInterval : Nat
  preBlossomHalvingInterval : Nat
  postBlossomHalvingInterval : Nat
  coinbaseMaturity : Nat
  coinbaseMustBeShielded : Bool
  founders : Array Founder
  fundingPeriodLength : Nat
  fundingStreams : Array FundingStream
  lockboxDisbursements : Array LockboxDisbursement := #[]
  deriving DecidableEq, BEq

structure SproutBalanceCheckpoint where
  height : Nat
  blockHash : Hash32
  value : Int
  deriving DecidableEq, BEq

structure Exceptions where
  localFutureSeconds : Nat
  mtpFutureFirstHeight : Option Nat
  mtpFutureSeconds : Nat
  zip209Enabled : Bool
  sproutBalanceCheckpoint : Option SproutBalanceCheckpoint
  deriving DecidableEq, BEq

structure Nu7Parameters where
  initialNsmValueBalance : Int
  nsmReissuanceHeight : Nat
  deriving DecidableEq, BEq

structure Consensus where
  genesis : Genesis
  activations : Activations
  pow : Pow
  subsidy : Subsidy
  exceptions : Exceptions
  orchardRestrictionStart : Option Nat := none
  /-- Scheduling NU7 alone does not authorize a legacy deployment to enter it. -/
  nu7 : Option Nu7Parameters := none
  /-- Exclusive boundary of an explicitly configured NU8 capability. This
  cannot enable any later rules; historical selection still stops at NU8. -/
  nu8Stop : Option Nat := none
  deriving DecidableEq, BEq

/-- A source-bound network deployment. -/
structure Profile where
  profileId : String
  profileSha256 : String
  consensus : Consensus
  zebraCompatible : Bool
  deriving DecidableEq, BEq

/-- Activation applicability is a deployment fact, not a worker mode flag. -/
def activeAt (activation : Option Nat) (height : Nat) : Bool :=
  match activation with
  | none => false
  | some first => first ≤ height

/-- An explicit historical NU7 policy, distinct from a legacy cutoff. -/
def nu7ActiveAt (consensus : Consensus) (height : Nat) : Bool :=
  consensus.nu7.isSome && activeAt consensus.activations.nu7 height

def nu7SpacingRatio : Nat := 3

def postNu7HalvingInterval (consensus : Consensus) : Nat :=
  nu7SpacingRatio * consensus.subsidy.postBlossomHalvingInterval

def nsmFractionDenominator : Nat := 10_000_000_000

def nsmFractionNumerator (consensus : Consensus) : Nat :=
  6_931_680_000 / postNu7HalvingInterval consensus

/-- The configured payout domain is explicit. In particular a sufficiently
large positive interval is invalid, not a valid zero-rate deployment. -/
@[simp] def validNu7Parameters (consensus : Consensus) : Bool :=
  match consensus.nu7, consensus.activations.nu7, consensus.activations.blossom with
  | none, _, _ => true
  | some parameters, some activation, some blossom =>
    1 < activation && activation % nu7SpacingRatio = 0 && blossom < activation &&
      consensus.subsidy.slowStartInterval / 2 ≤ blossom &&
      consensus.subsidy.slowStartInterval ≤ activation &&
      consensus.pow.preBlossomSpacing = 150 && consensus.pow.postBlossomSpacing = 75 &&
      consensus.subsidy.coinbaseMaturity = 100 &&
      consensus.subsidy.postBlossomHalvingInterval = 2 * consensus.subsidy.preBlossomHalvingInterval &&
      consensus.subsidy.fundingPeriodLength = consensus.subsidy.postBlossomHalvingInterval / 48 &&
      activation ≤ parameters.nsmReissuanceHeight && parameters.nsmReissuanceHeight < 500_000_000 &&
      0 ≤ parameters.initialNsmValueBalance &&
      parameters.initialNsmValueBalance ≤ consensus.subsidy.maxMoney &&
      0 < postNu7HalvingInterval consensus && 0 < nsmFractionNumerator consensus &&
      nsmFractionNumerator consensus ≤ nsmFractionDenominator
  | some _, _, _ => false

/-- The source's activation predicate, stated here so difficulty and subsidy
rules do not refer back to an executable admission checker. -/
def sourceActiveAt (activation : Option Nat) (height : Nat) : Bool :=
  match activation with
  | none => false
  | some first => first ≤ height

/-- Independent of Orchard state being active. This is the half-open interval
used by Zebra's `Network::is_orchard_temporarily_disabled`. -/
def orchardActionsDisabled (consensus : Consensus) (height : Nat) : Bool :=
  activeAt consensus.orchardRestrictionStart height &&
    !activeAt consensus.activations.nu6_2 height

def SourceOrchardRestriction (consensus : Consensus) (height : Nat) : Prop :=
  (∃ start, consensus.orchardRestrictionStart = some start ∧ start ≤ height) ∧
    ∀ stop, consensus.activations.nu6_2 = some stop → height < stop

theorem orchardActionsDisabled_source (consensus : Consensus) (height : Nat) :
    orchardActionsDisabled consensus height = true ↔ SourceOrchardRestriction consensus height := by
  cases start : consensus.orchardRestrictionStart <;>
    cases stop : consensus.activations.nu6_2 <;>
      simp [orchardActionsDisabled, SourceOrchardRestriction, activeAt, start, stop, Nat.not_le]

theorem orchardActionsDisabled_from_nu6_2 (consensus : Consensus) (height activation : Nat)
    (scheduled : consensus.activations.nu6_2 = some activation) (active : activation ≤ height) :
    orchardActionsDisabled consensus height = false := by
  simp [orchardActionsDisabled, activeAt, scheduled, active]

/-- ZIP-207's first halving is a property of the configured schedule, not of
the height at which a funding recipient is queried. A scheduled NU7 cutoff
without the matching parameter object remains on the legacy schedule. -/
def fundingFirstHalvingHeight (consensus : Consensus) : Nat :=
  let subsidy := consensus.subsidy
  let shift := subsidy.slowStartInterval / 2
  let first := subsidy.preBlossomHalvingInterval + shift
  match consensus.nu7, consensus.activations.nu7, consensus.activations.blossom with
  | some _, some activation, some blossom =>
      let blossomFirst := if blossom < first then blossom + 2 * (first - blossom) else first
      if activation < blossomFirst then activation + nu7SpacingRatio * (blossomFirst - activation)
      else blossomFirst
  | _, _, some blossom =>
      if blossom < first then blossom + 2 * (first - blossom) else first
  | _, _, none => first

/-- Preserve the signed ZIP-207 phase, including partial periods at NU7. The
difference between periods, not either period alone, is a recipient index. -/
def fundingAddressPeriod (consensus : Consensus) (height : Nat) : Int :=
  let period : Int := consensus.subsidy.fundingPeriodLength
  let phase : Int := (consensus.subsidy.postBlossomHalvingInterval : Int) -
    fundingFirstHalvingHeight consensus
  if period = 0 then 0
  else match consensus.nu7, consensus.activations.nu7 with
  | some _, some activation =>
      if activation ≤ height then
        ((nu7SpacingRatio : Int) * ((activation : Int) + phase) + ((height : Int) - activation)) /
          ((nu7SpacingRatio : Int) * period)
      else ((height : Int) + phase) / period
  | _, _ => ((height : Int) + phase) / period

def fundingPeriodIndex (consensus : Consensus) (stream : FundingStream) (height : Nat) : Nat :=
  Int.toNat (fundingAddressPeriod consensus height -
    fundingAddressPeriod consensus stream.startHeight)

def fundingRecipientAt (consensus : Consensus) (stream : FundingStream) (height : Nat) :
    Option FundingRecipient :=
  match stream.recipients[0]? with
  | some FundingRecipient.deferred => some FundingRecipient.deferred
  | _ => stream.recipients[fundingPeriodIndex consensus stream height]?

def fundingStreamActive (stream : FundingStream) (height : Nat) : Bool :=
  stream.startHeight ≤ height && height < stream.endHeight

private def sameGroup (start stop : Nat) : List FundingStream → List FundingStream × List FundingStream
  | [] => ([], [])
  | stream :: streams =>
      if stream.startHeight = start && stream.endHeight = stop then
        let grouped := sameGroup start stop streams
        (stream :: grouped.1, grouped.2)
      else ([], stream :: streams)

private def uniqueIds (seen : List Nat) : List FundingStream → Bool
  | [] => true
  | stream :: streams => !seen.contains stream.id && uniqueIds (stream.id :: seen) streams

private def hasRate (group : List FundingStream) (id numerator : Nat) : Bool :=
  group.any fun stream => stream.id = id && stream.numerator = numerator &&
    stream.denominator = 100

private def rangeGroups (fuel previousEnd : Nat) (activations : Activations)
    (streams : List FundingStream) : Bool :=
  match fuel, streams with
  | _, [] => true
  | 0, _ => false
  | fuel + 1, stream :: streams =>
      let grouped := sameGroup stream.startHeight stream.endHeight (stream :: streams)
      -- The start selects the configured group; the declared range selects payments.
      let eraRange := match activations.nu6, activations.nu6_1 with
        | some nu6, nu6_1 => stream.startHeight ≤ nu6 || nu6_1 == some stream.startHeight
        | none, none => true
        | none, some _ => false
      previousEnd ≤ stream.startHeight && stream.startHeight < stream.endHeight &&
        activeAt activations.canopy stream.startHeight && eraRange &&
        rangeGroups fuel stream.endHeight activations grouped.2

private def rateGroups (fuel : Nat) (activations : Activations)
    (streams : List FundingStream) : Bool :=
  match fuel, streams with
  | _, [] => true
  | 0, _ => false
  | fuel + 1, stream :: streams =>
      let grouped := sameGroup stream.startHeight stream.endHeight (stream :: streams)
      let valid :=
        if activeAt activations.nu6 stream.startHeight then
          grouped.1.length = 2 && uniqueIds [] grouped.1 &&
            hasRate grouped.1 2 8 && hasRate grouped.1 3 12
        else
          grouped.1.length = 3 && uniqueIds [] grouped.1 &&
            hasRate grouped.1 0 7 && hasRate grouped.1 1 5 && hasRate grouped.1 2 8
      valid && rateGroups fuel activations grouped.2

private def recipientCoverage (consensus : Consensus) (stream : FundingStream) : Bool :=
  match stream.recipients.toList with
  | [FundingRecipient.deferred] =>
      stream.id = 3 && activeAt consensus.activations.nu6 stream.startHeight
  | recipients =>
      stream.id != 3 && !recipients.isEmpty &&
        recipients.all (fun recipient =>
          match recipient with
          | FundingRecipient.direct address => !address.encoded.isEmpty && !address.scriptPubKey.isEmpty
          | FundingRecipient.deferred => false) &&
        fundingPeriodIndex consensus stream (stream.endHeight - 1) < recipients.length

/-- These are separate deployment conditions so transition proofs can cite
range, rate, and recipient-coverage facts independently. -/
@[no_expose]
def fundingRangeConditions (consensus : Consensus) : Bool :=
  let streams := consensus.subsidy.fundingStreams.toList
  rangeGroups streams.length 0 consensus.activations streams

@[no_expose]
def fundingRateConditions (consensus : Consensus) : Bool :=
  let streams := consensus.subsidy.fundingStreams.toList
  rateGroups streams.length consensus.activations streams

@[no_expose]
def fundingCoverageConditions (consensus : Consensus) : Bool :=
  consensus.subsidy.fundingStreams.toList.all (recipientCoverage consensus)

def validFundingStreams (consensus : Consensus) : Bool :=
  fundingRangeConditions consensus &&
    (fundingRateConditions consensus && fundingCoverageConditions consensus)

private def strictlyBefore (left right : Option Nat) : Bool :=
  match left, right with
  | some a, some b => a < b
  | _, _ => false

/-- Later configured upgrades may be unscheduled. A scheduled upgrade must
follow its predecessor; an omitted height does not enable unknown upgrades. -/
@[no_expose]
def validActivations (a : Activations) : Bool :=
  (a.nu6_3.isNone || strictlyBefore a.nu6_2 a.nu6_3) &&
    (a.nu7.isNone || strictlyBefore a.nu6_3 a.nu7) &&
      (!activeAt a.overwinter 0 && strictlyBefore a.overwinter a.sapling &&
        strictlyBefore a.sapling a.blossom && strictlyBefore a.blossom a.heartwood &&
        strictlyBefore a.heartwood a.canopy &&
        match a.nu5, a.nu6, a.nu6_1, a.nu6_2 with
        | none, none, none, none => true
        | some nu5, some nu6, none, none =>
          strictlyBefore a.canopy (some nu5) && nu5 < nu6
        | some nu5, some nu6, some nu6_1, none =>
          strictlyBefore a.canopy (some nu5) && nu5 < nu6 && nu6 < nu6_1
        | some nu5, some nu6, some nu6_1, some nu6_2 =>
          strictlyBefore a.canopy (some nu5) && nu5 < nu6 && nu6 < nu6_1 && nu6_1 < nu6_2
        | _, _, _, _ => false) &&
    (a.nu8.isNone || strictlyBefore a.nu7 a.nu8)

theorem notActiveNu62_of_notActiveNu61 (a : Activations) (height : Nat)
    (valid : validActivations a = true) (before : activeAt a.nu6_1 height = false) :
    activeAt a.nu6_2 height = false := by
  cases cutoff : a.nu6_2 with
  | none => simp [activeAt]
  | some stop =>
    cases nu5 : a.nu5 <;> cases nu6 : a.nu6 <;> cases nu61 : a.nu6_1 <;>
      simp [validActivations, cutoff, nu5, nu6, nu61] at valid
    simp [activeAt, nu61] at before ⊢
    omega

theorem notActiveNu63_of_notActiveNu62 (a : Activations) (height : Nat)
    (valid : validActivations a = true) (before : activeAt a.nu6_2 height = false) :
    activeAt a.nu6_3 height = false := by
  have ordered : (a.nu6_3.isNone || strictlyBefore a.nu6_2 a.nu6_3) = true := by
    simp only [validActivations, Bool.and_eq_true] at valid
    exact valid.1.1.1
  cases cutoff : a.nu6_3 with
  | none => simp [activeAt]
  | some stop =>
    cases prior : a.nu6_2 with
    | none => simp [strictlyBefore, cutoff, prior] at ordered
    | some start =>
      simp [strictlyBefore, cutoff, prior] at ordered
      simp [activeAt, prior] at before
      have below : ¬ stop ≤ height := by omega
      simp [activeAt, below]

theorem notActiveNu7_of_notActiveNu63 (a : Activations) (height : Nat)
    (valid : validActivations a = true) (before : activeAt a.nu6_3 height = false) :
    activeAt a.nu7 height = false := by
  have ordered : (a.nu7.isNone || strictlyBefore a.nu6_3 a.nu7) = true := by
    simp only [validActivations, Bool.and_eq_true] at valid
    exact valid.1.1.2
  cases cutoff : a.nu7 with
  | none => simp [activeAt]
  | some stop =>
    cases prior : a.nu6_3 with
    | none => simp [strictlyBefore, cutoff, prior] at ordered
    | some start =>
      simp [strictlyBefore, cutoff, prior] at ordered
      simp [activeAt, prior] at before
      have below : ¬ stop ≤ height := by omega
      simp [activeAt, below]

theorem notActiveNu8_of_notActiveNu7 (a : Activations) (height : Nat)
    (valid : validActivations a = true) (before : activeAt a.nu7 height = false) :
    activeAt a.nu8 height = false := by
  have ordered : (a.nu8.isNone || strictlyBefore a.nu7 a.nu8) = true := by
    simp only [validActivations, Bool.and_eq_true] at valid
    exact valid.2
  cases cutoff : a.nu8 with
  | none => simp [activeAt]
  | some stop =>
    cases prior : a.nu7 with
    | none => simp [strictlyBefore, cutoff, prior] at ordered
    | some start =>
      simp [strictlyBefore, cutoff, prior] at ordered
      simp [activeAt, prior] at before
      have below : ¬ stop ≤ height := by omega
      simp [activeAt, below]

def validLockboxDisbursements (consensus : Consensus) : Bool :=
  let outputs := consensus.subsidy.lockboxDisbursements
  let max := consensus.subsidy.maxMoney
  (outputs.isEmpty || consensus.activations.nu6_1.isSome) &&
    outputs.all (fun output =>
      !output.address.isEmpty && !output.scriptPubKey.isEmpty && 0 ≤ output.value && output.value ≤ max) &&
    outputs.foldl (fun total output => total + output.value) 0 ≤ max

def validOrchardRestriction (consensus : Consensus) : Bool :=
  match consensus.orchardRestrictionStart with
  | none => true
  | some start => activeAt consensus.activations.nu6_1 start && !activeAt consensus.activations.nu6_2 start

def validDeployment (profile : Profile) : Bool :=
  let consensus := profile.consensus
  ( !profile.profileId.isEmpty && profile.profileSha256.length = 64 &&
    validActivations consensus.activations &&
      ((consensus.pow.equihashN = 48 && consensus.pow.equihashK = 5) ||
        (consensus.pow.equihashN = 200 && consensus.pow.equihashK = 9)) &&
        consensus.pow.powLimit > 0 && consensus.pow.averagingWindow = 17 &&
          consensus.pow.maxAdjustUp ≤ 100 &&
            consensus.pow.powLimit * consensus.pow.averagingWindow < 2 ^ 256 &&
              consensus.pow.preBlossomSpacing > 0 && consensus.pow.postBlossomSpacing > 0 &&
                consensus.subsidy.slowStartInterval % 2 = 0 &&
                  consensus.subsidy.preBlossomHalvingInterval > 0 &&
                    consensus.subsidy.postBlossomHalvingInterval > 0 &&
                      consensus.subsidy.coinbaseMaturity > 0 && !consensus.subsidy.founders.isEmpty &&
                        consensus.subsidy.maxMoney ≥ 0 && consensus.subsidy.maxSubsidy ≥ 0 &&
                          consensus.subsidy.maxSubsidy ≤ consensus.subsidy.maxMoney &&
                            consensus.subsidy.fundingPeriodLength > 0 &&
                              validLockboxDisbursements consensus &&
                                validOrchardRestriction consensus && validNu7Parameters consensus) &&
      validFundingStreams consensus

theorem validDeployment_fundingStreams (profile : Profile)
    (valid : validDeployment profile = true) :
    validFundingStreams profile.consensus = true := by
  simp only [validDeployment, Bool.and_eq_true] at valid
  exact valid.2

theorem validDeployment_fundingRanges (profile : Profile)
    (valid : validDeployment profile = true) :
    fundingRangeConditions profile.consensus = true := by
  have streams := validDeployment_fundingStreams profile valid
  simp only [validFundingStreams, Bool.and_eq_true] at streams
  exact streams.1

theorem validDeployment_fundingRates (profile : Profile)
    (valid : validDeployment profile = true) :
    fundingRateConditions profile.consensus = true := by
  have streams := validDeployment_fundingStreams profile valid
  simp only [validFundingStreams, Bool.and_eq_true] at streams
  exact streams.2.1

theorem validDeployment_fundingCoverage (profile : Profile)
    (valid : validDeployment profile = true) :
    fundingCoverageConditions profile.consensus = true := by
  have streams := validDeployment_fundingStreams profile valid
  simp only [validFundingStreams, Bool.and_eq_true] at streams
  exact streams.2.2

inductive DeploymentError where
  | invalidConfiguration
  deriving DecidableEq, BEq

/-- A deployment is usable by consensus selection only after all schedule and
parameter guards have been checked. -/
structure CheckedDeployment where
  raw : Profile
  valid : validDeployment raw = true

instance : Coe CheckedDeployment Profile where
  coe checked := checked.raw

def checkDeployment (profile : Profile) : Except DeploymentError CheckedDeployment :=
  if valid : validDeployment profile then .ok { raw := profile, valid }
  else .error .invalidConfiguration

end Zcash.Network.Historical
