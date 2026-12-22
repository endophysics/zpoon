module

public import Zcash.Experimental.NU8.Acceptance.State
public import Zcash.Header.Historical.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical Zcash.Header.Historical Zcash.Network.Historical

namespace Deployment

/-- The selected formats use height expiry below the lock-time threshold.
This is a representation ceiling, not a scheduled network upgrade. -/
def heightLimit : Nat := 500_000_000

def required (co : Consensus) (h : Nat) : Nat := averagingWindowAt co h + medianTimeWindow

def Equihash (p : Pow) : Prop :=
  (p.equihashN = 48 ∧ p.equihashK = 5) ∨ (p.equihashN = 200 ∧ p.equihashK = 9)

instance (p : Pow) : Decidable (Equihash p) := by unfold Equihash; infer_instance

/-- Integer representability of the consensus DTO, independently of consensus
validity. Optional values are checked when present, never treated as sentinels.
The fixed-width target is encoded as a 32-byte hash. -/
def WireIntegers (co : Consensus) : Prop :=
  (Zip219.schedule co.activations).all (fun h => h.all (· < 2^32)) = true ∧
  co.pow.equihashN < 2^32 ∧ co.pow.equihashK < 2^32 ∧
  co.pow.powLimit < 2^256 ∧ co.pow.averagingWindow < 2^32 ∧
  co.pow.maxAdjustUp < 2^32 ∧ co.pow.maxAdjustDown < 2^32 ∧
  co.pow.preBlossomSpacing < 2^32 ∧ co.pow.postBlossomSpacing < 2^32 ∧
  co.pow.minDifficultyAfterParentHeight.all (· < 2^32) = true ∧
  -(2^63 : Int) ≤ co.subsidy.maxMoney ∧ co.subsidy.maxMoney < 2^63 ∧
  -(2^63 : Int) ≤ co.subsidy.maxSubsidy ∧ co.subsidy.maxSubsidy < 2^63 ∧
  co.subsidy.slowStartInterval < 2^32 ∧ co.subsidy.preBlossomHalvingInterval < 2^32 ∧
  co.subsidy.postBlossomHalvingInterval < 2^32 ∧ co.subsidy.coinbaseMaturity < 2^32 ∧
  co.subsidy.fundingPeriodLength < 2^32 ∧
  co.subsidy.fundingStreams.all (fun s =>
    s.id < 2^32 && s.startHeight < 2^32 && s.endHeight < 2^32 &&
    s.numerator < 2^32 && s.denominator < 2^32) = true ∧
  co.subsidy.lockboxDisbursements.all (fun d =>
    -(2^63 : Int) ≤ d.value && d.value < 2^63) = true ∧
  co.exceptions.localFutureSeconds < 2^32 ∧
  co.exceptions.mtpFutureFirstHeight.all (· < 2^32) = true ∧
  co.exceptions.mtpFutureSeconds < 2^32 ∧
  co.exceptions.sproutBalanceCheckpoint.all (fun c =>
    c.height < 2^32 && -(2^63 : Int) ≤ c.value && c.value < 2^63) = true ∧
  co.orchardRestrictionStart.all (· < 2^32) = true ∧
  co.nu7.all (fun n => -(2^63 : Int) ≤ n.initialNsmValueBalance &&
    n.initialNsmValueBalance < 2^63 && n.nsmReissuanceHeight < 2^32) = true ∧
  co.nu8Stop.all (· < 2^32) = true

instance (co : Consensus) : Decidable (WireIntegers co) := by
  unfold WireIntegers
  infer_instance

/-- The non-integer restrictions of the historical consensus DTO. These
are per-vector transport limits, not consensus block resource limits. -/
def WireEncoding (co : Consensus) : Prop :=
  co.genesis.rawHex.utf8ByteSize ≤ 2 * 268435456 ∧ co.genesis.rawHex.length % 2 = 0 ∧
  co.genesis.rawHex.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) = true ∧
  co.genesis.emptySproutFrontier.size ≤ 268435456 ∧ co.genesis.emptySaplingFrontier.size ≤ 268435456 ∧
  co.subsidy.founders.size ≤ 2000000 ∧ co.subsidy.fundingStreams.size ≤ 2000000 ∧
  co.subsidy.lockboxDisbursements.size ≤ 2000000 ∧
  co.subsidy.founders.all (fun f => f.scriptPubKey.size ≤ 268435456) = true ∧
  co.subsidy.lockboxDisbursements.all (fun d => d.scriptPubKey.size ≤ 268435456) = true ∧
  co.subsidy.fundingStreams.all (fun s => s.recipients.size ≤ 2000000 &&
    s.recipients.all (fun r => match r with
      | .deferred => true
      | .direct a => a.scriptPubKey.size ≤ 268435456)) = true

instance (co : Consensus) : Decidable (WireEncoding co) := by
  unfold WireEncoding
  infer_instance

def WireRepresentable (co : Consensus) : Prop := WireIntegers co ∧ WireEncoding co

instance (co : Consensus) : Decidable (WireRepresentable co) := by
  unfold WireRepresentable
  infer_instance

/-- Additional conditions on top of the inherited deployment, funding and
ZIP 218/235 arithmetic rules. A stop is exclusive and cannot enable an era. -/
def Parameters (co : Consensus) (a : Nat) : Prop :=
  co.activations.nu8 = some a ∧ co.nu7.isSome = true ∧
  co.activations.nu7.isSome = true ∧ 1 < co.activations.nu7.getD 0 ∧
  co.activations.nu7.getD 0 < a ∧ a < heightLimit ∧
  co.nu8Stop.all (fun endHeight => a < endHeight && endHeight < UInt32.size) = true ∧
  co.pow.maxAdjustDown < UInt32.size ∧ co.exceptions.localFutureSeconds < UInt32.size ∧
  co.exceptions.mtpFutureSeconds < UInt32.size ∧
  co.subsidy.postBlossomHalvingInterval < UInt32.size ∧
  co.subsidy.fundingStreams.all (fun s => s.endHeight < UInt32.size) = true ∧
  WireRepresentable co

instance (co a) : Decidable (Parameters co a) := by unfold Parameters; infer_instance

/-- Independent of the selector and of the existence of any accepted block.
`Zip219.Deployment` includes inherited `validDeployment`, u32 activation
heights and the signed monetary range. -/
def Admissible (p : Profile) (a : Nat) : Prop :=
  Zip219.Deployment p ∧ Parameters p.consensus a ∧ Equihash p.consensus.pow ∧
  required p.consensus a ≤ a

def enabled (p : Profile) (a : Nat) : Bool :=
  Zip219.validProfile p && decide (Parameters p.consensus a) &&
    decide (Equihash p.consensus.pow) && required p.consensus a ≤ a

inductive Phase where
  | historical | modern (activation : Nat)
  deriving DecidableEq, Repr

/-- Classify an unsupported *deployment*, never an invalid block. The CLI
also distinguishes malformed parameters from unavailable capabilities. -/
def exclusion (p : Profile) (a : Nat) : String :=
  if ¬ Equihash p.consensus.pow then "equihash parameters"
  else if ¬ Parameters p.consensus a ∨ Zip219.validProfile p = false then "parameters"
  else "historical window"

def Within (p : Profile) (height : Nat) : Prop :=
  height < heightLimit ∧ p.consensus.nu8Stop.all (fun stop => height < stop) = true

instance (p height) : Decidable (Within p height) := by unfold Within; infer_instance

/-- Candidate height, not parent height. An unscheduled profile is not a
modern deployment; this endpoint neither guesses a date nor changes the
historical era selector. -/
def select (p : Profile) (height : Nat) : Except Failure Phase :=
  match p.consensus.activations.nu8 with
  | none => .error (.unsupported "unscheduled")
  | some a =>
    if enabled p a = false then .error (.unsupported (exclusion p a))
    else if ¬ Within p height then
      .error (.unsupported (if heightLimit ≤ height then "height" else "successor"))
    else if a ≤ height then .ok (.modern a) else .ok .historical

end Deployment

def scope (s : State) (generation : Nat) (x : Branch.Input) : Scope :=
  ⟨s,s.profile.consensus.nu8Stop,⟨⟨x.raw,0,x.raw.size⟩,generation,2000000,2000000⟩,x.receivedAt⟩

def ActivationCut (s : State) : Prop := s.profile.consensus.activations.nu8 = some (s.height + 1)

def Configured (s : State) : Prop :=
  Deployment.enabled s.profile (s.profile.consensus.activations.nu8.getD 0) = true

/-- Format/capability domain only. Reachability, exact MMR interpretation,
ordered UTXO provenance and cryptographic validity are separate propositions. -/
def Supported (q : Scope) : Prop :=
  Configured q.before ∧ q.stop = q.before.profile.consensus.nu8Stop ∧
  q.before.profile.consensus.activations.nu8.getD 0 ≤ q.before.height + 1 ∧
  Deployment.Within q.before.profile (q.before.height + 1) ∧
  q.before.headers.size = Deployment.required q.before.profile.consensus (q.before.height + 1) ∧
  q.before.history.isSome = true ∧ q.input.cursor.position = 0 ∧
  q.input.cursor.limit = q.input.cursor.bytes.size ∧ q.input.job < 2^64 ∧ q.receivedAt < 2^64 ∧
  q.input.countBudget ≤ 2000000 ∧ q.input.budget ≤ 2000000

instance (s : State) : Decidable (Configured s) := by unfold Configured; infer_instance
instance (q : Scope) : Decidable (Supported q) := by unfold Supported; infer_instance

def domainFailure (q : Scope) : Failure :=
  match Deployment.select q.before.profile (q.before.height + 1) with
  | .error e => e
  | .ok .historical => .unsupported "before activation"
  | .ok (.modern _) =>
    if q.stop ≠ q.before.profile.consensus.nu8Stop then .stale "deployment boundary"
    else if q.before.history.isNone || q.before.headers.size != Deployment.required q.before.profile.consensus (q.before.height + 1)
      then .unsupported "retained context"
    else .operational "input extent or resource bounds"

end Zcash.Experimental.NU8.Acceptance
