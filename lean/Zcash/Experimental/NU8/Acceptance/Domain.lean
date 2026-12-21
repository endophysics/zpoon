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
  co.subsidy.fundingStreams.all (fun s => s.endHeight < UInt32.size) = true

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
