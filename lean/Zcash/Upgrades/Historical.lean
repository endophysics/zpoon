module

public import Zcash.Header.Historical
public import Zcash.Accounting.Historical
public import Zcash.Commitments.Historical
public import Zcash.Network.Public
public import Zcash.Pools.Orchard.Historical

@[expose] public section

namespace Zcash.Upgrades.Historical

open Zcash.Network.Historical Zcash.Commitments.Historical

/-- Named historical policy revisions. These are selected by candidate height;
they are neither transaction versions nor provider capabilities. -/
inductive Era where
  | sprout
  | overwinter
  | sapling
  | blossom
  | heartwood
  | canopy
  | nu5
  | nu6
  | nu6_1
  | nu6_2
  | nu6_3
  | nu7
  | unsupportedNu7
  deriving DecidableEq, BEq

def Era.hasOrchard : Era → Bool
  | .nu5 | .nu6 | .nu6_1 | .nu6_2 | .nu6_3 | .nu7 => true
  | _ => false

def Era.hasIronwood : Era → Bool
  | .nu6_3 | .nu7 => true
  | _ => false

def Era.orchardCircuit : Era → Option Zcash.Pools.Orchard.Historical.CircuitRevision
  | .nu5 | .nu6 | .nu6_1 => some .insecurePreNu62
  | .nu6_2 => some .fixedPostNu62
  | .nu6_3 | .nu7 => some .postNu63
  | _ => none

def branchId : Era → Nat
  | .sprout => 0x00000000
  | .overwinter => 0x5ba81b19
  | .sapling => 0x76b809bb
  | .blossom => 0x2bb40e60
  | .heartwood => 0xf5b9230b
  | .canopy => 0xe9ff75a6
  | .nu5 => ((Zcash.Network.branchId .nu5).getD 0).toNat
  | .nu6 => 0xc8e71055
  | .nu6_1 => ((Zcash.Network.branchId .nu6_1).getD 0).toNat
  | .nu6_2 => ((Zcash.Network.branchId .nu6_2).getD 0).toNat
  | .nu6_3 => ((Zcash.Network.branchId .nu6_3).getD 0).toNat
  | .nu7 | .unsupportedNu7 => ((Zcash.Network.branchId .nu7).getD 0).toNat

/-- Deployment facts supplied to the selector. History reset is a candidate
effect (applied after validation of the parent commitment). -/
structure ParentContext where
  height : Nat

structure CandidateContext where
  parent : ParentContext
  height : Nat

def historyRequired (consensus : Consensus) (height : Nat) : Bool :=
  activeAt consensus.activations.heartwood height

def historyResets (consensus : Consensus) (height : Nat) : Bool :=
  consensus.activations.heartwood = some height || consensus.activations.canopy = some height ||
    consensus.activations.nu5 = some height || consensus.activations.nu6 = some height ||
    consensus.activations.nu6_1 = some height || consensus.activations.nu6_2 = some height ||
    consensus.activations.nu6_3 = some height ||
    (consensus.nu7.isSome && consensus.activations.nu7 = some height)

/-- Complete historical policy for a supported candidate. Domain revisions
and deployment parameters are separate from the name of the selected era. -/
structure Policy where
  era : Era
  format : Zcash.Transaction.Historical.Format
  sprout : Zcash.Pools.Sprout.HistoricalRules
  sapling : Zcash.Pools.Sapling.HistoricalRules
  orchard : Bool
  ironwood : Bool
  orchardForbidden : Bool
  orchardCircuit : Option Zcash.Pools.Orchard.Historical.CircuitRevision
  orchardCanonicalProofs : Bool
  spacing : Zcash.Header.Historical.Spacing
  rewards : Zcash.Accounting.Historical.RewardRules
  headerRoot : HeaderRoot
  history : HistoryRule
  deriving DecidableEq, BEq

@[inline] def spacingAt (consensus : Consensus) (height : Nat) : Zcash.Header.Historical.Spacing :=
  Zcash.Header.Historical.targetSpacingAt consensus height

@[inline] def rewardsAt (consensus : Consensus) (height : Nat) : Zcash.Accounting.Historical.RewardRules :=
  ⟨Zcash.Accounting.Historical.emissionAt (activeAt consensus.activations.blossom height)
      consensus.activations.blossom (if consensus.nu7.isSome then consensus.activations.nu7 else none),
      activeAt consensus.activations.canopy height, activeAt consensus.activations.nu6 height⟩

/-- The runner selects Zebra beginning at Canopy for Zebra-compatible deployments.
Only supported transitions reach the accounting checks. -/
@[inline] def checkedChainPoolsAt (profile : Profile) (height : Nat) : Bool :=
  profile.zebraCompatible && activeAt profile.consensus.activations.canopy height

@[inline] def plaintextVersionAt (consensus : Consensus) (height : Nat) : Nat :=
  if activeAt consensus.activations.canopy height then 2 else 1

@[simp] def formatFor : Era → Zcash.Transaction.Historical.Format
  | .sprout => .legacy
  | .overwinter => .overwinteredV3
  | .sapling | .blossom | .heartwood | .canopy => .overwinteredV4
  | .nu5 | .nu6 | .nu6_1 | .nu6_2 => .nu5
  | .nu6_3 | .unsupportedNu7 => .nu6_3
  | .nu7 => .nu7

@[simp] def rootFor (heartwoodStart : Bool) : Era → HeaderRoot
  | .sprout | .overwinter => .unchecked
  | .sapling | .blossom => .sapling
  | .heartwood => if heartwoodStart then .activationZero else .parentHistory
  | .canopy => .parentHistory
  | .nu5 | .nu6 | .nu6_1 | .nu6_2 | .nu6_3 | .nu7 | .unsupportedNu7 => .historyAndAuthorization

/-- Compose the selected historical revisions and the height-dependent
deployment policy. Only the selector decides which era applies. -/
@[inline] def policy (consensus : Consensus) (height : Nat) (era : Era) : Policy :=
  let sapling := !(era = .sprout || era = .overwinter)
  { era
    format := formatFor era
    sprout := ⟨if sapling then .groth16 else .phgr,
      if era = .canopy || era.hasOrchard then .forbidden else .permitted⟩
    sapling := ⟨sapling, era = .heartwood || era = .canopy || era.hasOrchard,
      plaintextVersionAt consensus height⟩
    orchard := era.hasOrchard
    ironwood := era.hasIronwood
    orchardForbidden := orchardActionsDisabled consensus height
    orchardCircuit := era.orchardCircuit
    orchardCanonicalProofs := activeAt consensus.activations.nu6_2 height || era.hasIronwood
    spacing := spacingAt consensus height
    rewards := rewardsAt consensus height
    headerRoot := rootFor (consensus.activations.heartwood = some height) era
    history := ⟨historyRequired consensus height, historyResets consensus height, branchId era⟩ }

@[simp] theorem policy_era (consensus : Consensus) (height : Nat) (era : Era) :
    (policy consensus height era).era = era := rfl

inductive PolicySelection where
  | selected (policy : Policy)
  | invalidDeployment
  | unresolvedCandidate
  | unsupportedNu7
  | unsupportedNu8
  deriving DecidableEq, BEq

def eraAtUnchecked (activations : Activations) (height : Nat) : Era :=
  if activeAt activations.nu6_2 height then .nu6_2
  else if activeAt activations.nu6_1 height then .nu6_1
  else if activeAt activations.nu6 height then .nu6
  else if activeAt activations.nu5 height then .nu5
  else if activeAt activations.canopy height then .canopy
  else if activeAt activations.heartwood height then .heartwood
  else if activeAt activations.blossom height then .blossom
  else if activeAt activations.sapling height then .sapling
  else if activeAt activations.overwinter height then .overwinter
  else .sprout

/-- Executable height selector; preparation and snapshots use the same era. -/
def eraAt (consensus : Consensus) (height : Nat) : Option Era :=
  if !validActivations consensus.activations then none
  else if activeAt consensus.activations.nu8 height then none
  else if activeAt consensus.activations.nu7 height then
    if consensus.nu7.isNone then some .unsupportedNu7
    else if validNu7Parameters consensus then some .nu7 else none
  else if activeAt consensus.activations.nu6_3 height then some .nu6_3
  else some (eraAtUnchecked consensus.activations height)

/-- Source selection uses the highest scheduled active era. An unparameterized
NU7 height is a legacy support boundary, not a transaction-level rule. -/
def sourceEraAt (consensus : Consensus) (height : Nat) : Option Era :=
  let a := consensus.activations
  if !validActivations a then none
  else if sourceActiveAt a.nu8 height then none
  else if sourceActiveAt a.nu7 height then
    match consensus.nu7 with
    | none => some .unsupportedNu7
    | some _ => if validNu7Parameters consensus then some .nu7 else none
  else
    let newestFirst : List (Era × Option Nat) := [
      (.nu6_3, a.nu6_3), (.nu6_2, a.nu6_2), (.nu6_1, a.nu6_1), (.nu6, a.nu6),
      (.nu5, a.nu5), (.canopy, a.canopy), (.heartwood, a.heartwood),
      (.blossom, a.blossom), (.sapling, a.sapling), (.overwinter, a.overwinter)]
    some (newestFirst.foldr (fun entry older =>
      if sourceActiveAt entry.2 height then entry.1 else older) .sprout)

theorem eraAt_matches_source (consensus : Consensus) (height : Nat) :
    eraAt consensus height = sourceEraAt consensus height := by
  have active (activation : Option Nat) :
      activeAt activation height = sourceActiveAt activation height := by
    cases activation <;> rfl
  cases valid : validActivations consensus.activations
  · simp [eraAt, sourceEraAt, valid]
  · cases nu8 : sourceActiveAt consensus.activations.nu8 height
    · cases nu7 : sourceActiveAt consensus.activations.nu7 height
      · cases nu63 : sourceActiveAt consensus.activations.nu6_3 height <;>
          simp [eraAt, sourceEraAt, valid, active, nu8, nu7, nu63, eraAtUnchecked, List.foldr]
      · cases parameters : consensus.nu7 <;>
          simp [eraAt, sourceEraAt, valid, active, nu8, nu7, parameters]
    · simp [eraAt, sourceEraAt, valid, active, nu8]

theorem eraAt_nu6_3_active (consensus : Consensus) (height : Nat)
    (selected : eraAt consensus height = some .nu6_3) :
    activeAt consensus.activations.nu6_3 height = true := by
  cases nu63 : activeAt consensus.activations.nu6_3 height with
  | true => rfl
  | false =>
    cases valid : validActivations consensus.activations with
    | false => simp [eraAt, valid] at selected
    | true =>
      cases nu8 : activeAt consensus.activations.nu8 height with
      | true => simp [eraAt, valid, nu8] at selected
      | false =>
        cases nu7 : activeAt consensus.activations.nu7 height with
        | false =>
          have unchecked : eraAtUnchecked consensus.activations height = .nu6_3 := by
            simpa [eraAt, valid, nu8, nu7, nu63] using selected
          unfold eraAtUnchecked at unchecked
          repeat' (first | contradiction | split at unchecked)
        | true =>
          cases legacy : consensus.nu7 with
          | none => simp [eraAt, valid, nu8, nu7, legacy] at selected
          | some _ =>
            cases params : validNu7Parameters consensus <;>
              simp [eraAt, valid, nu8, nu7, legacy, params] at selected

/-- Resolve the rules and ordered transition for a candidate. The replay uses
this on its genesis-checked deployment; callers with a raw profile use `selectPolicy`. -/
def selectAt (consensus : Consensus) (candidate : CandidateContext) : PolicySelection :=
  if candidate.height != candidate.parent.height + 1 then .unresolvedCandidate
  else match eraAt consensus candidate.height with
    | some .unsupportedNu7 => .unsupportedNu7
    | some era => .selected (policy consensus candidate.height era)
    | none => if validActivations consensus.activations &&
        activeAt consensus.activations.nu8 candidate.height then .unsupportedNu8 else .invalidDeployment

theorem selectAt_next (consensus : Consensus) (parent : Nat) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ =
      match eraAt consensus (parent + 1) with
      | some .unsupportedNu7 => .unsupportedNu7
      | some era => .selected (policy consensus (parent + 1) era)
      | none => if validActivations consensus.activations &&
          activeAt consensus.activations.nu8 (parent + 1) then .unsupportedNu8 else .invalidDeployment := by
  simp [selectAt]

/-- NU8 is a deployment boundary, not a supported execution era. -/
theorem selectAt_nu8_unsupported (consensus : Consensus) (parent : Nat)
    (valid : validActivations consensus.activations = true)
    (active : activeAt consensus.activations.nu8 (parent + 1) = true) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .unsupportedNu8 := by
  simp [selectAt_next, eraAt, valid, active]

/-- The independent source selector admits no era at the NU8 boundary. -/
theorem sourceEraAt_nu8_excluded (consensus : Consensus) (height : Nat)
    (active : sourceActiveAt consensus.activations.nu8 height = true) :
    sourceEraAt consensus height = none := by
  simp [sourceEraAt, active]

/-- The historical execution interval is selected by two bound deployment
heights, not the provider version or the presence of newer upgrade names. -/
theorem selectAt_nu5_interval (consensus : Consensus) (parent start stop : Nat)
    (valid : validActivations consensus.activations = true)
    (nu5 : consensus.activations.nu5 = some start)
    (nu6 : consensus.activations.nu6 = some stop)
    (lower : start ≤ parent + 1) (upper : parent + 1 < stop)
    (beforeBoundary : activeAt consensus.activations.nu6_1 (parent + 1) = false) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .selected (policy consensus (parent + 1) .nu5) := by
  have later : ¬ stop ≤ parent + 1 := by omega
  have beforeNu62 := notActiveNu62_of_notActiveNu61 _ _ valid beforeBoundary
  have beforeNu63 := notActiveNu63_of_notActiveNu62 _ _ valid beforeNu62
  have beforeNu7 := notActiveNu7_of_notActiveNu63 _ _ valid beforeNu63
  have beforeNu8 := notActiveNu8_of_notActiveNu7 _ _ valid beforeNu7
  simp [selectAt_next, eraAt, valid, beforeNu8, beforeNu7, beforeNu63, eraAtUnchecked, beforeNu62, beforeBoundary]
  simp [activeAt, nu5, nu6, lower, later]

theorem selectAt_nu6_interval (consensus : Consensus) (parent start stop : Nat)
    (valid : validActivations consensus.activations = true)
    (nu6 : consensus.activations.nu6 = some start)
    (nu6_1 : consensus.activations.nu6_1 = some stop)
    (lower : start ≤ parent + 1) (upper : parent + 1 < stop) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .selected (policy consensus (parent + 1) .nu6) := by
  have later : ¬ stop ≤ parent + 1 := by omega
  have inactive : activeAt consensus.activations.nu6_1 (parent + 1) = false := by
    simp [activeAt, nu6_1, later]
  have beforeNu62 := notActiveNu62_of_notActiveNu61 _ _ valid inactive
  have beforeNu63 := notActiveNu63_of_notActiveNu62 _ _ valid beforeNu62
  have beforeNu7 := notActiveNu7_of_notActiveNu63 _ _ valid beforeNu63
  have beforeNu8 := notActiveNu8_of_notActiveNu7 _ _ valid beforeNu7
  simp [selectAt_next, eraAt, valid, beforeNu8, beforeNu7, beforeNu63, eraAtUnchecked, beforeNu62, inactive]
  simp [activeAt, nu6, lower]

theorem selectAt_nu6_1_interval (consensus : Consensus) (parent start stop : Nat)
    (valid : validActivations consensus.activations = true)
    (nu6_1 : consensus.activations.nu6_1 = some start)
    (nu6_2 : consensus.activations.nu6_2 = some stop)
    (lower : start ≤ parent + 1) (upper : parent + 1 < stop) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .selected (policy consensus (parent + 1) .nu6_1) := by
  have later : ¬ stop ≤ parent + 1 := by omega
  have beforeNu62 : activeAt consensus.activations.nu6_2 (parent + 1) = false := by
    simp [activeAt, nu6_2, later]
  have beforeNu63 := notActiveNu63_of_notActiveNu62 _ _ valid beforeNu62
  have beforeNu7 := notActiveNu7_of_notActiveNu63 _ _ valid beforeNu63
  have beforeNu8 := notActiveNu8_of_notActiveNu7 _ _ valid beforeNu7
  simp [selectAt_next, eraAt, valid, beforeNu8, beforeNu7, beforeNu63, eraAtUnchecked, beforeNu62]
  simp [activeAt, nu6_1, lower]

theorem selectAt_nu6_2_interval (consensus : Consensus) (parent start : Nat)
    (valid : validActivations consensus.activations = true)
    (nu6_2 : consensus.activations.nu6_2 = some start) (lower : start ≤ parent + 1)
    (upper : ∀ stop, consensus.activations.nu6_3 = some stop → parent + 1 < stop) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .selected (policy consensus (parent + 1) .nu6_2) := by
  have beforeNu63 : activeAt consensus.activations.nu6_3 (parent + 1) = false := by
    cases cutoff : consensus.activations.nu6_3 with
    | none => simp [activeAt]
    | some stop => simp [activeAt, Nat.not_le.mpr (upper stop cutoff)]
  have beforeNu7 := notActiveNu7_of_notActiveNu63 _ _ valid beforeNu63
  have beforeNu8 := notActiveNu8_of_notActiveNu7 _ _ valid beforeNu7
  simp [selectAt_next, eraAt, valid, beforeNu8, beforeNu7, beforeNu63, eraAtUnchecked]
  simp [activeAt, nu6_2, lower]

theorem selectAt_nu6_3_interval (consensus : Consensus) (parent start stop : Nat)
    (valid : validActivations consensus.activations = true)
    (nu6_3 : consensus.activations.nu6_3 = some start)
    (nu7 : consensus.activations.nu7 = some stop)
    (lower : start ≤ parent + 1) (upper : parent + 1 < stop) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .selected (policy consensus (parent + 1) .nu6_3) := by
  have later : ¬ stop ≤ parent + 1 := by omega
  have beforeNu7 : activeAt consensus.activations.nu7 (parent + 1) = false := by
    simp [activeAt, nu7, later]
  have beforeNu8 := notActiveNu8_of_notActiveNu7 _ _ valid beforeNu7
  simp [selectAt_next, eraAt, valid, beforeNu8, beforeNu7]
  simp [activeAt, nu6_3, lower]

theorem selectAt_nu7_unsupported (consensus : Consensus) (parent stop : Nat)
    (valid : validActivations consensus.activations = true)
    (nu7 : consensus.activations.nu7 = some stop) (legacy : consensus.nu7 = none)
    (lower : stop ≤ parent + 1)
    (beforeNu8 : activeAt consensus.activations.nu8 (parent + 1) = false) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .unsupportedNu7 := by
  simp [selectAt_next, eraAt, valid, beforeNu8]
  simp [activeAt, nu7, legacy, lower]

theorem selectAt_nu7 (consensus : Consensus) (parent start : Nat) (parameters : Nu7Parameters)
    (valid : validActivations consensus.activations = true)
    (parametersValid : validNu7Parameters consensus = true)
    (nu7 : consensus.activations.nu7 = some start) (policyBound : consensus.nu7 = some parameters)
    (active : start ≤ parent + 1)
    (beforeNu8 : activeAt consensus.activations.nu8 (parent + 1) = false) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .selected (policy consensus (parent + 1) .nu7) := by
  have nu7Active : activeAt consensus.activations.nu7 (parent + 1) = true := by
    simp [activeAt, nu7, active]
  have optIn : consensus.nu7.isNone = false := by simp [policyBound]
  have selected : eraAt consensus (parent + 1) = some .nu7 := by
    simp only [eraAt, valid, beforeNu8, nu7Active, optIn, parametersValid,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [selectAt_next, selected]

theorem nu6_2_activation_policy (consensus : Consensus) (height : Nat)
    (activation : consensus.activations.nu6_2 = some height) :
    let selected := policy consensus height .nu6_2
    selected.orchardCircuit = some .fixedPostNu62 ∧
      selected.orchardCanonicalProofs = true ∧ selected.orchardForbidden = false ∧
      selected.history.reset = true := by
  simp [policy, Era.orchardCircuit, activeAt, orchardActionsDisabled, historyResets, activation]

theorem nu6_3_activation_policy (consensus : Consensus) (height : Nat)
    (activation : consensus.activations.nu6_3 = some height) :
    let selected := policy consensus height .nu6_3
    selected.format = .nu6_3 ∧ selected.orchard = true ∧ selected.ironwood = true ∧
      selected.orchardCircuit = some .postNu63 ∧ selected.orchardCanonicalProofs = true ∧
      selected.history.reset = true := by
  simp [policy, Era.hasOrchard, Era.hasIronwood, Era.orchardCircuit, historyResets, activation]

theorem nu5_carries_canopy_rewards (consensus : Consensus) (height : Nat) :
    (policy consensus height .nu5).rewards = (policy consensus height .canopy).rewards := rfl

def selectPolicy (deployment : Profile) (candidate : CandidateContext) : PolicySelection :=
  match checkDeployment deployment with
  | .error _ => .invalidDeployment
  | .ok checked => selectAt checked.raw.consensus candidate

/-- Cheap preflight for callers that must stop before decoding a candidate. -/
def nu8CutoffAt (consensus : Consensus) (height : Nat) : Bool :=
  let activations := consensus.activations
  activeAt activations.nu8 height && validActivations activations

theorem nu8CutoffAt_selectAt (consensus : Consensus) (parent : Nat)
    (boundary : nu8CutoffAt consensus (parent + 1) = true) :
    selectAt consensus ⟨⟨parent⟩, parent + 1⟩ = .unsupportedNu8 := by
  have activeValid : activeAt consensus.activations.nu8 (parent + 1) = true ∧
      validActivations consensus.activations = true := by
    simpa only [nu8CutoffAt, Bool.and_eq_true] using boundary
  exact selectAt_nu8_unsupported consensus parent activeValid.2 activeValid.1

end Zcash.Upgrades.Historical
