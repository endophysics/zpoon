module

public import Zcash.Experimental.NU8.Policy.Types
public import Zcash.Experimental.NU8.Zip219.RuleSpec
public import Zcash.Validation.Historical.StateInvariantSpec
public import Zcash.Validation.Historical.HistoryChainSpec

@[expose] public section

namespace Zcash.Experimental.NU8.Policy

open Zcash.Encoding.Fields Zcash.Network.Historical Zcash.Types

/-- A projection, not evidence that the supplied state is an accepted cut. -/
def Retained.ofState (state : Zcash.Validation.Historical.State) : Retained :=
  ⟨state.profile, state.height, state.tip, state.history.map (·.root)⟩

/-- Public draft metadata is intentionally separate from configured schedules. -/
def publicActivation := Zcash.Network.NU8.activation

/-- Facts selected by this component; these are not proof or state-validation results. -/
def Context.formats (_ : Context) : List Nat := [5, 6, 7]
def Context.bundlePairs (_ : Context) := Zcash.Network.NU8.activeBundleIds
def Context.signatureVariants (_ : Context) := Zcash.Network.NU8.activeSighashVariants
def Context.revision (_ : Context) : String := Fees.revision
def Context.orchardCircuit (_ : Context) : Zcash.Pools.Orchard.Historical.CircuitRevision := .postNu63
def Context.orchardCrossAddressAllowed (_ : Context) : Bool := false
def Context.saplingCoinbaseOutputsAllowed (_ : Context) : Bool := false
def Context.ironwoodActive (_ : Context) : Bool := true
def Context.historyReset (c : Context) : Bool :=
  c.profile.consensus.activations.nu8 = some c.height
def Context.maxBlockBytes (_ : Context) : Nat := 2_000_000
def Context.maxSigops (_ : Context) : Nat := 20_000
def Context.maxSaplingDescriptions (_ : Context) : Nat := 300
def Context.maxSharedDescriptions (_ : Context) : Nat := 330
def Context.maxOrchardActions (_ : Context) : Nat := 330
def Context.maxIronwoodActions (_ : Context) : Nat := 330
def Context.lockTimeThreshold (_ : Context) : Nat := 500_000_000
def Context.expiryInclusive (_ : Context) : Bool := true
def Context.sproutJoinSplitsAllowed (_ : Context) : Bool := false
def Context.orchardCoinbaseAllowed (_ : Context) : Bool := false
def Context.saplingOrdinarySpendsAllowed (_ : Context) : Bool := true
def Context.parentHistory (c : Context) : Hash32 := c.block.history

/-- The selected block context always reads the old root, even at a reset. -/
def selectedContext (d : Deployment) (source : Cursor) (h : Zcash.Header.Wire.View)
    (root : Hash32) : Context :=
  let p := d.retained.profile
  let height := d.retained.height + 1
  let cut : Fees.Cut :=
    { profile := p.profileSha256
      revision := Fees.revision
      activation := p.consensus.activations.nu8
      maxSubsidy := p.consensus.subsidy.maxSubsidy
      parentId := d.retained.tip.toWireBytes
      parent := d.retained.height
      height := height }
  let block : Block.Context :=
    { epoch := Zcash.Network.NU8.branchId.toNat
      cut := cut
      history := root
      mode := .historyAuthorization }
  { deployment := d
    source := source
    time := h.time.toNat
    block := block }

/-- Independent configured-overlay interval and original-parent binding. A missing
successor is an explicit open-ended configured interval, not public metadata. -/
def Selected (d : Deployment) (source : Cursor) (h : Zcash.Header.Wire.View) (c : Context) : Prop :=
  Zip219.Deployment d.retained.profile ∧
  (match d.retained.profile.consensus.activations.nu8 with
    | none => False
    | some start => start ≤ d.retained.height + 1) ∧
  (match d.retained.profile.consensus.activations.nu8, d.stop with
    | some start, some stop => start < stop ∧ stop < UInt32.size
    | _, _ => True) ∧
  (match d.stop with
    | none => True
    | some stop => d.retained.height + 1 < stop) ∧
  d.retained.height + 1 < UInt32.size ∧
  source.Valid ∧ h.cursor = source ∧ h.parentHash = d.retained.tip ∧
  (match d.retained.history with
    | none => False
    | some root => c = selectedContext d source h root)

/-- History and invariant certificates are separate, explicit premises. -/
def CertifiedRetained (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (blocks : List Zcash.Validation.Historical.CheckedHistory.AcceptedOccurrence)
    (state : Zcash.Validation.Historical.State) (r : Retained) : Prop :=
  r = Retained.ofState state ∧ Zcash.Validation.Historical.StateInvariant state ∧
    Zcash.Validation.Historical.CheckedHistory.HistoryOf hash blocks state

end Zcash.Experimental.NU8.Policy
