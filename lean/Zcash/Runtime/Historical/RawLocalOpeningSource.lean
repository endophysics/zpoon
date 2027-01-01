module

public import Zcash.Runtime.Historical.ExecutionConfig
public import Zcash.Validation.Historical.LocalHeaderGenesisProofs
public import Zcash.Validation.Historical.ConcretePedersen
public import Zcash.Validation.Historical.ConcreteSprout
public import Zcash.Runtime.Historical.RawLocalOpeningKeys
public import Zcash.Pools.Sprout.NoteTree.Proofs
import Zcash.Pools.Sapling.NoteTree.CodecProofs

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

open Zcash.Network.Historical (Profile)
open Zcash.Upgrades.Historical
open Zcash.Validation.Historical JoinSplitPlan
open Zcash.Primitives

/-- The SDK policy is independent of the height selector. Modern is allowed
wherever a caller has selected an era; legacy never supplies ZIP 215. -/
def SupportsEra (deployment : Ed25519Deployment) (era : Era) : Prop :=
  deployment = .modern ∨ signatureRevision era = .preCanopy

theorem supportsEra_iff (deployment : Ed25519Deployment) (era : Era) :
    (ExecutionConfig.local deployment).supportsEra era = true ↔ SupportsEra deployment era := by
  cases deployment with
  | modern => simp [ExecutionConfig.supportsEra, ExecutionConfig.deployment,
      Ed25519Deployment.supports, SupportsEra]
  | legacy =>
    cases h : signatureRevision era <;> simp [ExecutionConfig.supportsEra,
      ExecutionConfig.deployment, Ed25519Deployment.supports, SupportsEra, h] <;> decide

/-- The two original cache fields for each pool must describe the canonical
empty cache, not merely a frontier decoding to some admissible tree. -/
structure EmptyCaches (profile : Profile) : Prop where
  sproutRoot : profile.consensus.genesis.emptySproutRoot =
    Zcash.Pools.Sprout.NoteTree.root Zcash.Pools.Sprout.NoteTree.empty
  sproutFrontier : profile.consensus.genesis.emptySproutFrontier =
    Zcash.Pools.Sprout.NoteTree.encode Zcash.Pools.Sprout.NoteTree.empty
  saplingRoot : profile.consensus.genesis.emptySaplingRoot =
    Zcash.Pools.Sapling.Statement.encodeBase
      Zcash.Primitives.Pedersen.Protocol.emptyRoots[Zcash.Pools.Sapling.NoteTree.depth]
  saplingFrontier : profile.consensus.genesis.emptySaplingFrontier =
    Zcash.Pools.Sapling.NoteTree.Codec.encode none

theorem EmptyCaches.sprout {profile} (h : EmptyCaches profile) :
    ConcreteSprout.checkProfile profile = true :=
  Zcash.Pools.Sprout.NoteTree.emptyMatches_iff.mpr ⟨h.sproutRoot, h.sproutFrontier⟩

theorem EmptyCaches.sapling {profile} (h : EmptyCaches profile) :
    ConcretePedersen.checkProfile profile = true :=
  decide_eq_true ⟨h.saplingRoot, h.saplingFrontier⟩

theorem EmptyCaches.saplingAgreement {profile} (h : EmptyCaches profile) :
    SaplingTreeValidation.InitialRootAgreement Zcash.Primitives.Pedersen.Protocol.tree profile := by
  refine ⟨h.saplingRoot.trans ?_, ?_⟩
  · rw [Zcash.Primitives.Pedersen.Protocol.emptyRoots_reference]
  · rw [h.saplingFrontier]
    exact Zcash.Pools.Sapling.NoteTree.Codec.encode_format _

/-- Original profile-bound genesis, canonical initial caches, and the SDK
policy at the independently selected genesis era. No decoder or startup
success and no information about later accepted blocks is supplied. -/
structure Source (deployment : Ed25519Deployment) (profile : Profile) (raw : ByteArray) : Prop where
  genesis : LocalHeader.GenesisInput profile raw
  caches : EmptyCaches profile
  schedule : ∃ era, sourceEraAt profile.consensus 0 = some era ∧ SupportsEra deployment era

theorem Source.checkProfile {deployment profile raw} (source : Source deployment profile raw) :
    (ExecutionConfig.local deployment).checkProfile profile = .ok () := by
  obtain ⟨era, atGenesis, supports⟩ := source.schedule
  rw [← eraAt_matches_source] at atGenesis
  simp [ExecutionConfig.checkProfile, atGenesis, (supportsEra_iff _ _).mpr supports, pure, Except.pure]

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening
