module

public import Zcash.Runtime.Historical.RawLocalOpeningCore
public import Zcash.Runtime.Historical.RedJubjub.LocalCompletenessEffects
import all Zcash.Runtime.Historical.RedJubjub.LocalCompletenessEffects
import all Zcash.Runtime.Historical.RedJubjub.CoveredPublication
import all Zcash.Runtime.Historical.MixedBlockProbe
import all Zcash.Runtime.Historical.RedJubjub.Gate
import all Zcash.Runtime.Historical.JoinSplitProofs
import all Init.System.ST

public section

namespace Zcash.Runtime.Historical.RedJubjub

open BranchProbe.WorkerReplay (World)
open BranchProbe.RawLocalOpening (KeySource)
open Zcash.Validation.Historical
open JoinSplitPlan (Ed25519Deployment)

/-- The selected historical proof owners loaded from the immutable opening.
These are the same keys used by the retained and covered sequential routes. -/
@[expose] def sequentialProofKeys (deployment : Ed25519Deployment) (keys : KeySource) :
    JoinSplitProofs.CoveredKeys (.local deployment) :=
  LocalCompleteness.coveredProofKeys deployment keys.groth16 keys.phgr

theorem sequentialProofRoute (deployment : Ed25519Deployment) (keys : KeySource) :
    keys.proofRoute = (sequentialProofKeys deployment keys).route :=
  (LocalCompleteness.coveredProofRoute deployment keys.groth16 keys.phgr).symm

attribute [local irreducible] Zcash.Primitives.Groth16.selectedKey
  Zcash.Primitives.Groth16.selectedSproutKey Zcash.Primitives.PHGR.selectedKey

private theorem loadSaplingAt {decode : Except ε α} {value : α} {s : World}
    (known : decode = .ok value) (message : ε → String) :
    IO.ofExcept (decode.mapError message) s = .ok value s := by
  cases known
  rfl

private theorem loadDecodedAt [Repr ε] {decode : Except ε κ} {key : κ}
    (known : decode = .ok key) (label : String) (s : World) :
    JoinSplitProofs.loadDecoded label decode id s = .ok key s := by
  cases known
  rfl

/-- Independent representation and parameter facts establish both actual
sequential loader results. Neither decoder nor IO success is an input. -/
theorem sequentialKeyLoaders_at (deployment : Ed25519Deployment) (keys : KeySource) (s : World) :
    selectedKeys s = .ok keys.sapling s ∧
      JoinSplitProofs.loadCoveredKeys (.local deployment) s = .ok (sequentialProofKeys deployment keys) s := by
  constructor
  · delta selectedKeys
    refine LocalCompleteness.bindAt (loadSaplingAt keys.spend_eq _) ?_
    refine LocalCompleteness.bindAt (loadSaplingAt keys.output_eq _) ?_
    exact LocalCompleteness.pureAt _ _
  · unfold JoinSplitProofs.loadCoveredKeys
    refine LocalCompleteness.bindAt (loadDecodedAt keys.groth16_eq "sprout-groth16-key" s) ?_
    refine LocalCompleteness.bindAt (loadDecodedAt keys.phgr_eq "sprout-phgr-key" s) ?_
    exact LocalCompleteness.pureAt _ _

/-- The configured sequential genesis checks use the same original-header
producer as the retained opening. This is the typed boundary after receipt of
the original bytes and profile, rather than a claim about a working file. -/
theorem sequentialGenesis_complete {deployment profile raw}
    (source : BranchProbe.RawLocalOpening.Source deployment profile raw) :
    ∃ initial, historicalCoveredGenesis profile raw = .ok initial ∧
      LocalHeader.GenesisSource profile raw initial ∧
      (ExecutionConfig.local deployment).checkProfile profile = .ok () ∧
      ConcreteSprout.checkProfile profile = true ∧ ConcretePedersen.checkProfile profile = true := by
  obtain ⟨initial, initialized, original⟩ := LocalHeader.initializeGenesis_complete source.genesis
  refine ⟨initial, ?_, original, source.checkProfile, source.caches.sprout, source.caches.sapling⟩
  simp only [historicalCoveredGenesis, MixedBlockProbe.localGenesis, initialized, Except.mapError]

end Zcash.Runtime.Historical.RedJubjub
