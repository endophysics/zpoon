module

public import Zcash.Validation.Historical.LocalHeaderProofs
public import Zcash.Validation.Historical.BlockProjectionProofs
public import Zcash.Chain.Historical.BranchHistoryProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalHeader

open Zcash.Network.Historical (Profile validDeployment)
open Zcash.Primitives.Historical
open Zcash.Commitments.TransactionMerkle (TreeSpec reduce treeSpec_reduce)
open Zcash.Header.Compact (decodeCompact_eq_some_iff)

abbrev sha := Zcash.Primitives.Sha256.hash
abbrev blake := Zcash.Primitives.Blake2b256.hash

/-- Source data sufficient for genesis, without a decoded DTO supplied by the
    caller, a receipt, work/final-state claims, or an authorization tree. -/
structure GenesisInput (profile : Profile) (raw : ByteArray) : Prop where
  configured : EthLib.Base.hexBytes? profile.consensus.genesis.rawHex.toList = some raw
  deployment : validDeployment profile = true
  size : raw.size ≤ Zcash.Types.maxBlockBytes
  original : ∃ plan : MixedBlockProjection.Plan,
    Zcash.Block.Supported.ViewWireSpec ⟨raw, 0, raw.size⟩ plan.view ⟨raw, raw.size, raw.size⟩ ∧
    plan.Framed ∧ plan.view.transactions ≠ [] ∧
    let projection := plan.project sha blake
    GenesisBinding profile projection.block ∧ ∃ (observed : Observation) (tree : Commitments.TransactionMerkle.Result),
      TreeSpec sha projection.transactionLeaves tree ∧
      observed.Source profile projection.block projection.view tree ∧ observed.legacySigops ≤ Zcash.Types.maxBlockSigops

/-- Successful initialization certifies the actual founding state and the
    independent original header predicates. -/
structure GenesisSource (profile : Profile) (raw : ByteArray) (state : State) : Prop where
  configured : EthLib.Base.hexBytes? profile.consensus.genesis.rawHex.toList = some raw
  original : ∃ (projection : MixedBlockProjection.Projection) (observed : Observation)
    (tree : Commitments.TransactionMerkle.Result),
    MixedBlockProjection.Source sha blake ⟨raw, 0, raw.size⟩ projection ∧
    TreeSpec sha projection.transactionLeaves tree ∧
    GenesisOrigin profile projection.block state ∧
    observed.Source profile projection.block projection.view tree ∧
    observed.legacySigops ≤ Zcash.Types.maxBlockSigops ∧ projection.view.transactions ≠ [] ∧
    state = genesisState profile projection.block (2 ^ 256 / (observed.target + 1))

attribute [local simp] bind pure Functor.map Except.bind Except.pure Except.map Except.mapError throw MonadExceptOf.throw

private theorem genesis_receipt_valid {profile block view tree observed}
    (source : Observation.Source profile block view tree observed)
    (limit : observed.legacySigops ≤ Zcash.Types.maxBlockSigops) :
    validGenesisReceipt profile block ((⟨observed, genesisJob profile block⟩ : Witness).receipt) = true := by
  simp [validGenesisReceipt, Witness.receipt, source.root, source.unmutated, noModernTrees, zeroCryptoCounts, limit]

private theorem old_init_eq {profile block view tree observed}
    (deployment : validDeployment profile = true) (identity : GenesisBinding profile block)
    (source : Observation.Source profile block view tree observed)
    (limit : observed.legacySigops ≤ Zcash.Types.maxBlockSigops) :
    Zcash.Validation.Historical.initializeGenesis profile block
      ((⟨observed, genesisJob profile block⟩ : Witness).receipt) =
        .ok (genesisState profile block (2 ^ 256 / (observed.target + 1))) := by
  have work := (decodeCompact_eq_some_iff _ _).mpr source.target.1
  have receipt := genesis_receipt_valid source limit
  obtain ⟨header, fingerprint, parent⟩ := identity
  simp [Zcash.Validation.Historical.initializeGenesis, require, deployment, header, fingerprint, parent,
    receipt, Zcash.Validation.Historical.workFor, Zcash.Header.Compact.workFor, work]

theorem initializeGenesis_sound {profile raw state} (ok : initializeGenesis profile raw = .ok state) :
    GenesisSource profile raw state := by
  by_cases configured : EthLib.Base.hexBytes? profile.consensus.genesis.rawHex.toList = some raw
  case neg =>
    by_cases deployment : validDeployment profile = true <;>
      by_cases size : raw.size ≤ Zcash.Types.maxBlockBytes <;>
      simp [initializeGenesis, deployment, size, configured] at ok
  by_cases deployment : validDeployment profile = true
  · by_cases size : raw.size ≤ Zcash.Types.maxBlockBytes
    · cases planned : MixedBlockProjection.planExact ⟨raw, 0, raw.size⟩ with
      | error error => simp [initializeGenesis, configured, deployment, size, MixedBlockProjection.decodeExact, planned] at ok
      | ok plan =>
        let projection := plan.project sha blake
        let tree := reduce sha projection.transactionLeaves
        have decoded : MixedBlockProjection.decodeExact sha blake ⟨raw, 0, raw.size⟩ = .ok projection := by
          simp [MixedBlockProjection.decodeExact, planned, projection]
        by_cases identity : GenesisBinding profile projection.block
        · by_cases hasTx : projection.view.transactions = []
          · simp [initializeGenesis, configured, deployment, size, decoded, identity, hasTx] at ok
          · cases observed : observe profile projection.block projection.view (reduce sha projection.transactionLeaves) with
            | error error => simp [initializeGenesis, configured, deployment, size, decoded, identity, hasTx, observed] at ok
            | ok obs =>
              by_cases limit : obs.legacySigops ≤ Zcash.Types.maxBlockSigops
              · have installed : genesisState profile projection.block (2 ^ 256 / (obs.target + 1)) = state := by
                  simpa [initializeGenesis, configured, deployment, size, decoded, identity, hasTx, observed, limit] using ok
                have source := observe_iff.mp observed
                refine ⟨configured, projection, obs, tree, MixedBlockProjection.planExact_project_source sha blake planned,
                  treeSpec_reduce sha _, ?_, source, limit, hasTx, installed.symm⟩
                exact initializeGenesis_success_origin profile projection.block _ state
                  ((old_init_eq deployment identity source limit).trans (congrArg Except.ok installed))
              · simp [initializeGenesis, configured, deployment, size, decoded, identity, hasTx, observed, limit] at ok
        · simp [initializeGenesis, configured, deployment, size, decoded, identity] at ok
    · simp [initializeGenesis, configured, deployment, size] at ok
  · simp [initializeGenesis, configured, deployment] at ok

theorem initializeGenesis_complete {profile raw} (input : GenesisInput profile raw) :
    ∃ state, initializeGenesis profile raw = .ok state ∧ GenesisSource profile raw state := by
  obtain ⟨plan, wire, framed, hasTx, identity, obs, tree, merkle, source, limit⟩ := input.original
  let projection := plan.project sha blake
  have decoded : MixedBlockProjection.decodeExact sha blake ⟨raw, 0, raw.size⟩ = .ok projection := by
    simp [MixedBlockProjection.decodeExact, MixedBlockProjection.planExact_complete wire framed, projection]
  have reduced : reduce sha projection.transactionLeaves = tree :=
    (treeSpec_reduce sha _).deterministic merkle
  have observed : observe profile projection.block projection.view tree = .ok obs := observe_iff.mpr source
  have nonempty : projection.view.transactions ≠ [] := hasTx
  let state := genesisState profile projection.block (2 ^ 256 / (obs.target + 1))
  have sameIdentity : GenesisBinding profile projection.block := identity
  have success : initializeGenesis profile raw = .ok state := by
    simp [initializeGenesis, input.configured, input.deployment, input.size, decoded, sameIdentity, nonempty, reduced, observed, limit, state]
  exact ⟨state, success, initializeGenesis_sound success⟩

/-- The exact original buffer supplies both digests, the parsed fields, and
    the ordered transaction identities. This also applies to ordinary scopes. -/
theorem projection_binding {blake raw projection}
    (source : MixedBlockProjection.Source sha blake ⟨raw, 0, raw.size⟩ projection) :
    ConcreteEquihash.genesisBinding raw projection.view.header projection.block := by
  obtain ⟨plan, txs, frame, _, _, assembled⟩ := source
  subst projection
  have original : BlockProjection.originalBlockBytes plan.view = raw := by
    simpa using BlockProjection.originalBlockBytes_eq frame
  simp [ConcreteEquihash.genesisBinding, MixedBlockProjection.Plan.assemble, BlockProjection.fields, original]

theorem GenesisSource.header {profile raw state} (source : GenesisSource profile raw state) :
    ∃ (projection : MixedBlockProjection.Projection) (observation : Observation),
      GenesisOrigin profile projection.block state ∧
      ConcreteEquihash.genesisBinding raw projection.view.header projection.block ∧
      ConcreteEquihash.Solution (genesisNativeContext raw profile projection.block) ∧
      TargetSource profile.consensus.pow.powLimit projection.block.nBits projection.block.hash observation.target ∧
      TreeSpec sha projection.transactionLeaves observation.tree ∧
      observation.tree.root = projection.block.merkleRoot ∧ observation.tree.mutated = false := by
  obtain ⟨projection, obs, _, original, tree, origin, observed, _⟩ := source.original
  obtain ⟨p, next, selected, solution⟩ := observed.solution.original original
  exact ⟨projection, obs, origin, projection_binding original, ⟨p, _, next, selected, solution⟩,
    observed.target, observed.tree.symm ▸ tree, observed.root, observed.unmutated⟩

/-- The state installed by the receipt-free initializer is the founding
    certificate already consumed by retained-history and monetary proofs. -/
theorem initializeGenesis_origin {profile raw state} (ok : initializeGenesis profile raw = .ok state) :
    ∃ block, GenesisOrigin profile block state := by
  obtain ⟨projection, _, _, _, _, origin, _⟩ := (initializeGenesis_sound ok).original
  exact ⟨projection.block, origin⟩

theorem initializeGenesis_derived {profile raw state} (ok : initializeGenesis profile raw = .ok state) :
    GenesisDerived profile state := by
  obtain ⟨block, origin⟩ := initializeGenesis_origin ok
  exact .genesis block state origin

/-- The legacy branch-proof constructor takes a compatibility receipt. Its
    value is projected from the local observation, not a startup input. -/
theorem initializeGenesis_branchHistory {profile raw state} (ok : initializeGenesis profile raw = .ok state)
    (sinsemilla : Zcash.Pools.Orchard.NoteTree.Sinsemilla) (pedersen : Zcash.Pools.Sapling.NoteTree.Pedersen) :
    Zcash.Chain.Historical.Branch.BranchHistory sha blake sinsemilla pedersen ⟨state, []⟩ := by
  obtain ⟨_, _, _, _, _, origin, verified, limit, _, installed⟩ := (initializeGenesis_sound ok).original
  obtain ⟨_, _, _, header, fingerprint, parent, deployment, _⟩ := origin
  exact .genesis ((old_init_eq deployment ⟨header, fingerprint, parent⟩ verified limit).trans
    (congrArg Except.ok installed.symm))

end Zcash.Validation.Historical.LocalHeader
