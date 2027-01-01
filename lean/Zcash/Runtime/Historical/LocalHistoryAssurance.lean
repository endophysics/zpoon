import Zcash.Runtime.Historical.LocalHistoryReadback
import Zcash.Runtime.Historical.MonetaryPublication

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerAuthorization WorkerAttempt
open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Chain.Historical.Monetary
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Primitives Zcash.Pools.Sprout.Statement

private abbrev Concrete := WorkerLocalExecution.interpretations

private theorem actualGroth16 {providers b} (equihash : Bool) (owns : providers.sproutGroth16.mode ≠ .native)
    (issued : Returned (backend providers) b) : JoinSplitProofAuthorizer providers (configured providers equihash false b) := by
  intro scope rows calls ran
  have plain := selectedState_returned ran
  apply worker_sproutAuthorizer owns issued (equihash && !providers.state.verdicts) scope rows calls
  cases gate : (equihash && !providers.state.verdicts) <;> simpa [gate] using plain

private theorem actualJoinSignature {providers b mode} (equihash : Bool)
    (owns : providers.joinSplitSignatures = some mode) (issued : Returned (backend providers) b) :
    JoinSplitSignatureAuthorizer mode.deployment (configured providers equihash false b) := by
  intro scope rows calls ran
  have plain := selectedState_returned ran
  apply worker_signatureAuthorizer owns issued (equihash && !providers.state.verdicts) scope rows calls
  cases gate : (equihash && !providers.state.verdicts) <;> simpa [gate] using plain

/-- Carry the existing secure-era monetary and Sprout opening theorem
through a concrete source publication or delivery postcondition. `reached`
is obtained from `seal_retained` (or its delivery continuation): the
return on that predicate is the actual spooled replay. Secure-cut, setup,
extraction and family choices remain separate from deterministic validity. -/
theorem opened_of_publication
    {α : Type} {command : IO α} {s : WorkerReplay.World} {post : α → WorkerReplay.World → Prop}
    {sdk providers equihash context spool failed limit book key result base primitives notes witnesses subsequent keys
      priorEdges priorInventory native circuit initialSprout cutOpenings incumbentSprout}
    (selected : BranchProbe.LocalSelection LocalDecision.check (.local sdk) providers)
    (keysSelected : providers.localSapling = some keys)
    (reached : At command s (fun out t => post out t ∧ result.status = .published ∧
      Returned (chooseRetained providers (configured providers equihash false) (persistAttempt context spool failed)
        limit book key) result))
    (cut : CertifiedCut Concrete primitives base notes witnesses)
    (incumbent : ExtractedSuffix Concrete primitives (cutAuthority notes witnesses subsequent)
      base (Inventory.initial notes) book.current.active priorEdges priorInventory)
    (old : ∀ block ∈ incumbent.trace, ReplaySelected block.selected)
    (before : RetainedProofs Concrete LocalDecision.check .fullLocal providers.localSapling book.current.active)
    (contenders : ∀ tip ∈ eligible book, RetainedProofs Concrete LocalDecision.check .fullLocal providers.localSapling tip.path)
    (withinCut : book.current.active.records.length - key.ancestor ≤ priorEdges.length)
    (extract : ∀ e, ReplayScope book key result e → FullLocalOpeningSecurity keys primitives e)
    (family : ExtractionChoice Concrete primitives (FullLocalReplay extract))
    (security : ∀ e, ReplayScope book key result e → ReplayEdgeSecurity cut incumbent key result family e)
    {ctx : SproutInventoryContext Concrete providers.script native circuit Ed25519.concreteSha512 book.current.active}
    (sprout : SproutInventory.History ctx base initialSprout cutOpenings book.current.active incumbentSprout)
    (sproutExtract : ∀ {i j} (call : SproutProofAt Concrete.blake result.book.current.active i j),
      ReplayScope book key result call.edge → LocalSproutExtraction (p := Concrete) circuit call)
    (sproutSecurity : ∀ route : SproutReplayRoute Concrete providers.script native circuit Ed25519.concreteSha512 book key result,
      ReplaySproutSecurity ctx route base initialSprout cutOpenings) :
    At command s (fun out t => post out t ∧
      ∃ route : SproutReplayRoute Concrete providers.script native circuit Ed25519.concreteSha512 book key result,
        PublishedOpened key result incumbent sprout route ReplaySelected family.Chosen) := by
  have selection := WorkerLocalExecution.LocalSelection.ofStartup selected
  have groth : providers.sproutGroth16.mode ≠ .native := by
    change providers.proofRoute.groth16.mode ≠ .native
    rw [selected.groth16]
    change (JoinSplitPlan.Groth16Mode.standalone : JoinSplitPlan.Groth16Mode) ≠ .native
    decide
  have signatures : providers.joinSplitSignatures = some (.standalone sdk) := selected.signatures
  refine reached.weaken ?_
  rintro out t ⟨observed,published,ran⟩
  refine ⟨observed,?_⟩
  exact streamedFullLocalOpened (WorkerLocalExecution.configuredLocalIO selection equihash true)
    selected.sprout (fun _ issued => replayBackend_sproutAuthorizer (actualGroth16 equihash groth issued))
    signatures (fun _ issued => actualJoinSignature equihash signatures issued) keysSelected
    selection.pedersen selection.blake cut incumbent old before contenders withinCut ran published extract family security
    sprout sproutExtract sproutSecurity

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
