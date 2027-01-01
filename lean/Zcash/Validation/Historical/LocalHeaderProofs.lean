module

public import Zcash.Validation.Historical.LocalHeader
public import Zcash.Validation.Historical.ConcreteEquihashProofs
public import Zcash.Header.CompactProofs
public import Zcash.Validation.Historical.MixedBlockProjectionProofs
public import Zcash.Validation.Historical.AdmissionSpec

@[expose] public section

namespace Zcash.Validation.Historical.LocalHeader

open Zcash.Types (Hash32)
open Zcash.Network.Historical (Profile)
open Zcash.Primitives.Historical
open Zcash.Header.Compact (decodeCompact SourceCompactTarget decodeCompact_eq_some_iff)
open Zcash.Header.Equihash (fixedBytes solutionBytes)
open Zcash.Primitives.Equihash (Valid verifyProfile verifyProfile_iff)

/-- The noncontextual target check expressed over the independent compact
    target interpretation, not a reference to the successful checker. -/
def TargetSource (powLimit bits : Nat) (hash : Hash32) (target : Nat) : Prop :=
  SourceCompactTarget bits target ∧ target ≤ powLimit ∧ hash.value ≤ target

theorem checkTarget_iff {powLimit bits : Nat} {hash : Hash32} {target : Nat} :
    checkTarget powLimit bits hash = .ok target ↔ TargetSource powLimit bits hash target := by
  rw [TargetSource, ← decodeCompact_eq_some_iff]
  cases h : decodeCompact bits with
  | none => simp [checkTarget, h]
  | some t =>
    simp only [checkTarget, h, Option.some.injEq]
    by_cases bounded : t ≤ powLimit ∧ hash.value ≤ t
    · simp [bounded]
      intro same
      exact same ▸ bounded
    · simp only [bounded, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨rfl, limits⟩
      exact bounded limits

theorem checkMerkle_iff {claim : Hash32} {tree : Zcash.Commitments.TransactionMerkle.Result} :
    checkMerkle claim tree = .ok () ↔ tree.root = claim ∧ tree.mutated = false := by
  by_cases root : tree.root = claim <;> cases mutation : tree.mutated <;> simp [checkMerkle, root, mutation]

/-- Independently valid solution bytes on this view. The separately proved
    original wire framing identifies the view with the candidate buffer. -/
def ViewSolution (profile : Profile) (view : Zcash.Header.Wire.View) : Prop :=
  ∃ p, ConcreteEquihash.selected profile = some p ∧ view.solution.length = p.solutionBytes ∧
    Valid p (fixedBytes view) (solutionBytes view)

private theorem verifyView_iff {p : Zcash.Primitives.Equihash.Profile} {view : Zcash.Header.Wire.View} :
    Zcash.Header.Equihash.verifyView p p.count view = .ok true ↔
      view.solution.length = p.solutionBytes ∧ Valid p (fixedBytes view) (solutionBytes view) := by
  unfold Zcash.Header.Equihash.verifyView
  by_cases length : view.solution.length = p.solutionBytes
  · simp only [length, lt_self_iff_false, ↓reduceIte, true_and, ← verifyProfile_iff _ _ _ _ (Nat.le_refl p.count)]
    cases verifyProfile p p.count (fixedBytes view) (solutionBytes view) <;> simp [Except.mapError]
  · simp [length]

attribute [local simp] bind pure Except.bind Except.pure throw MonadExceptOf.throw Except.mapError

private theorem checkView_iff {profile view} :
    (∃ p, ConcreteEquihash.checkView profile view = .ok p) ↔ ViewSolution profile view := by
  cases s : ConcreteEquihash.selected profile with
  | none => simp [ConcreteEquihash.checkView, ViewSolution, s]
  | some p =>
    rw [ViewSolution]
    simp only [s, Option.some.injEq, exists_eq_left']
    rw [← verifyView_iff]
    cases h : Zcash.Header.Equihash.verifyView p p.count view with
    | error e => simp [ConcreteEquihash.checkView, s, h]
    | ok b => cases b <;> simp [ConcreteEquihash.checkView, s, h]

structure Observation.Source (profile : Profile) (block : Block) (view : Zcash.Block.Supported.View)
    (tree : Zcash.Commitments.TransactionMerkle.Result) (observation : Observation) : Prop where
  solution : ViewSolution profile view.header
  target : TargetSource profile.consensus.pow.powLimit block.nBits block.hash observation.target
  root : observation.tree.root = block.merkleRoot
  unmutated : observation.tree.mutated = false
  tree : observation.tree = tree
  legacy : observation.legacySigops = legacyCount view

theorem observe_iff {profile block view tree observation} :
    observe profile block view tree = .ok observation ↔ observation.Source profile block view tree := by
  constructor
  · intro ok
    cases e : ConcreteEquihash.checkView profile view.header with
    | error error => simp [observe, e] at ok
    | ok p =>
      cases t : checkTarget profile.consensus.pow.powLimit block.nBits block.hash with
      | error error => simp [observe, e, t] at ok
      | ok target =>
        cases m : checkMerkle block.merkleRoot tree with
        | error error => simp [observe, e, t, m] at ok
        | ok u =>
          cases u
          have same : (⟨target, tree, legacyCount view⟩ : Observation) = observation := by
            simpa [observe, e, t, m] using ok
          subst observation
          exact ⟨checkView_iff.mp ⟨p, e⟩, checkTarget_iff.mp t,
            (checkMerkle_iff.mp m).1, (checkMerkle_iff.mp m).2, rfl, rfl⟩
  · intro source
    obtain ⟨p, e⟩ := checkView_iff.mpr source.solution
    have t := checkTarget_iff.mpr source.target
    have m := checkMerkle_iff.mpr ⟨source.root, source.unmutated⟩
    rw [source.tree] at m
    have sameTree := source.tree
    have legacy := source.legacy
    cases observation
    simp_all [observe]

/-- Header ownership needs the exact first job and independent PoW and Merkle
    predicates. Legacy counting is total on the original framed spans. -/
structure InputSource (scope : MixedBlockValidation.Prepared) (job : Job) : Prop where
  bound : Bound scope job
  solution : ViewSolution scope.prepared.before.profile scope.commitments.projection.view.header
  target : ∃ t, TargetSource scope.prepared.before.profile.consensus.pow.powLimit
    scope.prepared.block.nBits scope.prepared.block.hash t
  root : scope.commitments.transactionTree.root = scope.prepared.block.merkleRoot
  unmutated : scope.commitments.transactionTree.mutated = false

structure Source (scope : MixedBlockValidation.Prepared) (job : Job) (w : Witness) : Prop where
  bound : Bound scope job
  job_eq : w.job = job
  observation : w.toObservation.Source scope.prepared.before.profile scope.prepared.block
    scope.commitments.projection.view scope.commitments.transactionTree

theorem produce_sound {scope job w} (ok : produce scope job = .ok w) : Source scope job w := by
  by_cases bound : Bound scope job
  · cases h : observe scope.prepared.before.profile scope.prepared.block scope.commitments.projection.view
      scope.commitments.transactionTree with
    | error e => simp [produce, bound, h] at ok
    | ok obs =>
      have same : (⟨obs, job⟩ : Witness) = w := by simpa [produce, bound, h] using ok
      subst w
      exact ⟨bound, rfl, observe_iff.mp h⟩
  · simp [produce, bound] at ok

theorem produce_complete {scope job} (source : InputSource scope job) :
    ∃ w, produce scope job = .ok w := by
  obtain ⟨target, targetSource⟩ := source.target
  let obs : Observation := ⟨target, scope.commitments.transactionTree, legacyCount scope.commitments.projection.view⟩
  have observed : observe scope.prepared.before.profile scope.prepared.block scope.commitments.projection.view
      scope.commitments.transactionTree = .ok obs :=
    observe_iff.mpr ⟨source.solution, targetSource, source.root, source.unmutated, rfl, rfl⟩
  exact ⟨⟨obs, job⟩, by simp [produce, source.bound, observed]⟩

theorem Witness.receipt_legacy (w : Witness) : w.receipt.sigops = w.legacySigops := rfl

theorem Source.receipt_shape {scope job w} (source : Source scope job w) :
    successfulReceiptFor scope.prepared job w.receipt = true := by
  have kind : job.kind = .header := congrArg Job.kind source.bound.1
  have root : w.tree.root = scope.prepared.block.merkleRoot := source.observation.root
  have unmutated : w.tree.mutated = false := source.observation.unmutated
  simp [successfulReceiptFor, noModernTrees, zeroCryptoCounts, Witness.receipt, source.job_eq, kind, root, unmutated]

/-- Identify the retained view with the original header and supply the
    concrete Equihash relation used by historical source consumers. -/
theorem ViewSolution.original {sha blake raw projection profile}
    (source : MixedBlockProjection.Source sha blake ⟨raw, 0, raw.size⟩ projection)
    (solution : ViewSolution profile projection.view.header) :
    ∃ p next, ConcreteEquihash.selected profile = some p ∧
      Zcash.Header.Equihash.Source p ⟨raw, 0, raw.size⟩ projection.view.header next := by
  obtain ⟨p, selected, _, valid⟩ := solution
  obtain ⟨plan, transactions, frame, framed, tx, assembled⟩ := source
  subst projection
  obtain ⟨next, header, _, _⟩ := frame.2.2.2
  exact ⟨p, next, selected, header, valid⟩

theorem ViewSolution.of_original {profile raw view next p}
    (selected : ConcreteEquihash.selected profile = some p)
    (source : Zcash.Header.Equihash.Source p ⟨raw, 0, raw.size⟩ view next) : ViewSolution profile view := by
  have checked := (verifyProfile_iff p p.count _ _ (Nat.le_refl _)).mpr source.2
  have size : (solutionBytes view).size = p.solutionBytes := by
    by_contra different
    simp [verifyProfile, source.2.1, different] at checked
  exact ⟨p, selected, (Zcash.Header.Equihash.original_sizes source.1).2.symm.trans size, source.2⟩

/-- Concrete local results on the actual original candidate, in addition to
    the retained context's version, times and expected canonical difficulty. -/
theorem Source.original {sha blake state raw time scope job w}
    (prepared : MixedBlockValidation.PreparedSource sha blake state ⟨raw, 0, raw.size⟩ time scope)
    (source : Source scope job w) :
    ConcreteEquihash.Solution (nextNativeContext raw state scope.commitments.projection.block scope.prepared.era) ∧
    SourceHeaderContext state scope.commitments.projection.block time ∧
    SourceNativeJobBinding (nextNativeContext raw state scope.commitments.projection.block scope.prepared.era) job ∧
    TargetSource state.profile.consensus.pow.powLimit scope.commitments.projection.block.nBits
      scope.commitments.projection.block.hash w.target ∧
    Zcash.Commitments.TransactionMerkle.TreeSpec sha scope.commitments.projection.transactionLeaves w.tree := by
  have solution := source.observation.solution
  rw [prepared.binding.1] at solution
  obtain ⟨p, next, selected, wire⟩ := solution.original prepared.commitments.projection
  refine ⟨⟨p, _, next, selected, wire⟩, prepared.admission.header, ?_, ?_, ?_⟩
  · rw [source.bound.1]
    simp [SourceNativeJobBinding, nextNativeContext, expected, baseJob, prepared.binding.1, prepared.binding.2.1]
  · simpa only [prepared.binding.1, prepared.binding.2.1] using source.observation.target
  · rw [show w.tree = scope.commitments.transactionTree from source.observation.tree]
    exact prepared.commitments.transactionTree

end Zcash.Validation.Historical.LocalHeader
