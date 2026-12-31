module

public import Zcash.Validation.Historical.LocalTreesProofs
public import Zcash.Validation.Historical.MixedBlockValidationProofs
import all Zcash.Validation.Historical.MixedBlockValidationProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalTrees

open MixedBlockValidation (Accepted ReceiptMode SproutReady)
open NoteTreeOccurrences (Pool)
open NoteTreeValidation (Pool.parent Pool.active)
open Zcash.Pools.Orchard.NoteTree (Plan combine)
open Zcash.Primitives.Historical (Receipt)

/-- The state transition either installs the exact locally rebuilt active tree
or retains the entire inactive pool. The compatibility comparison has no say
in either choice. -/
private theorem installedAction {scope : MixedBlockValidation.Prepared} {pool : Pool}
    {input : Option NoteTreeValidation.Input} {tree folded : TreeState} {after : State}
    (prepared : NoteTreeValidation.preparePool pool scope.prepared scope.commitments.projection = .ok input)
    (computed : Plan.eval (combine sinsemilla) (NoteTreeValidation.usePool
      (Plan.eval (combine sinsemilla) NoteTreeValidation.emptyRoots)
      (NoteTreeValidation.Pool.parent pool scope.prepared.before).current input) = .ok tree)
    (compared : ∀ i, input = some i → Plan.eval (combine sinsemilla) (NoteTreeValidation.buildPool
      (Plan.eval (combine sinsemilla) NoteTreeValidation.emptyRoots) i) = .ok folded)
    (effect : if NoteTreeValidation.Pool.active pool scope.prepared then
        (NoteTreeValidation.Pool.parent pool after).current = folded
      else NoteTreeValidation.Pool.parent pool after = NoteTreeValidation.Pool.parent pool scope.prepared.before) :
    (NoteTreeValidation.Pool.parent pool after).current = tree := by
  cases active : NoteTreeValidation.Pool.active pool scope.prepared with
  | false =>
    have absent : input = none := by
      simpa [NoteTreeValidation.preparePool, active, pure, Except.pure] using prepared.symm
    have kept : NoteTreeValidation.Pool.parent pool after = NoteTreeValidation.Pool.parent pool scope.prepared.before := by
      simpa [active] using effect
    rw [kept]
    simpa [absent, NoteTreeValidation.usePool, Plan.eval] using computed
  | true =>
    obtain ⟨i, rfl, _⟩ := NoteTreeValidation.preparePool_active prepared active
    have same := Except.ok.inj ((compared i rfl).symm.trans computed)
    simpa only [same, active, ↓reduceIte] using effect

/-- Successful concrete completion installs the producer's exact Sapling,
Orchard and Ironwood `TreeState`s, including frontier bytes and leaf counts.
Neither an equality of roots alone nor a semantic promise about a provider
receipt is a premise. The proof covers inactive pools as retained state. -/
theorem finishFor_installsNoteTrees {scope : MixedBlockValidation.Prepared} {trees : Result scope}
    {producedWith sprout : Option (SproutReady scope)} {mode : ReceiptMode}
    {blake : Zcash.Primitives.Blake2b256.Interpretation} {receipts : List Receipt} {accepted : Accepted}
    (computed : Computed producedWith trees)
    (finished : MixedBlockValidation.finishFor mode blake sinsemilla pedersen scope receipts sprout = .ok accepted) :
    accepted.after.sapling.current = trees.sapling ∧ accepted.after.orchard.current = trees.orchard ∧
      accepted.after.ironwood.current = trees.ironwood := by
  obtain ⟨notes, _, _, folded, _, _, _, planned, compared, selected, _, _, _, sapling, _⟩ :=
    MixedBlockValidation.finishFor_success_checks mode blake scope receipts accepted finished
  obtain ⟨_, _, _, _, _, _, _, installed⟩ :=
    MixedBlockValidation.finishFor_success_steps mode blake scope receipts accepted finished
  have completion := MixedBlockValidation.selectSprout_preserves_receipt_data selected
  have saplingEffects := acceptPrepared_success_completion_effects _ _ _ installed
  have finalSapling : accepted.after.sapling.current = accepted.completion.sapling := by
    rcases saplingEffects with ⟨_, _, _, _, _, _, _, _, _, _, _, current, _⟩
    exact current
  have saplingTree : folded.sapling = trees.sapling := Except.ok.inj (sapling.symm.trans computed.sapling)
  obtain ⟨inputs, inputsOk, orchard, ironwood⟩ := computed.action
  have preparedInputs := (MixedBlockValidation.planNotesFor_success planned).2.1
  have inputEq : notes.inputs = inputs := Except.ok.inj (preparedInputs.symm.trans inputsOk)
  obtain ⟨_, compareOrchard, compareIronwood⟩ := NoteTreeValidation.plan_success compared
  rw [inputEq] at compareOrchard compareIronwood
  obtain ⟨prepareOrchard, prepareIronwood⟩ := NoteTreeValidation.prepare_pools inputsOk
  have orchardEffects := (acceptPrepared_success_orchard _ _ _ installed).1.2.2
  have ironwoodEffects := (acceptPrepared_success_ironwood _ _ _ installed).1.2.2
  have orchardTree := congrArg Completion.orchard completion
  have ironwoodTree := congrArg Completion.ironwood completion
  have checkedSapling := congrArg Completion.sapling completion
  refine ⟨finalSapling.trans (checkedSapling.trans saplingTree), ?_, ?_⟩
  · apply installedAction (pool := .orchard) prepareOrchard orchard compareOrchard
    change if scope.prepared.era.hasOrchard then accepted.after.orchard.current = folded.orchard
      else accepted.after.orchard = scope.prepared.before.orchard
    cases active : scope.prepared.era.hasOrchard
    · simpa only [active, Bool.false_eq_true, ↓reduceIte] using orchardEffects
    · simp only [active, ↓reduceIte] at orchardEffects ⊢
      exact orchardEffects.2.1.trans orchardTree
  · apply installedAction (pool := .ironwood) prepareIronwood ironwood compareIronwood
    change if scope.prepared.era.hasIronwood then accepted.after.ironwood.current = folded.ironwood
      else accepted.after.ironwood = scope.prepared.before.ironwood
    cases active : scope.prepared.era.hasIronwood
    · simpa only [active, Bool.false_eq_true, ↓reduceIte] using ironwoodEffects
    · simp only [active, ↓reduceIte] at ironwoodEffects ⊢
      exact ironwoodEffects.2.1.trans ironwoodTree

end Zcash.Validation.Historical.LocalTrees
