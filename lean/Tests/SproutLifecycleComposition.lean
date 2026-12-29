module

import Zcash.Chain.Historical.SproutLifecycle

namespace Tests.SproutLifecycleComposition

open Zcash.Chain.Historical.Branch
open Zcash.Validation.Historical.MixedBlockValidation
open Zcash.Pools.Sprout.Statement

-- A second slot cannot reuse the first slot's preimage even though both
-- slots waive the path, have the same anchor, and run in the same row.
example {p script native circuit sha512 path i j}
    (ctx : SproutLifecycle p script native circuit sha512 path)
    (original : SproutOriginalAt path i j) :
    let selected := ctx.assignments i j original
    ¬ (SproutPathWaiver (selected.witness.old 0) ∧ SproutPathWaiver (selected.witness.old 1) ∧
      (selected.witness.old 0).secret = (selected.witness.old 1).secret ∧
      (selected.witness.old 0).note.rho = (selected.witness.old 1).note.rho) := by
  let selected := ctx.assignments i j original
  change ¬ (SproutPathWaiver (selected.witness.old 0) ∧ SproutPathWaiver (selected.witness.old 1) ∧
    (selected.witness.old 0).secret = (selected.witness.old 1).secret ∧
    (selected.witness.old 0).note.rho = (selected.witness.old 1).note.rho)
  rintro ⟨_, _, secret, rho⟩
  exact selected.no_repeat selected ctx.history 0 1
    (fun same => (show (0 : Slot) ≠ 1 by decide) (congrArg (fun (_, _, slot) => slot) same)) secret rho

-- The live cut for the second slot includes the first slot's insertion. In
-- particular a spender cannot derive both insertions of one key from the
-- fact that it was absent in its old anchor history.
example {p script native circuit sha512 path i j}
    (ctx : SproutLifecycle p script native circuit sha512 path)
    (original : SproutOriginalAt path i j) :
    let selected := ctx.assignments i j original
    SproutNullifierInsertion selected.call.edge.before selected.call.edge.result
      (2 * j + 1) (nullifierAt selected.call.row.input.inputs 1) ∧
    nullifierAt selected.call.row.input.inputs 0 ≠ nullifierAt selected.call.row.input.inputs 1 := by
  let selected := ctx.assignments i j original
  refine ⟨selected.insertion ctx.history 1, fun same => ?_⟩
  have slots := selected.slot_eq_of_nullifier selected ctx.history 0 1 same
  exact (show (0 : Slot) ≠ 1 by decide) (congrArg (fun (_, _, slot) => slot) slots)

-- A rejected attempt does not provide usable installation state to the
-- subsequent accepted branch. The healthy consumer selects its own exact
-- receipt inventory and its own pre-insertion cut at the original ordinal.
example {p script native circuit sha512 check c badKeys badBlocks keys blocks i j}
    (sound : SproutCheckerRefines p script check)
    (ctx : SproutLifecycle p script native circuit sha512 c.active)
    (failed : (switchM check c badKeys badBlocks).failure ≠ none)
    (healthy : (switchM check (switchM check c badKeys badBlocks).published keys blocks).failure = none)
    (meaning : ∀ {i j},
      (switchM check (switchM check c badKeys badBlocks).published keys blocks).published.active.records.reverse.length -
        blocks.length ≤ i →
      ∀ call : SproutProofAt p.blake
        (switchM check (switchM check c badKeys badBlocks).published keys blocks).published.active i j,
      ∃ entry : SproutAssignment native circuit sha512 p.blake
        (switchM check (switchM check c badKeys badBlocks).published keys blocks).published.active i j,
        entry.call = call)
    (original : SproutOriginalAt
      (switchM check (switchM check c badKeys badBlocks).published keys blocks).published.active i j) :
    let recovery := (switchM check c badKeys badBlocks).published
    recovery.active = c.active ∧ c.generation < recovery.generation ∧
    ∃ selected : SproutAssignment native circuit sha512 p.blake
        (switchM check recovery keys blocks).published.active i j,
      let slot : Slot := 1
      SproutNullifierInsertion selected.call.edge.before selected.call.edge.result
        (2 * j + 1) (nullifierAt selected.call.row.input.inputs slot) ∧ SproutAssignmentEffects selected := by
  obtain ⟨unchanged, retired, ⟨healthyCtx⟩⟩ := sound.lifecycleAfterRecovery ctx failed healthy meaning
  let selected := healthyCtx.assignments i j original
  obtain ⟨_, _, _, insertion, economics⟩ := selected.consume healthyCtx.history 1
  exact ⟨unchanged, retired, selected, insertion, economics⟩

end Tests.SproutLifecycleComposition
