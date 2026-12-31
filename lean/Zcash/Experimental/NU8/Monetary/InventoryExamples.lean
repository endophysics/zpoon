module

import Zcash.Experimental.NU8.Monetary.InventoryHistory

namespace Zcash.Experimental.NU8.Monetary.InventoryExamples

open Zcash.Types Zcash.Chain.Historical.Monetary

private def duplicateCommitments : ShieldedPool → PoolValues
  | .sapling => ⟨[], [(19, 5)]⟩
  | .orchard => ⟨[(41, 7)], [(19, 7), (19, 8)]⟩
  | .ironwood => ⟨[(41, 0)], [(19, 0)]⟩

-- Neither equal `cmx` nor equal nullifier words in different pools coalesce
-- physical rows. The disabled Action still follows Orchard in the batch.
example (s : Acceptance.State) (origins : ShieldedPool → Hash32 → Option Occurrence) :
    let rows := batch s 93 duplicateCommitments origins
    rows.creations.map Note.occurrence = [⟨.sapling,93,leafCount .sapling s⟩,
      ⟨.orchard,93,leafCount .orchard s⟩, ⟨.orchard,93,leafCount .orchard s + 1⟩,
      ⟨.ironwood,93,leafCount .ironwood s⟩] ∧
    rows.spends.map Spend.key = [(.orchard,41),(.ironwood,41)] ∧
    rows.spends[1]?.map Spend.consumed = some none := by
  intro rows
  refine ⟨?_,rfl,rfl⟩
  simp [rows,batch,duplicateCommitments,Batch.append,PoolValues.batch,List.mapIdx_cons]

example (s : Acceptance.State) (origins : ShieldedPool → Hash32 → Option Occurrence) :
    let rows := batch s 93 duplicateCommitments origins
    rows.delta .sapling = 5 ∧ rows.delta .orchard = 8 ∧ rows.delta .ironwood = 0 := by
  intro rows
  simp only [rows,batch_delta]
  decide

-- Fix the selected extraction family through the actual rewind operation.
example {p m past initial authority recent q after before build c w r a trees mmr}
    {choice : OpeningChoices p}
    (prior : InventoryHistory m past initial choice authority recent q.before before)
    (step : Acceptance.Transition m q after build c w r a trees mmr)
    (links : Links m past recent choice authority (.ofTransition q c w r after) before) :
    let restored := InventoryHistory.rewind (.next prior step links) 1
    restored.1 = q.before ∧ restored.2.1 = before := by
  simp [InventoryHistory.rewind]
  rw [InventoryHistory.rewind]

end Zcash.Experimental.NU8.Monetary.InventoryExamples
