module

public import Zcash.Runtime.Historical.LocalSourcePreparation
public import Zcash.Runtime.Historical.WorkerCompletionReceiptSource
public import Zcash.Validation.Historical.LocalStateVerdicts
import all Zcash.Validation.Historical.LocalStateSigops

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open Zcash.Primitives.Historical Zcash.Validation.Historical Zcash.Validation.Historical.LocalState

private theorem foldContextCount {parent height before after txs}
    (fold : SourceOrdinaries parent height before txs after) :
    after.contextsRev.length = before.contextsRev.length + txs.length := by
  induction fold with
  | empty => simp
  | append step rest ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, cons, _, _⟩ := step.spendAndReplace
    rw [ih, cons]
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem contextCount {parent block prepared} (fold : SourcePreparedFold parent block prepared) :
    prepared.scriptContexts.length = block.transactions.length := by
  obtain ⟨cb, rest, utxos, added, oNf, iNf, final, list, _, _, _, _, _, _, effects, _, _, _, _, _, ctx, _⟩ := fold
  rw [ctx, List.length_reverse, foldContextCount effects, list]
  simp [sourceCoinbaseFold, Nat.add_comm]

private theorem validInputs_count {tx previous index wires coins}
    (valid : LocalScript.ValidInputs tx previous index wires coins) : coins.length = wires.length := by
  induction valid <;> simp_all

/-- The locally owned original Script sites recover length and index
  alignment for the count plan, including the zero-spend coinbase slot. -/
theorem Preparation.sigopsAlignment {parent input} {p : Plan} (source : Preparation parent input p.scope)
    (selected : p.mode.verdicts = true) (sites : p.InputSource) :
    WorkerCompletion.SigopsAlignment p.scope := by
  let original := source.original
  have same := original.binding.2.1
  have lengthProjection := original.commitments.projection.occurrence_lengths
  have ctx := contextCount source.fold
  refine ⟨ctx.trans lengthProjection.symm, ?_⟩
  intro i view coins atView atCoins
  have bound : i < p.scope.prepared.block.transactions.length := by
    rw [same, ← lengthProjection]
    exact List.getElem?_eq_some_iff.mp atView |>.choose
  have inRange : i ∈ List.range' 0 p.scope.prepared.block.transactions.length := by
    simp [List.mem_range', bound]
  have listed : (JobKind.scripts, i) ∈ (p.jobs.filter (counted ∘ Job.kind)).map site := by
    rw [schedule_sites original.binding.2.2.2]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem inRange)
  obtain ⟨job, jobIn, key⟩ := List.mem_map.mp listed
  have kind : job.kind = .scripts := congrArg Prod.fst key
  have index : job.txIndex = i := congrArg Prod.snd key
  have slot := sites.slot job (List.mem_filter.mp jobIn).1
  rw [show p.mode.owner job.kind = .scripts by simp [Mode.owner, kind, selected]] at slot
  obtain ⟨tx, previous, site, _, valid⟩ := slot
  have viewEq := Option.some.inj (atView.symm.trans (index ▸ site.occurrence))
  have coinsEq := Option.some.inj (atCoins.symm.trans (index ▸ site.coinsAt))
  by_cases coinbase : i = 0 <;>
    simpa [ScriptExecution.spends, index, ← viewEq, ← coinsEq, coinbase] using validInputs_count valid

end Zcash.Runtime.Historical.BranchProbe.LocalSource
