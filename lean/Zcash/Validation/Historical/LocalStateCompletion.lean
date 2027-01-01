module

public import Zcash.Validation.Historical.LocalStateRecovery
public import Zcash.Validation.Historical.LocalTreesProofs
public import Zcash.Validation.Historical.LocalSaplingRecoveryProofs
public import Zcash.Validation.Historical.LocalIronwoodRecoveryProofs
public import Zcash.Validation.Historical.ConcreteSproutCompletionProofs
import all Zcash.Validation.Historical.MixedBlockValidationProofs

@[expose] public section

namespace Zcash.Validation.Historical.LocalState

open Zcash.Primitives Zcash.Primitives.Historical
open MixedBlockValidation (Accepted PreparedSource SproutReady)

theorem receipt_jobs_eq {prepared jobs rows} (shapes : ExactNativeReceiptShapes prepared jobs rows) :
    rows.map Receipt.job = jobs := by
  induction jobs generalizing rows with
  | nil => cases rows with | nil => rfl | cons => exact shapes.elim
  | cons job jobs ih =>
    cases rows with
    | nil => exact shapes.elim
    | cons row rest => simp [shapes.1.1.1, ih shapes.2]

private theorem completeReceipts_of_shapes {prepared jobs rows}
    (shapes : ExactNativeReceiptShapes prepared jobs rows) (sigops : Nat) :
    ∃ completion, completeReceipts prepared jobs rows sigops = .ok completion := by
  induction jobs generalizing rows sigops with
  | nil =>
    cases rows with
    | nil => exact ⟨_, rfl⟩
    | cons => exact shapes.elim
  | cons job jobs ih =>
    cases rows with
    | nil => exact shapes.elim
    | cons row rest =>
      obtain ⟨head, tail⟩ := shapes
      obtain ⟨completed, done⟩ := ih tail (sigops + row.sigops)
      have good := head.successful
      have present {α : Type} (value : Option α) (h : value.isSome = true) : ∃ v, value = some v :=
        Option.isSome_iff_exists.mp h
      cases kind : job.kind <;>
        simp only [SourceReceiptShape, kind] at head <;>
        simp only [completeReceipts, good, Bool.not_true, Bool.false_eq_true, ↓reduceIte, kind,
          bind, Except.bind, done, Except.map] <;> try exact ⟨_, rfl⟩
      · obtain ⟨root, hr⟩ := present row.sproutRoot head.2.2.2.2.1
        obtain ⟨frontier, hf⟩ := present row.sproutFrontier head.2.2.2.2.2.1
        rw [hr, hf]
        exact ⟨_, rfl⟩
      · obtain ⟨root, hr⟩ := present row.saplingRoot head.2.2.2.2.2.2.1
        obtain ⟨frontier, hf⟩ := present row.saplingFrontier head.2.2.2.2.2.2.2.1
        rw [hr, hf]
        exact ⟨_, rfl⟩
      · obtain ⟨history, eq⟩ := present row.history head.2.2.2.2.2.2.2.2.2.1
        rw [eq]
        exact ⟨_, rfl⟩
      · obtain ⟨root, hr⟩ := present row.orchardRoot head.2.2.2.2.2.2.2.2.2.2.2.1
        obtain ⟨frontier, hf⟩ := present row.orchardFrontier head.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hr, hf]
        exact ⟨_, rfl⟩
      · obtain ⟨root, hr⟩ := present row.ironwoodRoot head.2.2.2.1
        obtain ⟨frontier, hf⟩ := present row.ironwoodFrontier head.2.2.2.2.1
        rw [hr, hf]
        exact ⟨_, rfl⟩

/-- Compatibility rows that meet the exact ordered shapes complete the
receipt fold. The subsequent original-source checks still own installation. -/
theorem Plan.complete_of_shapes (p : Plan) {rows}
    (shapes : ExactNativeReceiptShapes p.scope.prepared p.jobs rows) :
    ∃ completion, completeReceipts p.scope.prepared p.jobs rows 0 = .ok completion :=
  completeReceipts_of_shapes shapes 0

/-- Read the actual compatibility fold without treating it as a vector of
external observations. Local and native results have different origins even
though both feed the ordinary consensus completion. -/
structure Installed (p : Plan) (packet : Materialized p) (result : Accepted) : Prop where
  scope_eq : result.checked.scope = p.scope
  receipts_eq : result.receipts = packet.receipts
  produced : Produced.Source p packet.produced
  aligned : Aligned packet.produced.slots packet.residual result.receipts
  residual : ExactNativeReceiptShapes p.scope.prepared p.residualJobs packet.residual
  folded : ∃ fold, SourceReceiptCompletion p.scope.prepared p.jobs result.receipts 0 fold ∧
    result.completion = { fold with sprout := result.completion.sprout, trace := result.completion.trace }
  accepted : acceptPrepared p.scope.prepared result.completion = .ok result.after
  sprout : ∀ tree, packet.produced.trees = some tree →
    result.completion.sprout = tree.sprout.current ∧ result.completion.trace = tree.sprout.trace

/-- The legacy Sprout finisher receives the very same source construction
selected by the tree producer. A second construction at that exact scope
cannot change the canonical current cache or its trace. -/
theorem Plan.sproutBinding {p : Plan} {out : Produced p} {selected : Bool}
    {sprout : Option (SproutReady p.scope)} (produced : p.produce = .ok out)
    (use : p.mode.trees = true → selected = true)
    (ready : (if selected then some <$> MixedBlockValidation.prepareSprout p.scope else .ok none) = .ok sprout)
    {tree} (found : out.trees = some tree) : sprout = some tree.sproutReady := by
  have derived := (Plan.produce_source produced).trees
  cases trees : p.mode.trees with
  | false => simp [trees, found] at derived
  | true =>
    simp only [trees, ↓reduceIte] at derived
    obtain ⟨expected, done, sameTree⟩ := derived
    have eq := Option.some.inj (sameTree.symm.trans found)
    subst expected
    have computed := (LocalTrees.produce_steps done).sprout
    simp only [use trees, ↓reduceIte, MixedBlockValidation.prepareSprout, computed,
      Except.mapError, Functor.map, Except.map, Except.ok.injEq] at ready
    exact ready.symm

theorem install_of_finish {p : Plan} {out : Produced p} {residual packet result blake sinsemilla pedersen sprout}
    (produced : p.produce = .ok out)
    (materialized : p.materialize out residual = .ok packet)
    (ready : ∀ tree, out.trees = some tree → sprout = some tree.sproutReady)
    (finished : MixedBlockValidation.finishFor p.authorization blake sinsemilla pedersen p.scope
      packet.receipts sprout = .ok result) : Installed p packet result := by
  obtain ⟨fold, _, scope, rows, complete, selected, _, accepted⟩ :=
    MixedBlockValidation.finishFor_success_steps p.authorization blake p.scope packet.receipts result finished
  obtain ⟨out_eq, residual_eq, read⟩ := Plan.materialize_source materialized
  have sources := out_eq.symm ▸ (Plan.produce_source produced)
  have exactFold := completeReceipts_success_source_completion _ _ _ _ _ complete
  obtain ⟨aligned, shape⟩ := packet.aligned sources read exactFold.exactShapes
  refine ⟨scope, rows, sources, ?_, residual_eq.symm ▸ shape,
    ⟨fold, rows.symm ▸ exactFold, MixedBlockValidation.selectSprout_preserves_receipt_data selected⟩, accepted, ?_⟩
  · rwa [rows, residual_eq]
  · intro tree computed
    rw [ready tree (out_eq ▸ computed)] at selected
    have compared := MixedBlockValidation.compareSprout_success selected
    exact ⟨congrArg Completion.sprout compared.2.2, congrArg Completion.trace compared.2.2⟩

theorem Installed.rules {p packet result} (done : Installed p packet result) :
    SourceCompletionRules result.prepared result.completion result.after := by
  simpa only [Accepted.prepared, done.scope_eq] using acceptPrepared_success_completion_rules _ _ _ done.accepted

/-- The state finisher associates its intermediate residual schedule. For a
standalone JoinSplit selection use `Installed.standaloneWire_enriched`: that
further excludes locally verified signature slots from the provider premise. -/
theorem Installed.residualMeanings {p packet result} (done : Installed p packet result)
    (primitives : HistoricalPrimitives) (raw : ByteArray)
    (provider : ∀ job row, (job, row) ∈ p.residualJobs.zip packet.residual →
      SourceNativeJob primitives
        (nextNativeContext raw p.scope.prepared.before p.scope.prepared.block p.scope.prepared.era) job row) :
    p.ResidualMeanings primitives raw packet.residual := by
  let context := nextNativeContext raw p.scope.prepared.before p.scope.prepared.block p.scope.prepared.era
  have certify {jobs rows} (shapes : ExactNativeReceiptShapes p.scope.prepared jobs rows)
      (source : ∀ job row, (job, row) ∈ jobs.zip rows → SourceNativeJob primitives context job row) :
      ExactNativeMeanings primitives context p.scope.prepared jobs rows := by
    induction jobs generalizing rows with
    | nil => cases rows <;> exact shapes
    | cons job jobs ih =>
      cases rows with
      | nil => exact shapes
      | cons row rows =>
        exact ⟨shapes.1, source job row (List.mem_cons_self ..), ih shapes.2
          (fun j r listed => source j r (List.mem_cons_of_mem _ listed))⟩
  exact certify done.residual provider

/-- Each tree's independent result is computed against the checked parent's
original frontier. The fold's writer-format Sprout cache cannot override the
bound canonical trace and current frontier used at installation. -/
theorem Installed.localTrees {p packet result sha blake before cursor receivedAt}
    (done : Installed p packet result)
    (prepared : PreparedSource sha blake before cursor receivedAt p.scope)
    (selected : p.mode.trees = true) :
    ∃ tree, packet.produced.trees = some tree ∧ LocalTrees.Source p.scope tree ∧
      result.completion.sprout = tree.sprout.current ∧ result.completion.trace = tree.sprout.trace := by
  have trees := done.produced.trees
  simp only [selected, ↓reduceIte] at trees
  obtain ⟨tree, made, found⟩ := trees
  exact ⟨tree, found, LocalTrees.produce_sound prepared made, done.sprout tree found⟩

/-- Every originally selected Sapling recovery site retains its full plaintext
and has supplied the actual list used for funding and amount checks. -/
theorem Installed.saplingAt {p packet result} (done : Installed p packet result)
    {i : Nat} {job : Job} (atJob : p.jobs[i]? = some job)
    (selected : p.mode.owner job.kind = .saplingRecovery) :
    ∃ witness, LocalSaplingRecovery.SourceProduced p.scope.commitments.projection p.scope.prepared job witness ∧
      result.receipts[i]? = some witness.receipt ∧ result.completion.recovered = witness.outputs := by
  obtain ⟨slot, atSlot, _, source⟩ := done.produced.slots.at atJob
  rw [selected] at source
  obtain ⟨witness, made, owned⟩ := source
  have source := LocalSaplingRecovery.produce_sound made
  obtain ⟨_, _, binding⟩ := source.selected.projected
  obtain ⟨fold, folded, installed⟩ := done.folded
  have only : p.scope.prepared.jobs.filter (fun j => decide (j.kind = RecoveryPool.sapling.kind)) = [job] := by
    change p.scope.prepared.jobs.filter (fun j => decide (j.kind = .coinbaseRecovery)) = [job]
    have test : (fun j : Job => decide (j.kind = .coinbaseRecovery)) =
        (fun j : Job => j.kind == .coinbaseRecovery) := by
      funext j
      cases j.kind <;> decide
    rw [test]
    exact binding.2.1
  have summary := recovered_from_slot done.aligned folded .sapling atJob atSlot owned only
  refine ⟨witness, source, done.aligned.localAt atSlot owned, ?_⟩
  rw [installed]
  exact summary

/-- Same completion projection for V6 Ironwood, with no new coinbase rule for
Orchard and no premise about a native Ironwood recovery observation. -/
theorem Installed.ironwoodAt {p packet result} (done : Installed p packet result)
    {i : Nat} {job : Job} (atJob : p.jobs[i]? = some job)
    (selected : p.mode.owner job.kind = .ironwoodRecovery) :
    ∃ witness, LocalIronwoodRecovery.Source p.scope job witness ∧
      result.receipts[i]? = some witness.receipt ∧ result.completion.ironwoodRecovered = witness.recoveredOutputs := by
  obtain ⟨slot, atSlot, _, source⟩ := done.produced.slots.at atJob
  rw [selected] at source
  obtain ⟨witness, made, owned⟩ := source
  have source := LocalIronwoodRecovery.produce_sound made
  obtain ⟨fold, folded, installed⟩ := done.folded
  have only : p.scope.prepared.jobs.filter (fun j => decide (j.kind = RecoveryPool.ironwood.kind)) = [job] := by
    change p.scope.prepared.jobs.filter (fun j => decide (j.kind = .ironwoodCoinbaseRecovery)) = [job]
    have test : (fun j : Job => decide (j.kind = .ironwoodCoinbaseRecovery)) =
        (fun j : Job => j.kind == .ironwoodCoinbaseRecovery) := by
      funext j
      cases j.kind <;> decide
    rw [test]
    exact source.association.2.1
  have summary := recovered_from_slot done.aligned folded .ironwood atJob atSlot owned only
  refine ⟨witness, source, done.aligned.localAt atSlot owned, ?_⟩
  rw [installed]
  exact summary

end Zcash.Validation.Historical.LocalState
