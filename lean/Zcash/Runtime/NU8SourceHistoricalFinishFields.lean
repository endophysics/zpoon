module

public import Zcash.Runtime.NU8HistoricalFinishInputs
public import Zcash.Runtime.Historical.LocalSourceCore
public import Zcash.Runtime.Historical.LocalSourceRecovery
public import Zcash.Runtime.Historical.LocalSourceSigops
import Zcash.Validation.Historical.LocalStateSigops

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.SourceHistorical.FinishFields

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Runtime.Historical.BranchProbe
open Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Validation.Historical.LocalState
open Zcash.Validation.Historical.MixedBlockValidation (HeaderChecked)
open WorkerCompletion.LocalSourceRecovery (OriginalOutputs)

attribute [local irreducible] Zcash.Pools.Sapling.Recovery.Plan.ExactTrace

private theorem saplingRows {p v digest i actions traces outputs}
    (rows : WorkerCompletion.Sapling.Rows p v digest i actions traces outputs) :
    HistoricalFinish.Sapling.Rows p v digest i actions traces outputs := by
  induction rows with
  | nil => exact .nil
  | cons entry trace _ ih => exact .cons entry trace ih

private theorem saplingSource {scope receipts outputs}
    (source : WorkerCompletion.Sapling.Source scope receipts outputs) :
    HistoricalFinish.Sapling.Source scope receipts outputs := by
  refine ⟨source.exclusive, ?_⟩
  have rows := source.selected
  cases picked : SaplingRecovery.selected scope.commitments.projection with
  | none => rw [picked] at rows; exact rows
  | some v =>
      rw [picked] at rows
      by_cases empty : (SaplingAuthorization.componentOf v).outputs = []
      · simpa only [empty, ↓reduceIte] using rows
      · simp only [empty, ↓reduceIte] at rows ⊢
        obtain ⟨p, r, returned, notes, version, branch, planned, job, ok, summaries, sourceRows⟩ := rows
        exact ⟨p, r, returned, notes, version, branch, planned, job, ok, summaries, saplingRows sourceRows⟩

private theorem ironwoodRows {p raw digest branch i actions traces outputs}
    (rows : WorkerCompletion.Ironwood.Rows p raw digest branch i actions traces outputs) :
    HistoricalFinish.Ironwood.Rows p raw digest branch i actions traces outputs := by
  induction rows with
  | nil => exact .nil
  | cons entry trace _ ih => exact .cons entry trace ih

private theorem ironwoodSource {p scope receipts outputs}
    (source : WorkerCompletion.Ironwood.Source p scope receipts outputs) :
    HistoricalFinish.Ironwood.Source p scope receipts outputs := by
  refine ⟨source.exclusive, ?_⟩
  have rows := source.selected
  cases picked : IronwoodRecovery.selected scope.commitments.projection with
  | none => rw [picked] at rows; exact rows
  | some v =>
      rw [picked] at rows
      obtain ⟨r, returned, active, branch, planned, job, ok, summaries, sourceRows⟩ := rows
      exact ⟨r, returned, active, branch, planned, job, ok, summaries, ironwoodRows sourceRows⟩

private theorem retainedHistory {prepared blocks picked leaves front}
    (source : WorkerCompletion.RetainedHistory Blake2b256.Model.hash prepared blocks picked leaves front) :
    HistoricalFinish.RetainedHistory prepared blocks picked leaves front := by
  cases source with
  | empty absent => exact .empty absent
  | active present segment tree root cache fits => exact .active present segment tree root cache fits

private theorem appendHistory {prepared completion window base leaves child}
    (source : WorkerCompletion.AppendSource Blake2b256.Model.hash prepared completion window base leaves child) :
    HistoricalFinish.AppendSource prepared completion window base leaves child := ⟨source.leaf⟩

private theorem historySource {scope result}
    (source : WorkerCompletion.HistorySource Blake2b256.Model.hash scope result) :
    HistoricalFinish.HistorySource scope result := by
  refine ⟨⟨source.windows.selected, source.windows.required, source.windows.roles⟩, source.completion,
    source.stored, source.combined, ?_, source.parentGeometry, source.nextGeometry⟩
  obtain ⟨blocks, leaves, front, parent, edge⟩ := source.transition
  use blocks, leaves, front, retainedHistory parent
  change (match (HistoricalFinish.sourceWindows scope.prepared).next with | none => _ | some _ => _) at edge
  cases picked : (HistoricalFinish.sourceWindows scope.prepared).next with
  | none => rw [picked] at edge; exact edge
  | some window =>
      rw [picked] at edge
      by_cases first : window.start = scope.prepared.before.height + 1
      · simp only [first, ↓reduceIte] at edge ⊢
        exact appendHistory edge
      · simp only [first, ↓reduceIte] at edge ⊢
        exact ⟨edge.1, appendHistory edge.2⟩

/-- The selected historical model uses the same source cache and geometry
as the concrete local worker. The occurrence is assembled here from its
header, rows, semantic completion and child; no acceptance is a premise. -/
theorem history {sdk parent input scope sprout completion child}
    (core : LocalSource.TransitionCore sdk parent input scope sprout completion child)
    (header : HeaderChecked) (rows : List Receipt)
    (combined : ∀ h, header.combined = some h → completion.blockCommitment = some h) :
    HistoricalFinish.HistorySource scope ⟨header, rows, completion, child⟩ := by
  have source := core.history.worker (scope := scope) header rows core.installed combined
  have model : Blake2b256.hash = Blake2b256.Model.hash := funext fun person =>
    funext (Blake2b256.hash_eq_model person)
  exact historySource (model ▸ source)

/-- The actual compatibility packet supplies exactly the declared counts and
ordered recoveries. These checks are indexed by the unmodified fold, before
any Sprout cache or trace is restored by the installer. -/
structure PacketFields (m : Meaning) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (fold completion : Completion) : Prop where
  sigops : HistoricalFinish.SigopsSource scope receipts
  saplingRecovery : HistoricalFinish.Sapling.Source scope receipts fold.recovered
  ironwoodRecovery : HistoricalFinish.Ironwood.Source m.recovery scope receipts fold.ironwoodRecovered
  sigops_eq : fold.sigops = completion.sigops
  sapling_eq : fold.recovered = completion.recovered
  orchard_eq : fold.orchardRecovered = completion.orchardRecovered
  ironwood_eq : fold.ironwoodRecovered = completion.ironwoodRecovered

/-- Lift the concrete original-row producers into the NU8 historical
finisher's source fields. Residual JoinSplit rows carry no counts or foreign
recovery fields; neither property is a checker-success assumption. -/
theorem ofProduced {m : Meaning} {sdk parent input} {plan : Plan} {sprout completion child}
    {out : Produced plan} {residual : List Receipt} {packet : Materialized plan} {fold : Completion}
    (core : LocalSource.TransitionCore sdk parent input plan.scope sprout completion child)
    (sites : plan.InputSource) (verdicts : plan.mode.verdicts = true)
    (recovery : plan.mode.recovery = true) (orchardRecovery : plan.mode.orchardRecovery = true)
    (meaning : m.recovery = Zcash.Pools.Orchard.Recovery.LocalExec.primitives)
    (declared : OriginalOutputs plan.scope completion.recovered completion.orchardRecovered completion.ironwoodRecovered)
    (produced : plan.produce = .ok out) (woven : plan.materialize out residual = .ok packet)
    (folded : SourceReceiptCompletion plan.scope.prepared plan.jobs packet.receipts 0 fold)
    (clean : ∀ row ∈ residual, row.saplingRecovery = [] ∧ row.ironwoodRecovery = [])
    (zero : ∀ row ∈ residual, row.sigops = 0) :
    PacketFields m plan.scope packet.receipts fold completion := by
  let original := core.preparation.original
  have alignment := core.preparation.sigopsAlignment verdicts sites
  obtain ⟨out_eq, _, read⟩ := Plan.materialize_source woven
  have source := out_eq.symm ▸ (Plan.produce_source produced)
  obtain ⟨aligned, _⟩ := packet.aligned source read folded.exactShapes
  have counts : Sigops.Replies (LocalSource.sigopsPlan plan.scope) packet.receipts :=
    plan.materialize_sigops original verdicts alignment.build produced (out_eq ▸ aligned) folded.exactShapes zero
  have exactSigops : fold.sigops = completion.sigops := by
    rw [(Sigops.receipt_fold folded).1, Nat.zero_add, counts.sum, core.counts]
  obtain ⟨sapling, ironwood, recovered⟩ := WorkerCompletion.LocalSourceRecovery.ofProduced_selected
    original recovery orchardRecovery produced woven folded clean
  obtain ⟨saplingEq, orchardEq, ironwoodEq⟩ := recovered.unique declared
  exact ⟨⟨alignment.contexts, alignment.aligned, counts⟩, saplingSource sapling,
    meaning.symm ▸ ironwoodSource ironwood, exactSigops, saplingEq, orchardEq, ironwoodEq⟩

end Zcash.Runtime.NU8Capacity.SourceHistorical.FinishFields
