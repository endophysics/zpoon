module

public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Origin
public import Zcash.Chain.Historical.SaplingLocalRetained

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.SaplingLifecycle

open Zcash.Chain.Historical Zcash.Validation.Historical UtxoProvenance
open Zcash.Pools.Sapling.Statement
open Zcash.Primitives.Pedersen.Protocol (tree)
open Zcash.Primitives.Blake2b256.Model (hash)
open SaplingGroth16 SaplingCircuit SaplingEquationCircuit

/-- The selected creator's local inventory was checked for the exact retained
edge. An inherited common prefix is not inferred to have local authorization. -/
structure HistoricalLocalOutput {m : Meaning} {past : Branch.Path} {old pos leaf site} {keys : Keys}
    (origin : SaplingOutputAt m.sha hash old pos leaf site) (edge : Branch.Edge)
    (accepted : LocalAccepted keys) (checked : LocalSite keys) (input : OutputInputs) : Prop where
  retained : past.records.reverse[site.blockIndex]? = some edge
  original : saplingRecord edge.before edge.source.raw accepted.result = site.block
  result : accepted.result = edge.result
  step : LocalStep m.sha hash tree edge.before edge.source.raw edge.source.receivedAt accepted
  selected : AcceptedSite accepted edge.source.raw site.ordinal site.tx checked
  atInput : checked.plan.outputs[site.index]? = some input
  commitment : input.cmu = leaf
  admitted : input.Admitted Coordinates.group

/-- The anchor cut identifies the original historical edge, and its own
local finisher determines the V4 or V5/V6 site and represented Output. -/
theorem historicalLocalOutput {m : Meaning} {past old pos leaf site keys}
    (origin : SaplingOutputAt m.sha hash old pos leaf site) (withinPath : old <+: Branch.occurrences past)
    (localEdge : ∀ edge : Branch.Edge, past.records.reverse[site.blockIndex]? = some edge →
      StateInvariant edge.before ∧ Branch.LocalObserved (Selection.primitives (ProtocolPedersen.meaning m)) keys edge) :
    ∃ edge accepted checked input, HistoricalLocalOutput (past := past) (keys := keys) origin edge accepted checked input := by
  obtain ⟨edge, owned, same⟩ := Branch.retainedSaplingOutputEdge origin withinPath
  obtain ⟨invariant, observed⟩ := localEdge edge owned
  obtain ⟨accepted, result, step⟩ := observed.localStep
  have record : saplingRecord edge.before edge.source.raw accepted.result = site.block := by
    simpa only [result, saplingRecord, Branch.occurrence, Branch.Edge.after] using same
  have atTx : accepted.result.commitments.projection.block.transactions[site.ordinal]? = some site.tx := by
    have block := congrArg CheckedHistory.AcceptedOccurrence.block record
    change accepted.result.commitments.projection.block = site.block.block at block
    rw [block]
    exact origin.atTx
  obtain ⟨format, span, ⟨view, atView, slot⟩, _⟩ := SaplingHistory.outputReadback
    step.source.preparation.commitments.projection atTx origin.atOutput
  have present : semanticHasSaplingBundle site.tx = true := by
    have output := origin.atOutput
    cases h : site.tx.saplingCommitments with
    | nil => simp [h] at output
    | cons => simp [semanticHasSaplingBundle, h]
  have inventory : ∃ checked, AcceptedSite accepted edge.source.raw site.ordinal site.tx checked := by
    cases view with
    | legacy _ => simp [SaplingTreeOccurrences.outputs] at slot
    | v3 _ => simp [SaplingTreeOccurrences.outputs] at slot
    | v4 _ =>
      obtain ⟨source, checked, _, selected⟩ := step.v4Site invariant atTx atView present
      exact ⟨.v4 source checked, selected⟩
    | v5 v =>
      obtain ⟨source, checked, _, selected⟩ := step.modernSite invariant atTx
        (transaction := .v5 v) atView present
      exact ⟨.modern source checked, selected⟩
    | v6 v =>
      obtain ⟨source, checked, _, selected⟩ := step.modernSite invariant atTx
        (transaction := .v6 v) atView present
      exact ⟨.modern source checked, selected⟩
  obtain ⟨checked, selected⟩ := inventory
  obtain ⟨input, atInput, cmu, admitted⟩ := selected.outputAt step origin.atOutput
  rw [origin.encoded, decodeBase_encodeBase] at cmu
  exact ⟨edge, accepted, checked, input, owned, record, result, step, selected, atInput,
    (Option.some.inj cmu).symm, admitted⟩

/-- Only the historical creator's proof extraction is needed, not any
binding opening for its bundle. The Output witness is a fixed projection
of the assignment at the original Output ordinal. -/
theorem HistoricalLocalOutput.openCircuit {m : Meaning} {past old pos leaf coord keys edge accepted checked input artifact}
    {origin : SaplingOutputAt m.sha hash old pos leaf coord}
    (atOutput : HistoricalLocalOutput (past := past) (keys := keys) origin edge accepted checked input)
    (matrices : checkSystems artifact = true) (setup : (selection keys artifact).Setup)
    {returns : LocalTranscript → Option Assignments}
    (extract : SaplingCircuit.ProofExtraction (selection keys artifact) returns checked.transcript
      checked.plan checked.proofBytes) :
    ∃ a x, returns checked.transcript = some a ∧ SatisfiedRows artifact checked.plan a ∧
      a.outputs[coord.index]? = some x ∧ SatisfiesInput (artifact .output) input x ∧
      (projectAssignment a).outputs[coord.index]? = some (Zcash.Pools.Sapling.Circuit.outputWitness x.get) ∧
      ∃ bytes, checked.proofBytes.outputs coord.index = some bytes ∧
        (selection keys artifact).Checked .output input bytes ∧
        OutputMeaning Coordinates.group Concrete.primitives input (Zcash.Pools.Sapling.Circuit.outputWitness x.get) := by
  have rows := checked.selectedRows (keys := keys) (artifact := artifact)
  obtain ⟨a, returned, sat⟩ := extract setup rows
  obtain ⟨x, atX, sx⟩ := sat.outputs.atLeft atOutput.atInput
  obtain ⟨w, found, meaning⟩ := (checked.ordered (SaplingCircuit.selected matrices) sat).outputs.atLeft atOutput.atInput
  change (projectAssignment a).outputs[coord.index]? = some w at found
  have projected : (projectAssignment a).outputs[coord.index]? =
      some (Zcash.Pools.Sapling.Circuit.outputWitness x.get) := by
    simp [projectAssignment, List.getElem?_map, atX]
  rw [Option.some.inj (found.symm.trans projected)] at meaning
  obtain ⟨bytes, exactBytes, valid⟩ := rows.output _ _ atOutput.atInput
  exact ⟨a, x, returned, sat, atX, sx, projected, bytes, exactBytes, valid, meaning⟩

end Zcash.Experimental.NU8.Acceptance.SaplingLifecycle
