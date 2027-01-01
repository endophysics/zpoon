module

public import Zcash.Runtime.Historical.LocalOriginalRows
public import Zcash.Runtime.Historical.LocalDeliveryTurns
import all Zcash.Runtime.Historical.WorkerAuthorization
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Runtime.Historical.LocalLateDispatch

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.LocalSource

open WorkerReplay WorkerPreparation WorkerAuthorization WorkerAttempt
open WorkerScriptCapture WorkerScriptReplay
open Zcash.Chain.Historical.Branch Zcash.Validation.Historical
open Zcash.Primitives.Historical (Receipt)

/-- The actual native tree identifier reservations and vacant capture cells
used even when the proof checks are entirely local. The host supplies only
physical operations, not checker/transport verdicts or receipts. -/
structure FinishCapture (p : Providers) (s : World) where
  live : World → Prop
  cells : HistoricalCaptureCells live
  identifier : Nat
  noteWorld : World
  treeWorld : World
  cursorWorld : World
  flagWorld : World
  finalWorld : World
  position : IO.Ref Nat
  mismatch : IO.Ref Bool
  rounds : IO.Ref (Array Lean.Json)
  note : TreeAllocation p.note s identifier noteWorld
  sapling : TreeAllocation p.sapling noteWorld identifier treeWorld
  cursor : IO.mkRef (0 : Nat) treeWorld = .mk position cursorWorld
  flag : IO.mkRef false cursorWorld = .mk mismatch flagWorld
  roundsRef : IO.mkRef (#[] : Array Lean.Json) flagWorld = .mk rounds finalWorld
  ready : cells.Holds .cursor position 0 finalWorld ∧ cells.Holds .mismatch mismatch false finalWorld ∧ live finalWorld

structure FinishIssuance (p : Providers) (job : Nat) (s : World) where
  sequenceWorld : World
  issuedWorld : World
  audit : IO.Ref (List Lean.Json)
  historyABI : job + 1 < HistoryStaged.jobBound
  advance : advanceSequence p s = .ok (job + 1) sequenceWorld
  auditRef : IO.mkRef ([] : List Lean.Json) sequenceWorld = .mk audit issuedWorld
  capture : FinishCapture p issuedWorld

abbrev FinishIssueAt (p : Providers) (job : Nat) (s : World) : Prop := Nonempty (FinishIssuance p job s)

def FinishCapture.capture {p s} (physical : FinishCapture p s) (signed : List Receipt) : ScriptTrace.Capture :=
  ⟨signed,#[],physical.position,p.localHash,physical.mismatch,p.script.enabled,#[]⟩

/-- Once the selected owners produce their source witnesses, exactly this
capture and these woven rows reach the finisher. -/
theorem FinishCapture.authorize {p b scope original s entry replay} {rows : LocalOriginalRows.Realization p scope}
    (physical : FinishCapture p s) (opened : backend p entry = .ok b s)
    (verdicts : p.state.verdicts = true) (challenge : p.scriptChallenge = none) (era : p.checkEra scope = .ok ())
    (empty : suppliedRows p replay original = []) :
    ∃ base, b = withSproutGroth16 p base ∧
      let capture := physical.capture rows.signedRows
      let calls := completedCalls p.state (callsFor p base.blake capture physical.rounds physical.identifier rows.signedRows)
        rows.finishedRows
      ((configured p false replay b).authorize scope original).run s = .ok (.ok calls) physical.finalWorld ∧
      calls.receipts = rows.finishedRows ∧ calls.noteJob = physical.identifier := by
  let capture := physical.capture rows.signedRows
  let bundle (base : Backend Transport) := callsFor p base.blake capture physical.rounds physical.identifier rows.signedRows
  let prior (calls : Exchanges Transport) (t : World) :=
    ∃ base, b = withSproutGroth16 p base ∧ calls = bundle base ∧ t = physical.finalWorld
  let post (calls : Exchanges Transport) (t : World) :=
    ∃ base, b = withSproutGroth16 p base ∧ calls = completedCalls p.state (bundle base) rows.finishedRows ∧
      t = physical.finalWorld
  have turns (base : Backend Transport) (route : b = withSproutGroth16 p base) :
      WorkerAuthorization.Turns p base.job base.blake scope rows.signedRows s prior := by
    refine ⟨challenge, physical.identifier, physical.noteWorld, physical.treeWorld, physical.note,
      physical.sapling, .vacant (.inl verdicts) (fun _ => rows.clean) physical.cursor physical.flag ?_⟩
    exact ⟨physical.rounds, physical.finalWorld, physical.roundsRef, base, route, rfl, rfl⟩
  have weave := rows.stateSchedule.turns (prior := prior) (post := post) (by
    intro calls t before
    obtain ⟨base, route, rfl, rfl⟩ := before
    exact ⟨callsFor_receipts .., base, route, rfl, rfl⟩)
  have proofs := proofRows_from_source rows.proofSchedule
  rw [← empty] at proofs
  obtain ⟨calls, t, supplied, _, base, route, rfl, rfl⟩ := configured_authorize_from_source
    (equihash := false) ⟨entry,s,opened⟩ era (fun h => by simp at h) proofs rows.signatureSchedule.complete
    turns rows.positive weave
  have receipts := rows.stateSchedule.completedReceipts (calls := bundle base) (callsFor_receipts ..)
  have identifier : (completedCalls p.state (bundle base) rows.finishedRows).noteJob = physical.identifier := by
    unfold completedCalls
    cases enabled : p.state.enabled <;> cases trees : p.state.trees <;>
      simp [enabled, stateExchanges, trees, bundle, callsFor, authorizeExchanges]
  exact ⟨base,route,supplied,receipts,identifier⟩

theorem FinishCapture.inspectCompletion {p s base w reason} {rows : List Receipt} {finished : List Receipt}
    (physical : FinishCapture p s) (trees : p.state.trees = true) (verdicts : p.state.verdicts = true)
    (captured : Indexed physical.cells (physical.capture rows) 0 w) :
    TransportAt ((completedCalls p.state
      (callsFor p base (physical.capture rows) physical.rounds physical.identifier rows) finished).inspect
      (.error (.completion reason))) () w physical.live := by
  have enabled : p.state.enabled = true := by simp [LocalState.Mode.enabled, trees]
  have exhausted : Indexed physical.cells (physical.capture rows) (physical.capture rows).replies.size w := captured
  simpa only [completedCalls, enabled, stateExchanges, trees, verdicts, ↓reduceIte] using
    completion_inspected (p := p) (fallback := base) (rounds := physical.rounds) (reason := reason)
      (noteJob := physical.identifier) (rows := rows) physical.cells exhausted

theorem realizedNoSproutRefusal {p scope} (rows : LocalOriginalRows.Realization p scope) :
    MixedBlockValidation.checkSproutRefusalFor p.receiptMode scope rows.finishedRows = .ok () := by
  have no := rows.folded.finishFacts.2
  cases last : rows.finishedRows.getLast? <;>
    simp [MixedBlockValidation.checkSproutRefusalFor, last, no]

end Zcash.Runtime.Historical.BranchProbe.LocalSource
