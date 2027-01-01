module

public import Zcash.Runtime.Historical.SproutPublication
public import Zcash.Runtime.Historical.WorkerAuthorization
public import Zcash.Runtime.Historical.WorkerPublicationProofs
public import Zcash.Runtime.Historical.WorkerStageProofs
import all Zcash.Runtime.Historical.BranchRuntime

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerPhgr

open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open WorkerAuthorization WorkerPublication WorkerStage

/-- The configured worker owns PHGR before the retained wrapper projects
its input receipts. This applies with or without the optional Equihash gate. -/
theorem configured_phgrAuthorizer {providers b}
    (selected : providers.proofRoute.phgr.mode ≠ .native)
    (issued : Returned (backend providers) b) (equihash : Bool) :
    PhgrProofAuthorizer providers (configured providers equihash false b) := by
  cases gate : (equihash && !providers.state.verdicts) <;>
    simpa only [configured, Function.comp_apply, gate, Bool.false_eq_true, ↓reduceIte, id_eq] using
      worker_phgrAuthorizer selected issued (equihash && !providers.state.verdicts)

/-- The newly checked edges, in the order of the submitted candidates. An
ordinal selects an occurrence even when the same source bytes recur. -/
structure Fresh (p : Interpreters) (blocks : List Candidate) (edges : List Edge) : Prop where
  sources : edges.map Edge.source = blocks.map Candidate.source
  checked : ∀ {i : Nat} {edge : Edge}, edges[i]? = some edge → LocalSproutPhgr p edge

private theorem fresh_of_checked {p} {blocks : List Candidate} {edges : List Edge}
    (sources : edges.map Edge.source = blocks.map Candidate.source)
    (checked : ∀ edge ∈ edges, LocalSproutPhgr p edge) : Fresh p blocks edges :=
  ⟨sources, fun found => checked _ (List.mem_of_getElem? found)⟩

/-- The submitted candidate at this ordinal has a freshly checked edge at
that same ordinal, with the original input (bytes and received time). -/
theorem Fresh.atCandidate {p blocks edges} (fresh : Fresh p blocks edges)
    {i : Nat} {input : Candidate} (entered : blocks[i]? = some input) :
    ∃ edge, edges[i]? = some edge ∧ edge.source = input.source ∧ LocalSproutPhgr p edge := by
  have sources := congrArg (fun rows : List Input => rows[i]?) fresh.sources
  rw [List.getElem?_map, List.getElem?_map, entered] at sources
  cases found : edges[i]? with
  | none => simp [found] at sources
  | some edge =>
    exact ⟨edge, rfl, by simpa only [found, Option.map_some, Option.some.injEq] using sources,
      fresh.checked found⟩

/-- Read PHGR from the actual spool-wrapped retained return. The nominated
contender identifies the replay inputs, not the proof observations. -/
theorem chooseRetained_phgr {p providers realize limit context spool failed book key result}
    (laws : StateIOExchanges p providers (replayBackend providers realize))
    (owns : ∀ b, Returned (backend providers) b → PhgrProofAuthorizer providers (realize b))
    (ran : Returned (chooseRetained providers realize (persistAttempt context spool failed) limit book key) result)
    (published : result.status = .published) :
    ∃ tip base fresh, nominate book = .ok tip ∧ key = ticket book tip ∧
      Matches result.book.current.active tip.path ∧
      rewind book.current.generation book.current.active (handles book tip) = .ok base ∧
      Suffix base fresh result.book.current.active ∧
      Fresh p (replacement book tip) fresh ∧ result.progress = (replacement book tip).length := by
  obtain ⟨tip, base, fresh, nominated, owned, matched, cut, suffix, sources, checked, progress⟩ :=
    publishM_returned (fun _ _ _ done => attemptWith_phgr_installed laws
      (fun b issued => replayBackend_phgrAuthorizer (owns b issued)) (persistAttempt_readback done)) ran published
  exact ⟨tip, base, fresh, nominated, owned, matched, cut, suffix, fresh_of_checked sources checked, progress⟩

/-- Commit the staged undo and block inputs in wire order. The actual
wrapped switch must succeed from the selected cut to expose its PHGR rows. -/
theorem commitStaged_phgr {p providers realize context spool failed c owner u b n undo blocks keys stage out}
    (laws : StateIOExchanges p providers realize)
    (owns : ∀ backend', Returned (backend providers) backend' → PhgrProofAuthorizer providers (realize backend'))
    (entered : Stage.Source stage owner u b n undo blocks) (same : c.generation = owner.generation)
    (undoCount : undo.length = u) (blockCount : blocks.length = b)
    (selected : selectHandles c.generation c.active.records undo = .ok keys)
    (ran : Returned (commitStaged (fun limit => persistAttempt context spool failed
      (attemptWith providers limit realize)) c owner.wire stage) out)
    (committed : out.failure = none) :
    ∃ base fresh, rewind c.generation c.active keys = .ok base ∧
      Suffix base fresh out.published.active ∧ Fresh p blocks fresh ∧ out.progress = blocks.length := by
  rw [commitStaged_source entered same undoCount blockCount selected] at ran
  obtain ⟨base, fresh, cut, suffix, sources, checked, progress⟩ :=
    switchM_returned (fun _ _ _ done => attemptWith_phgr_installed laws owns (persistAttempt_readback done))
      ran committed
  exact ⟨base, fresh, cut, suffix, fresh_of_checked sources checked, progress⟩

end Zcash.Runtime.Historical.BranchProbe.WorkerPhgr
