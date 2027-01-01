import Zcash.Runtime.NU8SourceHistorical
import Zcash.Runtime.NU8SourceHistoricalStartupWire
import Zcash.Runtime.NU8HistoricalOneLine

namespace Zcash.Runtime.NU8Capacity.SourceHistorical

open Zcash.Experimental.NU8.Acceptance (Meaning)
open Zcash.Primitives Zcash.Validation.Historical Zcash.Chain.Historical Zcash.Runtime.Historical
open Zcash.Runtime.NU8Prefix Zcash.Runtime.NU8Capacity.Selection

/-- A semantic prefix invariant and independently prescribed next occurrence.
No IO/world or worker outcome indexes this source program. -/
structure PrefixSource (setup : ReplaySetup) (m : Meaning) (lines : Nat → String)
    (sdk : JoinSplitPlan.Ed25519Deployment) (sapling : SaplingGroth16.Keys)
    (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) where
  parent : Branch.Controller → Prop
  genesis : parent (historicalPrefixInitial setup)
  next : ∀ c, parent c → c.generation < setup.last →
    ∃ x scope result, AdvanceWire (lines (c.generation + 1)) c.generation x ∧
      Allowed m sdk sapling phgr groth c ⟨x, []⟩ scope result ∧ StagedBounds x ∧
      parent ⟨successor c ⟨x, []⟩ result, c.generation + 1⟩

/-- The finite cut has a next source occurrence at each semantic prefix.
Physical read, counter/trace allocation and report service occur only at
worlds reached by the original opened file. -/
structure StartupPrefix {options startup profileBytes raw cut live}
    (input : WorkerOpening options startup profileBytes raw cut live) (m : Meaning)
    (lines : Nat → String) (paths : NU8Acceptance.WorkerPaths)
    (sdk : JoinSplitPlan.Ed25519Deployment) (sapling : SaplingGroth16.Keys)
    (phgr : PHGR.SelectedKey) (groth : Groth16.SelectedSproutKey) where
  positioned : IO.FS.Handle → Nat → World → Prop
  action : options.authorization.action = some Ironwood.LocalDecision.check
  selected : ∀ setup, input.Established setup → LocalProfile m setup.providers sdk sapling phgr groth
  source : ∀ setup, input.Established setup → PrefixSource setup m lines sdk sapling phgr groth
  openFile : ∀ s, live s → At (IO.FS.Handle.mk paths.historical.advance .read) s
    (fun file t => positioned file 0 t)
  read : ∀ setup, input.Established setup → ∀ file i s, i < setup.last → positioned file i s →
    At file.getLine s (fun row t => row = lines (i + 1) ∧ positioned file (i + 1) t)
  attempt : ∀ setup (opened : input.Established setup), ∀ file c x s,
    (source setup opened).parent c → positioned file (c.generation+1) s →
    AttemptTurns setup.providers c ⟨x, []⟩ s (positioned file (c.generation+1))
  eof : ∀ setup, input.Established setup → ∀ file s, positioned file setup.last s →
    At file.getLine s (fun row t => row.isEmpty = true ∧ positioned file setup.last t)
  finished : ∀ setup, input.Established setup → ∀ file s, positioned file setup.last s → live s

private theorem StartupPrefix.reachedSource {options startup profileBytes raw cut live m lines paths sdk sapling phgr groth}
    {input : WorkerOpening options startup profileBytes raw cut live}
    (data : StartupPrefix input m lines paths sdk sapling phgr groth) {setup file start}
    (established : input.Established setup) (opened : data.positioned file 0 start)
    {c s} (reached : HistoricalPrefixReached setup file id (some policy) lines start c s) :
    data.positioned file c.generation s ∧ (data.source setup established).parent c := by
  have prof := data.selected setup established
  induction reached with
  | initial => exact ⟨opened, (data.source setup established).genesis⟩
  | @next c s t u x ok prior room got decoded ran ih =>
    obtain ⟨_,v,read,rfl,hv⟩ := data.read setup established file c.generation s room ih.1
    have same := (EST.Out.ok.inj (read.symm.trans got)).2
    subst v
    obtain ⟨original,scope,result,wire,valid,bounds,next⟩ := (data.source setup established).next c ih.2 room
    cases Except.ok.inj ((wire.decode prof.execution (c.generation + 1)).symm.trans decoded)
    have check := valid.attempt prof (data.attempt setup established file c original t ih.2 hv)
      bounds (Nat.lt_succ_self _) hv
    simp only [prof.execution, Option.isSome_some] at ran
    obtain ⟨_,w,done,hw,other,rfl,selected,_,_⟩ := check
    obtain ⟨equal,rfl⟩ := EST.Out.ok.inj (done.symm.trans ran)
    cases Except.ok.inj equal
    refine ⟨hw, ?_⟩
    change (data.source setup established).parent ⟨(Branch.install ok).active, c.generation+1⟩
    rw [selected]
    exact next

/-- Discharge the maintained raw-prefix driver with source facts before each
reached attempt, then carry its exact retained parent into the next line. -/
def StartupPrefix.prefix {options startup profileBytes raw cut live m lines paths sdk sapling phgr groth}
    {input : WorkerOpening options startup profileBytes raw cut live}
    (data : StartupPrefix input m lines paths sdk sapling phgr groth) : input.Prefix m lines paths where
  positioned := data.positioned
  openFile := data.openFile
  finished := data.finished
  files := by
    intro setup established file start opened
    rw [data.action]
    change HistoricalPrefixFile setup file id (some policy) lines (data.positioned file)
      (HistoricalAttemptPrefixSupply m (data.positioned file)) start
    have prof := data.selected setup established
    refine ⟨?_, ?_, ?_⟩
    · intro c s _ room before
      exact data.read setup established file c.generation s room before
    · intro c s t reached room _ liveAt _
      have prior := (data.reachedSource established opened reached).2
      obtain ⟨x,scope,result,wire,valid,bounds,_⟩ := (data.source setup established).next c prior room
      have run := valid.service prof (data.attempt setup established file c x t prior liveAt) bounds
      refine ⟨⟨x, []⟩, wire.decode prof.execution _, .selectedLocal (config := .local sdk) ?_⟩
      refine ⟨run.selection, run.allocate, run.bounds, ?_, run.report⟩
      obtain ⟨scope', residual, src⟩ := run.source
      refine ⟨scope', residual, { src with finish := ?_ }⟩
      dsimp only
      intro produced packet tree folded made woven picked complete
      obtain ⟨out, finish, writer, _⟩ := src.finish produced packet tree folded made woven picked complete
      exact ⟨out, finish, writer, trivial⟩
    · intro _ s _ _ atEnd
      exact data.eof setup established file s atEnd

/-- Retain the source-prefix invariant at the actual returned controller.
EOF changes only the world; it cannot substitute a different cut. -/
theorem StartupPrefix.replayParent {options startup profileBytes raw cut live m lines paths sdk sapling phgr groth setup s}
    {input : WorkerOpening options startup profileBytes raw cut live}
    (data : StartupPrefix input m lines paths sdk sapling phgr groth)
    (established : input.Established setup) (initial : live s) :
    At (NU8Acceptance.replayPrepared options paths setup) s (fun replay t =>
      live t ∧ input.Replayed m lines setup replay ∧ (data.source setup established).parent replay.controller) := by
  have reachedParent : At (NU8Acceptance.replayPrepared options paths setup) s
      (fun replay _ => (data.source setup established).parent replay.controller) := by
    unfold NU8Acceptance.replayPrepared
    apply (data.openFile s initial).bind
    intro file t opened
    simp only [input.selected, Option.isSome_some, ↓reduceIte]
    refine At.bind (p := fun (use : HistoricalUse) w => use = id ∧ data.positioned file 0 w)
      (At.pure ⟨rfl, opened⟩) ?_
    rintro use u ⟨rfl, hu⟩
    have fileInput := data.prefix.files setup established file u hu
    rw [data.action] at fileInput ⊢
    have shape := established.2.2.1.coordinates
    refine (replayFile_reached_complete shape.1 shape.2 fileInput
      (historical_attempt_prefix_delivery m (data.positioned file)) hu).weaken ?_
    rintro r _ ⟨_, _, _, reached, _⟩
    exact (data.reachedSource established hu reached).2
  exact (At.unique (data.prefix.replay established initial) reachedParent).weaken
    (fun _ _ ⟨⟨alive, replayed⟩, parent⟩ => ⟨alive, replayed, parent⟩)

/-- Complete actual startup and replay, including the original EOF check. -/
theorem StartupPrefix.startup {options startup profileBytes raw cut live m lines paths sdk sapling phgr groth monitor s}
    {input : WorkerOpening options startup profileBytes raw cut live}
    (data : StartupPrefix input m lines paths sdk sapling phgr groth) (initial : live s) :
    At (do
      let setup ← NU8Acceptance.prepareWorkerReplay options paths cut monitor
      let replay ← NU8Acceptance.replayPrepared options paths setup
      pure (setup, replay)) s (fun (setup,replay) t => live t ∧ input.Replayed m lines setup replay) := by
  apply (input.prepare initial).bind
  intro setup t opened
  exact ((data.prefix).replay opened.2 opened.1).bind fun _ _ result => At.pure result

end Zcash.Runtime.NU8Capacity.SourceHistorical
