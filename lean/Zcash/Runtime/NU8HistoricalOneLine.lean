module

public import Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8ServeProof
import all Zcash.Runtime.NU8Acceptance
import all Zcash.Runtime.NU8Prefix
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Zcash.Runtime.NU8Capacity.Selection

open Zcash.Experimental.NU8 Zcash.Primitives Zcash.Primitives.Historical Zcash.Validation.Historical
open Zcash.Chain.Historical Zcash.Runtime.Historical Zcash.Runtime.NU8Prefix

private theorem WorkerOpening.replayAllocation {options startup profileBytes raw cut live setup}
    (input : WorkerOpening options startup profileBytes raw cut live)
    (established : input.Established setup) :
    ∃ monitor t u, allocateLocalReplayProviders monitor input.keys input.sprout input.phgr startup.config t =
      .ok setup.providers u := by
  obtain ⟨paths,monitor,s,u,hs,ran⟩ := established.2.2.2
  unfold NU8Acceptance.prepareWorkerReplay at ran
  rw [input.selected] at ran
  obtain ⟨_,t,opened,ran⟩ := BranchProbe.returned_bind ran
  have ht : live t := by
    obtain ⟨_,w,opening,hw,_⟩ := openLocalReplay_complete (input.profile s hs) input.admitted
      input.supported input.genesis input.rawFile
    exact (EST.Out.ok.inj (opening.symm.trans opened)).2 ▸ hw
  obtain ⟨_,v,groth,ran⟩ := BranchProbe.returned_bind ran
  obtain ⟨_,v',selectedGroth,rfl,hv⟩ := input.grothKeys t ht
  obtain ⟨rfl,world⟩ := EST.Out.ok.inj (groth.symm.trans selectedGroth)
  subst v'
  obtain ⟨_,w,keys,ran⟩ := BranchProbe.returned_bind ran
  obtain ⟨_,w',selectedKeys,rfl,hw⟩ := input.saplingKeys v hv
  obtain ⟨rfl,world⟩ := EST.Out.ok.inj (keys.symm.trans selectedKeys)
  subst w'
  obtain ⟨_,z,phgr,ran⟩ := BranchProbe.returned_bind ran
  obtain ⟨_,z',selectedPhgr,rfl,_⟩ := input.phgrKeys w hw
  obtain ⟨rfl,world⟩ := EST.Out.ok.inj (phgr.symm.trans selectedPhgr)
  subst z'
  unfold prepareLocalReplay at ran
  obtain ⟨p,v,allocated,ran⟩ := BranchProbe.returned_bind ran
  cases (EST.Out.ok.inj ran).1
  exact ⟨monitor,z,v,allocated⟩

/-- Read the selected mode off the very provider allocation used by raw-genesis
startup. The key-route equalities check the acquired keys against the fixed
configuration; no historical check or replay is a premise. -/
theorem WorkerOpening.historicalLocalMode {options startup profileBytes raw cut live setup m check}
    (input : WorkerOpening options startup profileBytes raw cut live)
    (established : input.Established setup)
    (groth : input.sprout.mode = startup.config.authorization.sproutGroth16)
    (phgr : input.phgr.mode = startup.config.authorization.sproutPhgr)
    (sha : m.sha = Sha256.Model.hash)
    (sinsemilla : m.sinsemilla = Sinsemilla.tree)
    (pedersen : m.pedersen = Pedersen.Protocol.tree) :
    HistoricalLocalMode m setup.providers startup.config (NU8Acceptance.historicalAction check) := by
  obtain ⟨monitor,t,u,allocated⟩ := input.replayAllocation established
  unfold allocateLocalReplayProviders at allocated
  obtain ⟨_,_,_,allocated⟩ := BranchProbe.returned_bind allocated
  obtain ⟨_,_,_,allocated⟩ := BranchProbe.returned_bind allocated
  obtain ⟨_,_,_,allocated⟩ := BranchProbe.returned_bind allocated
  obtain ⟨_,_,_,allocated⟩ := BranchProbe.returned_bind allocated
  rw [← (EST.Out.ok.inj allocated).1]
  refine ⟨rfl,?_,rfl,rfl,?_,?_,sha,sinsemilla,pedersen⟩
  · cases h : startup.config <;>
      simp [BranchProbe.Providers.readyFor, NU8Acceptance.historicalAction, ScriptLocal.combined,
        ScriptLocal.withEcdsa, ScriptLocal.hashes, ScriptLocal.withHashes, groth, phgr, h, ExecutionConfig.authorization,
        ExecutionConfig.signatureMode, AuthorizationMode.covered] <;> decide
  all_goals cases startup.config <;> rfl

/-- Inputs for the original H1 line: a decoded occurrence and independent
source facts, a positioned file including EOF, the actual first counter and
trace allocation, and the diagnostic write. No startup or attempt result is
supplied. -/
structure WorkerOpening.OneLine {options startup profileBytes raw cut live}
    (input : WorkerOpening options startup profileBytes raw cut live) (m : Acceptance.Meaning)
    (lines : Nat → String) (paths : NU8Acceptance.WorkerPaths) (check : NU8Acceptance.ActionCheck) where
  positioned : IO.FS.Handle → Nat → World → Prop
  cutOne : input.admission.last = 1
  action : options.authorization.action = some check
  groth : input.sprout.mode = startup.config.authorization.sproutGroth16
  phgr : input.phgr.mode = startup.config.authorization.sproutPhgr
  sha : m.sha = Sha256.Model.hash
  sinsemilla : m.sinsemilla = Sinsemilla.tree
  pedersen : m.pedersen = Pedersen.Protocol.tree
  openFile : ∀ t, live t → At (IO.FS.Handle.mk paths.historical.advance .read) t
    (fun file u => positioned file 0 u)
  first : ∀ file t, positioned file 0 t → At file.getLine t
    (fun row u => row = lines 1 ∧ positioned file 1 u)
  source : ∀ setup, input.Established setup → ∃ x scope residual,
    decodeReplayAdvance setup.providers 1 0 (lines 1) = .ok x ∧
    (∀ plan, MixedBlockProjection.planExact ⟨x.source.raw,0,x.source.raw.size⟩ = .ok plan →
      MixedBlockCommitments.Staged.ResourceBound plan) ∧
    HistoricalLocalCandidateSource m setup.providers startup.config (NU8Acceptance.historicalAction check)
      (historicalPrefixInitial setup) x scope residual (fun _ => True)
  firstJob : ∀ setup, input.Established setup → ∀ file s t, positioned file 0 s →
    file.getLine s = .ok (lines 1) t → positioned file 1 t →
    At (liftM (m := BaseIO) (setup.providers.sequence.modifyGet fun n => (n + 1, n + 1)) : IO Nat) t
      (fun job u => job = 1 ∧ positioned file 1 u ∧
        At (IO.mkRef ([] : List Lean.Json)) u (fun _ v => positioned file 1 v))
  report : ∀ setup, input.Established setup → ∀ x,
    decodeReplayAdvance setup.providers 1 0 (lines 1) = .ok x →
    ∀ (ok : Branch.Checked (historicalPrefixInitial setup) x) file t, positioned file 1 t →
      At (historicalReport setup.providers (NU8Acceptance.historicalAction check).mode ok) t
        (fun _ u => positioned file 1 u)
  eof : ∀ file t, positioned file 1 t → At file.getLine t
    (fun row u => row.isEmpty = true ∧ positioned file 1 u)
  finished : ∀ file t, positioned file 1 t → live t

theorem WorkerOpening.OneLine.cut_eq {options startup profileBytes raw cut live}
    {input : WorkerOpening options startup profileBytes raw cut live} {m lines paths check setup}
    (data : input.OneLine m lines paths check)
    (established : input.Established setup) : setup.last = 1 := by
  obtain ⟨a,admitted,_,_,last⟩ := established.2.2.1.admission
  exact last.trans ((congrArg Admission.last (Except.ok.inj (admitted.symm.trans input.admitted))).trans data.cutOne)

/-- Build the actual selected startup service at the post-read world of H1.
The real counter turns establish the width of job 1. -/
def WorkerOpening.OneLine.prefix {options startup profileBytes raw cut live}
    {input : WorkerOpening options startup profileBytes raw cut live} {m lines paths check}
    (data : input.OneLine m lines paths check) : input.Prefix m lines paths where
  positioned := data.positioned
  openFile := data.openFile
  files := by
    intro setup established file t start
    obtain ⟨x,scope,residual,decoded,bounds,source⟩ := data.source setup established
    rw [data.action]
    refine HistoricalPrefixFile.ofOneLine (data.cut_eq established) decoded ?_ (data.eof file)
    obtain ⟨_,u,readOne,rfl,hu⟩ := data.first file t start
    have selection := input.historicalLocalMode established data.groth data.phgr data.sha data.sinsemilla data.pedersen
      (check := check)
    have allocate : HistoricalLocalBackendTurns setup.providers (data.positioned file 1) u :=
      (data.firstJob setup established file t u start readOne hu).weaken
        (fun _ _ ⟨one,ready,trace⟩ => ⟨by rw [one]; decide,ready,trace⟩)
    exact ⟨_,u,readOne,rfl,hu,.selectedLocal ⟨selection,fun _ => allocate,bounds,⟨scope,residual,source⟩,
      fun ok w hw => data.report setup established x decoded ok file w hw⟩⟩
  finished := fun setup established file t ht => data.finished file t (data.cut_eq established ▸ ht)

/-- Run the selected startup on one original historical line and consume the
constructed service through `WorkerOpening.Prefix.replay`, including EOF.
The returned historical controller is at height 1 with a retained edge. -/
theorem WorkerOpening.OneLine.replay {options startup profileBytes raw cut live}
    {input : WorkerOpening options startup profileBytes raw cut live} {m lines paths check setup s}
    (data : input.OneLine m lines paths check)
    (established : input.Established setup) (initial : live s) :
    At (NU8Acceptance.replayPrepared options paths setup) s (fun replay t =>
      live t ∧ input.Replayed m lines setup replay ∧
      replay.controller.active.state.height = 1 ∧ replay.controller.active.records ≠ []) := by
  refine (data.prefix.replay established initial).weaken ?_
  intro replay _ ⟨hl,returned⟩
  have height := returned.2.1.spine.height.trans (returned.2.1.cut.trans (data.cut_eq established))
  refine ⟨hl,returned,height,?_⟩
  intro empty
  have spine := returned.2.1.spine.suffix
  rw [empty, List.reverse_nil] at spine
  have noEdges {path} (suffix : Branch.Suffix ⟨setup.initial, []⟩ [] path) :
      path = ⟨setup.initial, []⟩ := by
    generalize eq : ([] : List Branch.Edge) = edges at suffix
    cases suffix with
    | here => rfl
    | next _ => simpa using congrArg List.length eq
  rw [noEdges spine] at height
  exact Nat.noConfusion (established.2.2.1.coordinates.1.symm.trans height)

/-- Complete both startup actions in sequence, from the original profile and
genesis buffers through H1 and EOF. Neither opening nor replay is assumed. -/
theorem WorkerOpening.OneLine.startup {options startup profileBytes raw cut live}
    {input : WorkerOpening options startup profileBytes raw cut live} {m lines paths check monitor s}
    (data : input.OneLine m lines paths check) (initial : live s) :
    At (do
      let setup ← NU8Acceptance.prepareWorkerReplay options paths cut monitor
      let replay ← NU8Acceptance.replayPrepared options paths setup
      pure (setup, replay)) s (fun (setup, replay) t =>
        live t ∧ input.Replayed m lines setup replay ∧
        replay.controller.active.state.height = 1 ∧ replay.controller.active.records ≠ []) := by
  refine (input.prepare initial).bind ?_
  intro setup t ⟨ht,established⟩
  exact (data.replay established ht).bind (fun _ _ returned => At.pure returned)

end Zcash.Runtime.NU8Capacity.Selection
