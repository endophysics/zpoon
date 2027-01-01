import Zcash.Runtime.NU8SourceOpeningCore
import Zcash.Runtime.NU8SourceOperatingPrimitive
import Zcash.Runtime.NU8SourceHistoricalStartupOriginal
import Zcash.Experimental.NU8.Acceptance.ConcreteSha

namespace Zcash.Runtime.NU8SourceOpening
open Zcash.Runtime.Historical Zcash.Runtime.NU8Prefix NU8Capacity
open NU8Capacity.Selection (WorkerOpening)
open NU8Capacity.SourceHistorical
open Zcash.Experimental.NU8.Acceptance
open Zcash.Validation.Historical
open Zcash.Validation.Historical.Ironwood
open BranchProbe.RawLocalOpening (KeySource)

/-- The selected historical opening for the concrete executable. Pure
admission and key selection come from the deployment and pinned artifacts;
only profile/genesis reads and reference creation are host services. -/
structure LocalOpening (startup : ExecutionConfig.Startup) (sdk : JoinSplitPlan.Ed25519Deployment)
    (profileBytes raw : ByteArray) (overlay : Bool) (cut : Option Nat) (live : World → Prop) where
  deployment : DeploymentSource sdk profileBytes raw overlay cut
  keys : KeySource
  execution : startup.config = .local sdk
  host : OpeningHost startup profileBytes raw live

abbrev LocalOpening.worker {startup sdk profileBytes raw overlay cut live}
    (opening : LocalOpening startup sdk profileBytes raw overlay cut live)
    (workers : Option Nat) (frames : Nat) (batch : Option NU8BatchOwner.Options) :=
  workerOpening (check := LocalDecision.check) (workers := workers) (frames := frames) (batch := batch)
    opening.deployment opening.keys opening.execution opening.host

/-- After opening, the providers of the actual returned setup own the exact
Sapling, PHGR and Groth16 pins and the declared signing authority. The model
uses the same selected SHA, Sinsemilla and Pedersen interpretations. -/
theorem historicalProfile {startup sdk profileBytes raw overlay cut live m workers frames batch setup}
    (opening : LocalOpening startup sdk profileBytes raw overlay cut live)
    (meaning : NU8SourceOperating.ConcreteMeanings m)
    (established : (opening.worker workers frames batch).Established setup) :
    LocalProfile m setup.providers sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16 := by
  have p := workerOpening.providers opening.deployment opening.keys opening.execution opening.host established
  exact ⟨p.execution,p.localHash,p.script,p.challenge,p.state,p.signatures,p.sapling,p.phgr,p.groth,
    meaning.sha.trans (funext Digest.sha_eq_model),meaning.sinsemilla,meaning.pedersen⟩

/-- Lower an original transition prescription to the actual prefix source.
Allowed historical edges are produced from the raw transition facts; the
caller supplies no accepted edge, retained path, or profile check. -/
def LocalOpening.originalSource {startup sdk profileBytes raw overlay cut live m lines workers frames batch}
    (opening : LocalOpening startup sdk profileBytes raw overlay cut live)
    (meaning : NU8SourceOperating.ConcreteMeanings m)
    (source : ∀ setup, (opening.worker workers frames batch).Established setup →
      OriginalPrefix setup lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16) :
    ∀ setup, (opening.worker workers frames batch).Established setup →
      PrefixSource setup m lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16 :=
  fun setup established =>
    (source setup established).bind (historicalProfile opening meaning established) meaning.recovery

/-- Causal file and attempt effects for one already prescribed source
prefix. The selected profile and Action option are derived from opening,
so the host cannot replace either with an unrelated initialized provider. -/
structure PrefixHost {startup sdk profileBytes raw overlay cut live m lines workers frames batch}
    (opening : LocalOpening startup sdk profileBytes raw overlay cut live)
    (source : ∀ setup, (opening.worker workers frames batch).Established setup →
      PrefixSource setup m lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16)
    (paths : NU8Acceptance.WorkerPaths) where
  positioned : IO.FS.Handle → Nat → World → Prop
  openFile : ∀ s, live s → At (IO.FS.Handle.mk paths.historical.advance .read) s
    (fun file t => positioned file 0 t)
  read : ∀ setup, (opening.worker workers frames batch).Established setup →
    ∀ file i s, i < setup.last → positioned file i s →
    At file.getLine s (fun row t => row = lines (i + 1) ∧ positioned file (i + 1) t)
  attempt : ∀ setup (opened : (opening.worker workers frames batch).Established setup), ∀ file c x s,
    (source setup opened).parent c → positioned file (c.generation+1) s →
    AttemptTurns setup.providers c ⟨x, []⟩ s (positioned file (c.generation+1))
  eof : ∀ setup, (opening.worker workers frames batch).Established setup → ∀ file s, positioned file setup.last s →
    At file.getLine s (fun row t => row.isEmpty = true ∧ positioned file setup.last t)
  finished : ∀ setup, (opening.worker workers frames batch).Established setup → ∀ file s,
    positioned file setup.last s → live s

/-- Convert the independent source prefix and narrow IO host to the existing
actual startup/replay worker input. -/
def PrefixHost.startupPrefix {startup sdk profileBytes raw overlay cut live m lines paths workers frames batch}
    {opening : LocalOpening startup sdk profileBytes raw overlay cut live}
    {source : ∀ setup, (opening.worker workers frames batch).Established setup →
      PrefixSource setup m lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16}
    (host : PrefixHost opening source paths) (meaning : NU8SourceOperating.ConcreteMeanings m) :
    StartupPrefix (opening.worker workers frames batch) m lines paths sdk
      opening.keys.sapling opening.keys.phgr opening.keys.groth16 where
  positioned := host.positioned
  action := rfl
  selected := fun _ established => historicalProfile opening meaning established
  source := source
  openFile := host.openFile
  read := host.read
  attempt := host.attempt
  eof := host.eof
  finished := host.finished

def PrefixHost.prefix {startup sdk profileBytes raw overlay cut live m lines paths workers frames batch}
    {opening : LocalOpening startup sdk profileBytes raw overlay cut live}
    {source : ∀ setup, (opening.worker workers frames batch).Established setup →
      PrefixSource setup m lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16}
    (host : PrefixHost opening source paths) (meaning : NU8SourceOperating.ConcreteMeanings m) :
    (opening.worker workers frames batch).Prefix m lines paths :=
  (host.startupPrefix meaning).prefix

/-- Run actual raw startup followed by file replay and EOF at the selected cut.
The historical source supplied to `host` can be `opening.originalSource` so
no accepted future occurrence is needed from the caller. -/
theorem PrefixHost.startup {startup sdk profileBytes raw overlay cut live m lines paths workers frames batch monitor s}
    {opening : LocalOpening startup sdk profileBytes raw overlay cut live}
    {source : ∀ setup, (opening.worker workers frames batch).Established setup →
      PrefixSource setup m lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16}
    (host : PrefixHost opening source paths) (meaning : NU8SourceOperating.ConcreteMeanings m)
    (initial : live s) :
    At (do
      let options := localOptions startup LocalDecision.check workers frames batch overlay
      let setup ← NU8Acceptance.prepareWorkerReplay options paths cut monitor
      let replay ← NU8Acceptance.replayPrepared options paths setup
      pure (setup, replay)) s (fun (setup,replay) t => live t ∧ (opening.worker workers frames batch).Replayed m lines setup replay) :=
  (host.startupPrefix meaning).startup initial

/-- With original-byte source transitions, the actual replay returns the
prescribed state at the checked cutoff. The path itself is still the one the
worker built from the original lines. -/
theorem PrefixHost.originalStartup {startup sdk profileBytes raw overlay cut live m lines paths workers frames batch monitor s}
    {opening : LocalOpening startup sdk profileBytes raw overlay cut live}
    (meaning : NU8SourceOperating.ConcreteMeanings m)
    (original : ∀ setup, (opening.worker workers frames batch).Established setup →
      OriginalPrefix setup lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16)
    (host : PrefixHost opening (opening.originalSource meaning original) paths)
    (initial : live s) :
    At (do
      let options := localOptions startup LocalDecision.check workers frames batch overlay
      let setup ← NU8Acceptance.prepareWorkerReplay options paths cut monitor
      let replay ← NU8Acceptance.replayPrepared options paths setup
      pure (setup, replay)) s (fun (setup,replay) t => live t ∧
        ∃ facts : (opening.worker workers frames batch).Replayed m lines setup replay,
          replay.controller.active.state = (original setup facts.1).state setup.last) := by
  apply ((opening.worker workers frames batch).prepare initial).bind
  intro setup reached opened
  apply ((host.startupPrefix meaning).replayParent opened.2 opened.1).bind
  intro replay finish result
  obtain ⟨alive,facts,parent⟩ := result
  change replay.controller.active.state = (original setup opened.2).state replay.controller.generation at parent
  rw [facts.2.1.cut] at parent
  exact At.pure ⟨alive,facts,parent⟩

end Zcash.Runtime.NU8SourceOpening
