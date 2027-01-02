import Zcash.Runtime.Historical.CanonicalGroth
import Zcash.Runtime.Historical.CanonicalPhgr
import Zcash.Runtime.Historical.CanonicalDigest
import Zcash.Runtime.Historical.LocalHistoryGenesis

namespace Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

open WorkerReplay (World)
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Chain.Historical.Branch

/-- The selected embedded artifacts. This construction discharges representation
and decoder pins only: no setup association or proof-knowledge claim. -/
def canonicalKeys : KeySource :=
  ⟨canonicalSpend,canonicalOutput,canonicalSproutGroth16,canonicalPhgr,canonicalPhgrDigest⟩

theorem startLocal_canonical {deployment profile raw s}
    (source : Source deployment profile raw) (host : ReferenceHost) (ready : host.live 9 s) :
    ∃ (p : Providers) (initial : State) (t : World),
      startLocal LocalDecision.check (.local deployment) profile raw s = .ok (.ok (p, ⟨⟨initial, []⟩, 0⟩)) t ∧
      Opened host canonicalKeys deployment profile raw p initial t :=
  startLocal_complete source canonicalKeys host ready

end Zcash.Runtime.Historical.BranchProbe.RawLocalOpening

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization
open LocalDelivery (Capacity TreeFunded)
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Report

/-- The actual raw-genesis runner with no caller-supplied key or key-validity premise. -/
theorem from_genesis_canonical {deployment profile raw world final context spool failed} {capacity : Capacity} {inputs : List Input}
    (genesis : RawLocalOpening.Source deployment profile raw)
    (references : RawLocalOpening.ReferenceHost) (physical : references.live 9 world)
    (route : ∀ initial, LocalHeader.GenesisSource profile raw initial →
      Route (LocalSource.Allowed deployment) initial (inputs.map LocalSource.candidate) final)
    (host : ∀ (providers : Providers) (initial : State) (s : WorkerReplay.World)
      (opened : RawLocalOpening.Opened references RawLocalOpening.canonicalKeys deployment profile raw providers initial s),
      let c : Controller := ⟨⟨initial,[]⟩,0⟩
      let selected := LocalSource.StartupSelection.ofCapability opened.toCapability
      ∃ (live : LocalPhase → ReplayState) (_ : LocalDelivery.Host providers live),
        TreeFunded providers live .ready c (inputs.map LocalSource.candidate) 0 0 s ∧
        (prefixNeed (c := c) context false 0 selected (route initial opened.genesis)).Covers capacity ∧
        QuotedStorage providers live context spool failed capacity.spool
          (attemptWith providers (c.generation + (inputs.map LocalSource.candidate).length)
            (configured providers false false)))
    (issuances : inputs.length ≤ WorkerResources.availableJobs HistoryStaged.jobBound 0) :
    let blocks := inputs.map LocalSource.candidate
    At (do
      match ← startLocal LocalDecision.check (.local deployment) profile raw with
      | .error e => pure (Except.error e : Except LocalStartupError (Providers × Zcash.Chain.Historical.Branch.Outcome))
      | .ok (providers,c) =>
        let check := attemptWith providers (c.generation + blocks.length) (configured providers false false)
        let out ← switchM (persistAttempt context spool failed check) c [] blocks
        pure (Except.ok (providers,out))) world (fun result _ =>
      ∃ (providers : Providers) (out : Zcash.Chain.Historical.Branch.Outcome) (initial : State) (fresh : List Edge),
        result = Except.ok (providers,out) ∧ LocalHeader.GenesisSource profile raw initial ∧ GenesisDerived profile initial ∧
        out.failure = none ∧ out.progress = inputs.length ∧ out.published.active.state = final ∧
        StateInvariant out.published.active.state ∧ GenesisDerived profile out.published.active.state ∧
        SourceSpine (LocalSource.Allowed deployment) initial out.published.active ∧
        SourceTotal out.published.active out.published.active.state.chainWork ∧
        Suffix ⟨initial,[]⟩ fresh out.published.active ∧ fresh.map Edge.source = inputs ∧
        ∀ e ∈ fresh, Observed WorkerLocalExecution.interpretations providers e) :=
  from_genesis genesis RawLocalOpening.canonicalKeys references physical route host issuances

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
