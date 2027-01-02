import Zcash.Runtime.Historical.LocalHistorySelected
import Zcash.Runtime.Historical.LocalSourceStartupOpening

namespace Zcash.Runtime.Historical.BranchProbe.LocalHistory

open WorkerReplay WorkerPublication WorkerAttempt WorkerAuthorization
open LocalDelivery (Capacity TreeFunded)
open Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Validation.Historical.Ironwood
open Zcash.Runtime.Report

/-- The append arm is the worker's own `switchM` applied to the controller
actually produced by raw opening. Later valid occurrences need not supply
new preparation witnesses, later checker returns, or native receipts. -/
theorem from_genesis {deployment profile raw world final context spool failed} {capacity : Capacity} {inputs : List Input}
    (genesis : RawLocalOpening.Source deployment profile raw) (keys : RawLocalOpening.KeySource)
    (references : RawLocalOpening.ReferenceHost) (physical : references.live 9 world)
    (route : ∀ initial, LocalHeader.GenesisSource profile raw initial →
      Route (LocalSource.Allowed deployment) initial (inputs.map LocalSource.candidate) final)
    (host : ∀ (providers : Providers) (initial : State) (s : WorkerReplay.World)
      (opened : RawLocalOpening.Opened references keys deployment profile raw providers initial s),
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
        ∀ e ∈ fresh, Observed WorkerLocalExecution.interpretations providers e) := by
  obtain ⟨providers,initial,s,opened,capability⟩ :=
    RawLocalOpening.startLocal_complete genesis keys references physical
  let c : Controller := ⟨⟨initial,[]⟩,0⟩
  let selected := LocalSource.StartupSelection.ofCapability capability.toCapability
  obtain ⟨live,services,ready,space,storage⟩ := host providers initial s capability
  have run := checked_prefix (c := c) selected services capability.invariant (route initial capability.genesis)
    ready issuances space storage
  apply bind_at opened
  apply run.bind
  rintro out _ ⟨ok,count,state,_,invariant,_,_,fresh,suffix,originals,seen⟩
  have empty : SourceSpine (LocalSource.Allowed deployment) initial ⟨initial,[]⟩ := ⟨.here,by simp⟩
  have spine := empty.extend suffix (fun e mem => (seen e mem).1)
  have observed : ∀ e ∈ fresh, Observed WorkerLocalExecution.interpretations providers e := fun e mem => (seen e mem).2
  have stored : ∀ e ∈ out.published.active.records,
      LocalProofObserved WorkerLocalExecution.interpretations LocalDecision.check .fullLocal providers.localSapling e := by
    have records : out.published.active.records = fresh.reverse := by
      simpa only [c,List.append_nil] using records_of_suffix suffix
    intro e mem
    exact (observed e (List.mem_reverse.mp (records ▸ mem))).1
  exact At.pure ⟨providers,out,initial,fresh,rfl,capability.genesis,capability.derived,ok,count,state,invariant,
    derived_of_suffix suffix capability.derived (fun e mem => (observed e mem).1),spine,
    spine.work capability.work stored,suffix,originals,observed⟩

end Zcash.Runtime.Historical.BranchProbe.LocalHistory
