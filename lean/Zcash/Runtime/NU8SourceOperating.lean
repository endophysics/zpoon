module

public import Zcash.Runtime.NU8SourceOperatingWorker
import Zcash.Experimental.NU8.Acceptance.CanonicalState
import all Zcash.Runtime.NU8WorkerCapacity
import all Zcash.Runtime.NU8Selection

@[expose] public section

namespace Zcash.Runtime.NU8SourceOperating
open Lean Zcash.Experimental.NU8 Acceptance NU8Capacity NU8AttemptCapacity NU8SourceSupply
open Resources.RouteCapacity
open Zcash.Chain.Historical

/-- The wrapper allocates its own observations. Resource coverage and mode
services attach to that invocation, not to a newly initialized provider.
All logical worker demand comes from the source, actual parent and reached
round, with the extra reserve tied to the selected mode. -/
structure ObservedWork (m : Meaning) (p : NU8Acceptance.Providers) (check : LocalActionCheck.Checker)
    (deterministic : Prop) {live : World → Prop} (refs : References live)
    (parent : State) (generation : Nat) (raw : Branch.Input) (i : SourceHistory.Input)
    (session : Nat) (s : World) : Prop where
  sessionWidth : session < 2 ^ 64
  pedersenProfile : Profile p (scope parent generation raw)
  mode : ∀ trees mmr plan original r,
    SourceHistory.Canonical m parent generation raw i trees mmr →
    NU8SelectedEvidence.Realization m p.localSapling (some check) plan →
    NU8SelectedEvidence.Selected m p.localSapling (some check) session (scope parent generation raw)
      (i.fill trees mmr) plan p.scripts.pq.identity original r →
    ∀ cell trace world, ObservedCells s cell trace world → live world →
    ∃ job host extra,
      Covers host (serial (workerBaseNeed m parent generation raw i p (some check) session job plan r) extra) ∧
      WorkerMode deterministic refs p check m (scope parent generation raw) i.block
        (i.fill trees mmr) world session job plan r extra

/-- An independent sink may refuse even when the selected worker could
succeed. This contract adds only the reached mandatory append to `ObservedWork`. -/
structure ObservedServices (m : Meaning) (p : NU8Acceptance.Providers) (check : LocalActionCheck.Checker)
    (deterministic : Prop) {live : World → Prop} (refs : References live)
    (parent : State) (generation : Nat) (raw : Branch.Input) (i : SourceHistory.Input)
    (session : Nat) (attempts : Report.Attempts) (execution : Option Historical.ExecutionConfig) (s : World) : Prop
    extends ObservedWork m p check deterministic refs parent generation raw i session s where
  spool : ∀ row t,
    ObservedAt p (some check) session (scope parent generation raw) s row t execution → live t →
    At (attempts.record row) t (fun accepted u => accepted = true ∧ live u)

/-- The real acceptance worker (including the wrapper's mandatory attempt
report) reaches the prescribed original-source successor. Enabled modes use
the actual recorded owner; no condition excludes a probabilistic bad event
for this valid-input direction. -/
theorem observed_complete {m p check action parent generation raw i session attempts execution live s deterministic}
    (profile : LocalProfile p check)
    (source : SourceCandidate m profile action parent generation raw i)
    (effects : Effects p live)
    (services : ObservedServices m p check deterministic effects.refs parent generation raw i session attempts execution s)
    (initial : live s) :
    ∃ trees mmr, SourceHistory.Canonical m parent generation raw i trees mmr ∧
      At (observedWorker p (some check) session attempts execution (scope parent generation raw)) s
        (fun result next => live next ∧ ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after parent ∧
          Source m (scope parent generation raw) out.after ∧
          (deterministic → out.assurance.entries = []) ∧ OwnerUse p out) := by
  obtain ⟨trees,mmr,plan,original,r,canon,realization,selected⟩ := source.selected session
  refine ⟨trees,mmr,canon,observedCheck_records effects.refs ?_ services.spool initial⟩
  intro cell trace world cells alive output
  obtain ⟨job,host,extra,cover,mode⟩ := services.mode trees mmr plan original r canon realization selected
    cell trace world cells alive
  exact mode.complete profile source.domain source.allowed selected services.sessionWidth services.pedersenProfile
    effects cover output alive

namespace Selection
open Zcash.Experimental.NU8.Selection Zcash.Runtime.NU8Capacity.Selection

/-- These are the per-occurrence capacities of the recorded selector. The
worker component is computed from this candidate and parent. The spool
component uses the acknowledged cut and measured mandatory row. -/
structure RecordedServices {live : World → Prop} (refs : References live) (e : Endpoint)
    (check : LocalActionCheck.Checker) (m : Meaning) (deterministic : Prop) (limit diskBytes : Nat)
    (c : Controller) (x : Request) (s : World) (i : SourceHistory.Input) (price : Vector) : Prop where
  selected : e.action = some check
  sessionWidth : c.session < 2 ^ 64
  pedersenProfile : Profile e.providers (modernScope c x)
  worker : ∀ trees mmr plan original r,
    SourceHistory.Canonical m c.active.image.phase.view c.generation x.block.source i trees mmr →
    NU8SelectedEvidence.Realization m e.providers.localSapling (some check) plan →
    NU8SelectedEvidence.Selected m e.providers.localSapling (some check) c.session (modernScope c x)
      (i.fill trees mmr) plan e.providers.scripts.pq.identity original r →
    ∃ job cut width extra,
      price = serial (workerBaseNeed m c.active.image.phase.view c.generation x.block.source i
        e.providers (some check) c.session job plan r) (serial (spoolRowNeed cut width) extra) ∧
      SpoolSupply live e.attempts
        (modernPreparation e.historical e.providers (some check) e.memo limit c.session (modernScope c x))
        s cut width diskBytes ∧
      SelectedServices deterministic refs e.providers (some check) m (modernScope c x) i.block
        (i.fill trees mmr) s c.session job plan r extra

/-- A reached candidate supplies the source-selected endpoint with its actual
parent coordinates, an original-source successor and the derived demand.
No replay, validation or return equation is an input. -/
theorem edgeSupply {m e check deterministic live limit diskBytes c x s i price recipes action}
    {refs : References live}
    (profile : LocalProfile e.providers check)
    (source : SourceCandidate m profile action c.active.image.phase.view c.generation x.block.source i)
    (ranked : recipes x.rank = .modern (coordinates i))
    (services : RecordedServices refs e check m deterministic limit diskBytes c x s i price) :
    ∃ trees mmr, SourceHistory.Canonical m c.active.image.phase.view c.generation x.block.source i trees mmr ∧
      EdgeSupply recipes e limit m deterministic refs diskBytes c x s price
        (fun child => child = (i.fill trees mmr).after c.active.image.phase.view ∧ Source m (modernScope c x) child) := by
  obtain ⟨trees,mmr,plan,original,r,canonical,realization,selected⟩ := source.selected c.session
  refine ⟨trees,mmr,canonical,?_⟩
  refine ⟨i,ranked,source.domain,source.allowed,?_⟩
  intro ts hist jobs original' canon admitted
  have owners := source.shielded ts hist jobs original' canon admitted
  refine ⟨services.selected.symm ▸ owners.realization,?_⟩
  intro r' checked
  have chosen : NU8SelectedEvidence.Selected m e.providers.localSapling (some check) c.session (modernScope c x)
      (i.fill ts hist) jobs e.providers.scripts.pq.identity original' r' := services.selected ▸ checked
  obtain ⟨job,cut,width,extra,priced,spool,supply⟩ :=
    services.worker ts hist jobs original' r' canon owners.realization chosen
  refine ⟨job,cut,width,extra,services.pedersenProfile,services.sessionWidth,?_,?_,?_,?_,?_⟩
  · rwa [services.selected]
  · have same := selected.admitted.prescription_unique admitted source.domain.faithful source.domain.initialS
      source.domain.initialM source.allowed.time
    change (i.fill trees mmr).after c.active.image.phase.view = (i.fill ts hist).after c.active.image.phase.view at same
    rw [same]
  · rwa [services.selected]
  · intro supervisor selected
    rw [profile.supervision] at selected
    cases selected
  · rwa [services.selected]

/-- The selected recorded validator returns the same source transition that
the retained itinerary will consume. This is the actual scoped worker and
mandatory spool append, not a pure surrogate. -/
theorem recorded_complete {m e check deterministic live limit c x s i price action host} {recipes : SourcePlan}
    (profile : LocalProfile e.providers check)
    (source : SourceCandidate m profile action c.active.image.phase.view c.generation x.block.source i)
    (ranked : recipes x.rank = .modern (coordinates i))
    (effects : Effects e.providers live)
    (services : RecordedServices effects.refs e check m deterministic limit (host .attemptSpoolBytes) c x s i price)
    (initial : live s) (room : c.generation < limit) (cover : Covers host price) :
    ∃ trees mmr,
      SourceHistory.Canonical m c.active.image.phase.view c.generation x.block.source i trees mmr ∧
      At ((e.validators limit).modern c.session (modernScope c x)) s (fun result next => live next ∧
        ∃ out, result = .ok out ∧ out.after = (i.fill trees mmr).after c.active.image.phase.view ∧
          Source m (modernScope c x) out.after ∧
          SourceStep m (recipes x.rank) c.active.image.phase c.generation x.block.source (.modern out.after) ∧
          (deterministic → out.assurance.entries = [])) := by
  obtain ⟨trees,mmr,canon,edge⟩ := edgeSupply profile source ranked services
  have mode : ActionMode e.providers e.action := services.selected.symm ▸ profile.actionMode
  refine ⟨trees,mmr,canon,?_⟩
  have checked := delivered_modern profile.ready profile.noConflict mode effects c x s price _ edge initial room cover
  exact checked.weaken fun _ _ ⟨alive,out,result,⟨child,source⟩,step,assurance⟩ =>
    ⟨alive,out,result,child,source,step,assurance⟩

end Selection
end Zcash.Runtime.NU8SourceOperating
