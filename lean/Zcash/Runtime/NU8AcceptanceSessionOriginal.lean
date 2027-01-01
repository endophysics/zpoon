import Zcash.Runtime.NU8AcceptanceSessionLocal
import Zcash.Runtime.NU8AcceptanceSessionCharges
import Zcash.Runtime.NU8SourceOpening
import Zcash.Runtime.NU8SourceSupplyConcrete
import Zcash.Experimental.NU8.Acceptance.LateActionFormal

namespace Zcash.Runtime.NU8AcceptanceSession

open Zcash.Experimental.NU8 Acceptance NU8Acceptance Resources.RouteCapacity
open Zcash.Primitives Zcash.Validation.Historical Zcash.Runtime.Historical
open Zcash.Runtime.NU8Capacity (At)
open Zcash.Runtime.NU8Capacity.SourceHistorical (OriginalPrefix)
open Zcash.Runtime.NU8SourceSupply (ActionRules)
open Zcash.Runtime.NU8SourceOpening (LocalOpening PrefixHost)
open Zcash.Runtime.NU8SourceOperating (ConcreteMeanings)

/-- Pin late-negative facts to the deployed proof relation, actual local
    Sapling keys and the reached executable's PQ identity. -/
def deployedLateAuthority (keys : SaplingGroth16.Keys) (build : Authorization.PQ.Build) : LateAuthority :=
  ⟨build,keys,Ironwood.LocalDecision.check,fun b => b.Accepted Primitives.Ironwood.postNu63,
    LocalActionCheck.deployedDecision⟩

theorem deployedLateAuthority.interprets (keys : SaplingGroth16.Keys) (build : Authorization.PQ.Build)
    (residual : Meaning) :
    (deployedLateAuthority keys build).Interprets (NU8SourceSupply.concreteMeaning keys residual) :=
  ⟨rfl,rfl,⟨residual.shielded,rfl⟩⟩

theorem deployedLateAuthority.selected {p : Providers}
    (profile : NU8SourceSupply.LocalProfile p Ironwood.LocalDecision.check) :
    (deployedLateAuthority profile.keys p.scripts.pq.identity).Selected p Ironwood.LocalDecision.check :=
  ⟨profile.keys_eq,rfl,rfl⟩

/-- The selected ordinary worker from original genesis and historical advance
    lines, followed by any finite supported acceptance stream. Historical
    startup and modern authorization supplies are both derived, and no
    accepted edge, publication response, or loop return is a premise. -/
theorem runWorker_original_complete {startup profileBytes genesis live paths m lines
    headerCommand deadline limits oldLimit frames s workers frameBytes spendBatch legacy sdk}
    (opening : LocalOpening startup sdk profileBytes genesis legacy none live)
    (concrete : ConcreteMeanings m)
    (source : ∀ setup, (opening.worker workers frameBytes spendBatch).Established setup →
      OriginalPrefix setup lines sdk opening.keys.sapling opening.keys.phgr opening.keys.groth16)
    (history : PrefixHost opening (opening.originalSource concrete source) paths)
    (effects : LocalOpeningHost (opening.worker workers frameBytes spendBatch) spendBatch)
    (provisioned : Vector) (script : Script)
    (deterministic : Retained.Controller → Prop)
    (operating : LocalRuntime (opening.worker workers frameBytes spendBatch) paths m lines
      headerCommand deadline limits oldLimit provisioned frames
      (ActionRules.concrete m)
      (fun p => some (deployedLateAuthority opening.keys.sapling p.scripts.pq.identity)) script deterministic)
    (initial : live s) :
    At (NU8Acceptance.runWorker (localWorkerOptions startup Ironwood.LocalDecision.check workers frameBytes spendBatch legacy)
      paths id .historical headerCommand deadline limits oldLimit) s
      (WorkerSession (opening.worker workers frameBytes spendBatch) m lines paths headerCommand deadline limits oldLimit frames
        (fun cfg => expected m cfg.providers.scripts.pq.identity
          (some (deployedLateAuthority opening.keys.sapling cfg.providers.scripts.pq.identity)) script)) :=
  runWorker_local_complete (opening.worker workers frameBytes spendBatch) (history.prefix concrete) effects.effects
    (ActionRules.concrete m) provisioned
    (fun p => some (deployedLateAuthority opening.keys.sapling p.scripts.pq.identity)) script deterministic operating initial

end Zcash.Runtime.NU8AcceptanceSession
