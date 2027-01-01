import Zcash.Runtime.NU8AcceptanceSessionLocal
import Zcash.Runtime.NU8AcceptanceSessionCharges
import Zcash.Runtime.NU8SourceOpening
import Zcash.Runtime.NU8SourceSupplyConcrete

namespace Zcash.Runtime.NU8AcceptanceSession

open Zcash.Experimental.NU8 Acceptance NU8Acceptance Resources.RouteCapacity
open Zcash.Primitives Zcash.Validation.Historical Zcash.Runtime.Historical
open Zcash.Runtime.NU8Capacity (At)
open Zcash.Runtime.NU8Capacity.SourceHistorical (OriginalPrefix)
open Zcash.Runtime.NU8SourceSupply (ActionRules)
open Zcash.Runtime.NU8SourceOpening (LocalOpening PrefixHost)
open Zcash.Runtime.NU8SourceOperating (ConcreteMeanings)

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
    (provisioned : Vector) (script : Script) (deterministic : Retained.Controller → Prop)
    (operating : LocalRuntime (opening.worker workers frameBytes spendBatch) paths m lines
      headerCommand deadline limits oldLimit provisioned frames
      (ActionRules.concrete m) script deterministic)
    (initial : live s) :
    At (NU8Acceptance.runWorker (localWorkerOptions startup Ironwood.LocalDecision.check workers frameBytes spendBatch legacy)
      paths id .historical headerCommand deadline limits oldLimit) s
      (WorkerSession (opening.worker workers frameBytes spendBatch) m lines paths headerCommand deadline limits oldLimit frames
        (fun cfg => expected m cfg.providers.scripts.pq.identity script)) :=
  runWorker_local_complete (opening.worker workers frameBytes spendBatch) (history.prefix concrete) effects.effects
    (ActionRules.concrete m) provisioned script deterministic operating initial

end Zcash.Runtime.NU8AcceptanceSession
