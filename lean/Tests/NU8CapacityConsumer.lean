module

public import Zcash.Runtime.NU8WorkerCapacity
import all Init.System.IO
import all Init.System.ST

@[expose] public section

namespace Tests.NU8CapacityConsumer
open Zcash.Experimental.NU8 Acceptance Resources.RouteCapacity
open Zcash.Runtime.NU8Capacity

/-- Use the selected amount of each resource, without a separate assumption
that the emitted frames or retained records fit. A larger declared amount
is not necessary for the derived mixed demand. -/
theorem exact_transport {plan rows r input report}
    (layout : (MixedShielded.jobs plan).mapM (Zcash.Runtime.NU8ResourceTransport.project plan.prepared) = .ok rows)
    (abi : Zcash.Runtime.NU8ResourceTransport.NativeDomain rows) :
    let host := (Transport.wire input report rows r).vector
    Zcash.Runtime.NU8ResourceTransport.Delivered (Transport.capacity host) plan r :=
  Transport.delivery layout abi (Covers.refl _)

/-- Distinguish the ordered evidence path from the additional speculative
packets: both retention extents can be covered in one actual host budget. -/
theorem parallel_retention {pool limits exe plan packet rows host ordinary}
    (reached : Zcash.Runtime.NU8ParallelWireIO.Entered pool limits exe plan packet rows)
    (cover : Covers host (serial ordinary (Transport.parallelRetention limits plan))) :
    (Zcash.Runtime.NU8ParallelResults.measure rows).output ≤ host .recordBytes :=
  Transport.parallel_retained_bound reached (cover.trans (right ordinary _))

/-- No out-of-range owner can reach the native Action exchange through the
tree planner's request guard, even when compression input geometry is valid. -/
theorem oversized_action_job (ctx : Zcash.Validation.Historical.NoteTreeStaged.Context)
    (round : Nat) (call : Zcash.Validation.Historical.NoteTreeStaged.CompressionCall) :
    Zcash.Validation.Historical.NoteTreeStaged.checkRequest {ctx with job := 2 ^ 64} round call =
      .error .requestLimit := by
  simp [Zcash.Validation.Historical.NoteTreeStaged.checkRequest]

/-- In particular, a quiet block with no mixed proof rows still requests
native Equihash. Its actual worker budget cannot be the zero vector. -/
theorem empty_mixed_native_header {m s g raw i session job plan r} {p : Zcash.Runtime.NU8Acceptance.Providers}
    (native : p.headerMode ≠ .lean) :
    ¬ Covers zero (workerNeed m s g raw i p session job plan r []) := by
  intro host
  have reached := native_worker_positive (m := m) (s := s) (g := g) (raw := raw) (i := i)
    (session := session) (job := job) (plan := plan) (r := r) (rows := []) native
  exact Nat.not_lt_of_ge (host .requestBytes) reached

/-- Count UTF-8 bytes together with the LF, rather than String.length. -/
example : (commandNeed ["π","é文"] .inputWireBytes, commandNeed ["π","é文"] .inputFrameBytes) = (9,6) := rfl

/-- The modeled retained kernel stops at the interrupted block; the next
candidate cannot become active and the failed generation cannot be reused.
No provider success is fabricated to model a partial-record interruption. -/
theorem interrupted {c : Acceptance.Retained.Controller} (first next : Acceptance.Retained.Input) (s : World) :
    Acceptance.Retained.switchM (m := IO) (fun _ => pure (.error (.operational "partial response"))) c [] [first,next] s =
      .ok ⟨{c with generation := c.generation + 1},some (.operational "partial response"),0⟩ s := by
  apply Zcash.Runtime.NU8Capacity.Retained.switch_stopped
    (base := c.active) (stop := ⟨.operational "partial response",0,c.generation⟩) rfl
  exact .here (by rfl)

/-- A frame may be the largest attempted item despite not being retained;
the peak is not confused with either the accepted prefix or total bytes. -/
example : (Extent.ofSizes [109,8199]).bytes = 8308 ∧
    (Extent.ofSizes [109,8199,704]).peakBytes = 8199 ∧
    (Extent.ofSizes [109,8199]).entries = 2 := by decide

/-- A serial provider needs room for its largest record, not a joined
request blob, while the spool still reserves cumulatively. -/
example :
    let wire (r : Extent) : Wire := ⟨⟨0,0,0⟩,r,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
    let plan := schedule [(wire (Extent.ofSizes [17000])).vector,(wire (Extent.ofSizes [9000])).vector]
    plan .requestBytes = 26000 ∧ plan .peakRequestBytes = 17000 := by decide

end Tests.NU8CapacityConsumer
