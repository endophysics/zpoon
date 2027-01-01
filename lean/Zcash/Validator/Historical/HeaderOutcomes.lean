import Zcash.Runtime.Historical.LocalHeaderRefusal
import Zcash.Validator.Historical.Outcomes

namespace Zcash.Validator.Historical.Proofs

open Zcash.Chain.Historical Zcash.Chain.Historical.Branch
open Zcash.Runtime.Historical Zcash.Runtime.Historical.BranchProbe
open BranchProbe.LocalSource (HeaderPrefix SupportedDeployment headerVersionCause headerClockCause headerParentCause)
open WorkerReplay

/-- A wire-representable version-3 header with the selected parent is a
consensus rejection, before timestamp, target or proof-of-work checks. -/
example {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (deployment : SupportedDeployment sdk path.state era)
    (reached : HeaderPrefix path.state x.source era commitments)
    (parent : commitments.projection.block.parentHash = path.state.tip)
    (version : commitments.projection.block.version = 3)
    (host : RefusalHost memory s h i x path headerVersionCause)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.rejected headerVersionCause) ∧ LiveAt memory sdk root h j t ∧
      RefusedAt i j x 1 headerVersionCause) :=
  validate_reached_header current received ⟨era,commitments,deployment,reached,.version3 parent version⟩ host finalize

/-- The reached receipt-time guard defers the exact original block and does
not assert consensus invalidity. A later receipt can retry the same bytes. -/
example {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (deployment : SupportedDeployment sdk path.state era)
    (reached : HeaderPrefix path.state x.source era commitments)
    (clock : BranchProbe.LocalSource.DeferredClock path.state x.source commitments.projection.block)
    (host : RefusalHost memory s h i x path headerClockCause)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.deferred .time) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 headerClockCause) :=
  validate_reached_header current received ⟨era,commitments,deployment,reached,.deferred clock⟩ host finalize

/-- A known retained parent supplied to reception can still disagree with
the original header. This is wrong context, not unknown parent or rejection. -/
example {memory sdk root h i s x path era commitments}
    (current : LiveAt memory sdk root h i s) (received : ReceivedAt h i x path)
    (deployment : SupportedDeployment sdk path.state era)
    (reached : HeaderPrefix path.state x.source era commitments)
    (mismatch : commitments.projection.block.parentHash ≠ path.state.tip)
    (host : RefusalHost memory s h i x path headerParentCause)
    (finalize : Finalize memory s h i (checkCommand x)) :
    At (validate h x) s (fun out t => ∃ j,
      out = .error (.selection .wrongContext) ∧ LiveAt memory sdk root h j t ∧ RefusedAt i j x 1 headerParentCause) :=
  validate_reached_header current received ⟨era,commitments,deployment,reached,.wrongParent mismatch⟩ host finalize

end Zcash.Validator.Historical.Proofs
