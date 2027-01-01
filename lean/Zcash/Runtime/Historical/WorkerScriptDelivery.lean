module

public import Zcash.Runtime.Historical.WorkerAuthorization
public import Zcash.Runtime.Historical.WorkerScriptReplay
import all Zcash.Runtime.Historical.WorkerScriptReplay
import all Zcash.Runtime.Historical.WorkerAuthorization

@[expose] public section

namespace Zcash.Runtime.Historical.BranchProbe.WorkerScriptDelivery

open WorkerAuthorization WorkerCompletion WorkerReplay
open Zcash.Runtime.Historical.WorkerScriptCapture Zcash.Runtime.Historical.WorkerScriptVM
open Zcash.Runtime.Historical.WorkerScriptReplay (Indexed SameScriptRows)
open Zcash.Validation.Historical Zcash.Primitives Zcash.Primitives.Historical

/-- Concrete capture starts at cursor zero, and this one finisher stage
moves it to the end of the exact signed transcript. Added local-state rows
are covered only when they leave the checked Script projection unchanged. -/
theorem script_turn {hash : Blake2b256.Interpretation}
    (inventory : ReceiptInventory (VMFact sha raw projection prepared prim job profile localSha)
      projection prepared false original receipts replies hashes)
    (clean : ∀ r ∈ original, r.scriptExecution = none)
    (sites : WorkerScriptReplay.ScriptSites projection original)
    (legal : WorkerScriptReplay.SuccessfulDrives (VMFact sha raw projection prepared prim job profile localSha) original)
    (cells : HistoricalCaptureCells live) (capture : ScriptTrace.Capture)
    (rowEq : capture.receipts = receipts) (replyEq : capture.replies = replies)
    (concrete : capture.concrete = true) (sameRows : SameScriptRows capture.receipts scopeRows)
    (hashEq : hash = Blake2b256.Model.hash)
    (fallback : List Blake2b256.Batch.Request → Transport (List Blake2b256.Batch.Reply)) :
    PositiveAt (Indexed cells capture 0) (Indexed cells capture capture.replies.size)
      (ScriptExecution.checkM (capture.exchange fallback) job projection prepared scopeRows)
      (ScriptExecution.checkM (m := Id) (Blake2b256.Batch.ideal hash) job projection prepared scopeRows) := by
  intro result s accepted entry
  exact accepted ▸ WorkerScriptReplay.replay inventory clean sites legal cells capture rowEq replyEq concrete
    sameRows hashEq fallback entry

/-- The inspection bind consumes the same cells after the independent
finite-stage finisher, including when its authorizer locally wove tree rows. -/
theorem inspect_turn {p fallback capture rounds noteJob rows}
    (cells : HistoricalCaptureCells live) (result : MixedBlockValidation.Accepted) (s : WorkerReplay.World)
    (entry : Indexed cells capture capture.replies.size s) :
    WorkerPreparation.TransportAt ((callsFor p fallback capture rounds noteJob rows).inspect (.ok result)) () s live :=
  WorkerScriptReplay.inspectAccepted cells entry

end Zcash.Runtime.Historical.BranchProbe.WorkerScriptDelivery
