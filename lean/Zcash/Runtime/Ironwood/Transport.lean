import Zcash.Validation.Historical.Ironwood.Replay
import Lean.Data.Json

/-! The JSON association belongs to the worker, not to the public statement. -/
namespace Zcash.Runtime.Ironwood

open Lean Zcash.Validation.Historical.Ironwood.Replay

deriving instance FromJson for Effect, Source, Boundary

structure Comparison where
  name : String
  source : Source
  boundary : Boundary
  deriving FromJson

/-- Stable wire tags, independent of declaration names and pretty printing. -/
def verdict : Result → String
  | .unsupported => "unsupported"
  | .inputMismatch => "inputMismatch"
  | .keyMismatch => "keyMismatch"
  | .formalReject => "formalReject"
  | .formalAccept => "formalAccept"

end Zcash.Runtime.Ironwood
