import Zcash.Block.Supported.Identity.Exec
import Zcash.Commitments.TransactionMerkle.Batches

namespace Zcash.Block.Supported.Identity

open Zcash.Encoding.Fields (Cursor)
open Zcash.Primitives.Sha256

inductive BatchFailure where
  | wire (error : Supported.Error)
  | transactions (error : Batch.Error)
  | merkle (error : Commitments.TransactionMerkle.BatchError)
  deriving Repr, DecidableEq

/-- The runtime and pure batch interpretations share this exact framing and
staged derivation. No native projection or comparison result is an input. -/
def decodeBatchesM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (job : Nat) (cursor : Cursor) : m (Except BatchFailure (Result × Supported.View)) := do
  match Supported.decodeExact cursor with
  | .error error => pure (.error (.wire error))
  | .ok view =>
    match ← Batch.runDoubleM exchange job .transactions (preimages view) with
    | .error error => pure (.error (.transactions error))
    | .ok ids =>
      match ← Commitments.TransactionMerkle.reduceBatchesM exchange job ids.length 0 false ids with
      | .error error => pure (.error (.merkle error))
      | .ok tree => pure (.ok (summarize view.header.merkleRoot ids tree, view))

end Zcash.Block.Supported.Identity
