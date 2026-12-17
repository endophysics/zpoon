module

public import Zcash.Commitments.TransactionMerkle.Exec
public import Zcash.Primitives.Sha256.Batch.Exec

@[expose] public section

namespace Zcash.Commitments.TransactionMerkle

open Zcash.Primitives.Sha256
open Zcash.Types (Hash32)

inductive BatchError where
  | sha (error : Batch.Error)
  | levelLimit
  deriving DecidableEq, Repr

/-- The caller sees only individual SHA requests. Lean chooses the pair
preimages, calls both stages and observes mutation on the real unpadded nodes.
Fuel exhaustion refuses the operation rather than manufacturing a root. -/
def reduceBatchesM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (job : Nat) : Nat → Nat → Bool → List Hash32 → m (Except BatchError Result)
  | _, _, mutated, [] => pure (.ok ⟨0, mutated⟩)
  | _, _, mutated, [root] => pure (.ok ⟨root, mutated⟩)
  | 0, _, _, _ :: _ :: _ => pure (.error .levelLimit)
  | fuel + 1, level, mutated, nodes@(_ :: _ :: _) => do
      match ← Batch.runDoubleM exchange job (.merkle level) (parentInputs nodes) with
      | .error error => pure (.error (.sha error))
      | .ok next => reduceBatchesM exchange job fuel (level + 1) (mutated || mutationAt nodes) next

/-- Start with a sufficient fuel bound. Logical SHA requests are identical in
this specialization and in the effectful transport interpretation. -/
def reduceBatches (exchange : List Batch.Request → List Batch.Reply)
    (job : Nat) (nodes : List Hash32) : Except BatchError Result :=
  reduceBatchesM (m := Id) exchange job nodes.length 0 false nodes

end Zcash.Commitments.TransactionMerkle
