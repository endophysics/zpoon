module
import all Zcash.Validation.Historical.MixedBlockValidationExec

public import Zcash.Validation.Historical.SaplingGroth16.Local

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives Zcash.Primitives.Historical
open Zcash.Commitments.History (HashCall)
open Blake2b256.Batch (Reply Request)
open MixedBlockValidation (Accepted SproutReady)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

inductive LocalFinishError where
  | authorization (error : LocalError)
  | validation (error : MixedBlockValidation.Error)

/-- The locally checked inventory belongs to exactly the original scope of
this completed candidate, not a projection rebuilt after publication. -/
structure LocalAccepted (keys : Keys) where
  result : Accepted
  authorization : LocalChecked keys result.checked.scope

private def sproutGuard (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope)) :
    Except MixedBlockValidation.Error Unit :=
  if sprout.isSome then MixedBlockValidation.checkSproutRefusalFor .localOnly scope receipts else .ok ()

private def attach {scope : MixedBlockValidation.Prepared} {keys : Keys} (inventory : LocalChecked keys scope)
    (finished : Except MixedBlockValidation.Error (MixedBlockValidation.BoundAccepted scope)) :
    Except LocalFinishError (LocalAccepted keys) :=
  match finished with
  | .error e => .error (.validation e)
  | .ok bound => .ok ⟨bound.val, bound.property.symm ▸ inventory⟩

/-- Check the original Sapling inventory before the shared completion, then
return it only with the candidate completed on that very same scope. -/
@[no_expose]
def finishLocal (keys : Keys) (blake : Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope) := none) : Except LocalFinishError (LocalAccepted keys) := do
  let inventory ← (checkLocal keys scope).mapError .authorization
  let _ ← (sproutGuard scope receipts sprout).mapError .validation
  attach inventory (MixedBlockValidation.finishBound .localOnly blake sinsemilla pedersen scope receipts sprout)

/-- No native Sapling proof/signature exchange is consumed. The Pedersen,
other note-tree, recovery and history work retains its ordinary boundary. -/
@[no_expose]
def finishLocalM [Monad m] (keys : Keys) (exchange : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (notes : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope) := none) : m (Except LocalFinishError (LocalAccepted keys)) :=
  match checkLocal keys scope with
  | .error e => pure (.error (.authorization e))
  | .ok inventory =>
    match sproutGuard scope receipts sprout with
    | .error e => pure (.error (.validation e))
    | .ok () => attach inventory <$> MixedBlockValidation.finishBoundM .localOnly exchange history notes sapling
        job noteJob scope receipts sprout

/-- Start from original block bytes and their retained parent. The residual
provider receives the original preparation; its ordered job inventory is
`Prepared.residualSaplingJobs`, not a replacement preparation. -/
@[no_expose]
def validateExactLocal (keys : Keys) (sha : Sha256.Interpretation) (blake : Blake2b256.Interpretation)
    (sinsemilla : Sinsemilla) (pedersen : Pedersen) (state : State)
    (cursor : Zcash.Encoding.Fields.Cursor) (receivedAt : Nat)
    (receipts : Zcash.Validation.Historical.Prepared → List Receipt) :
    Except LocalFinishError (LocalAccepted keys) := do
  let scope ← (MixedBlockValidation.prepare sha blake state cursor receivedAt).mapError .validation
  finishLocal keys blake sinsemilla pedersen scope (receipts scope.prepared)

end Zcash.Validation.Historical.SaplingGroth16
