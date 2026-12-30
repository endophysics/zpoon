module

import all Zcash.Validation.Historical.MixedBlockValidationExec
public import Zcash.Validation.Historical.Ironwood.LocalAuthorization
public import Zcash.Validation.Historical.SaplingGroth16.LocalFinish

@[expose] public section

namespace Zcash.Validation.Historical.Ironwood

open Zcash.Primitives Zcash.Primitives.Historical Zcash.Primitives.Ironwood
open Zcash.Commitments.History (HashCall)
open Blake2b256.Batch (Reply Request)
open MixedBlockValidation (Accepted SproutReady)
open Zcash.Pools.Orchard.NoteTree (Sinsemilla)
open Zcash.Pools.Sapling.NoteTree (Pedersen)

inductive FinishError where
  | validation (error : MixedBlockValidation.Error)
  | sapling (error : SaplingGroth16.LocalError)
  | action (error : LocalAuthorization.Error)

abbrev SaplingInventory (scope : MixedBlockValidation.Prepared) :=
  Σ keys : SaplingGroth16.Keys, SaplingGroth16.LocalChecked keys scope

structure Finished (check : Input → LocalAuthorization.Verdict) where
  result : Accepted
  sapling : Option (SaplingInventory result.checked.scope)
  action : Option (LocalAuthorization.Inventory check result.checked.scope)

private def checkSapling (keys : Option SaplingGroth16.Keys) (scope : MixedBlockValidation.Prepared) :
    Except FinishError (Option (SaplingInventory scope)) :=
  match keys with
  | none => .ok none
  | some keys => ((SaplingGroth16.checkLocal keys scope).mapError .sapling).map (fun h => some ⟨keys, h⟩)

private def checkAction (check : Input → LocalAuthorization.Verdict) (mode : ProofMode) (scope : MixedBlockValidation.Prepared) :
    Except FinishError (Option (LocalAuthorization.Inventory check scope)) :=
  match mode with
  | .localOnly => some <$> (LocalAuthorization.run check scope).mapError .action
  | .fullLocal => some <$> (LocalAuthorization.runFor true check scope).mapError .action
  | _ => .ok none

private def sproutGuard (mode : MixedBlockValidation.ReceiptMode) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope)) : Except FinishError Unit :=
  if sprout.isSome then (MixedBlockValidation.checkSproutRefusalFor mode scope receipts).mapError .validation
  else .ok ()

private def complete {scope : MixedBlockValidation.Prepared} {check : Input → LocalAuthorization.Verdict} (mode : ProofMode)
    (sapling : Option (SaplingInventory scope)) (action : Option (LocalAuthorization.Inventory check scope))
    (finished : Except MixedBlockValidation.Error (MixedBlockValidation.BoundAccepted scope)) :
    Except FinishError (Finished check) := do
  let bound ← finished.mapError .validation
  let action ← if mode = .compare then
    some <$> (LocalAuthorization.run check scope).mapError (.action ∘ LocalAuthorization.compareError)
  else pure action
  return ⟨bound.val, bound.property.symm ▸ sapling, bound.property.symm ▸ action⟩

/-- The selected job schedule and both local inventories are fixed before
publication. In comparison the unmodified native path must also succeed. -/
@[no_expose]
def finishLocalProofs (check : Input → LocalAuthorization.Verdict) (mode : ProofMode)
    (keys : Option SaplingGroth16.Keys) (blake : Blake2b256.Interpretation) (sinsemilla : Sinsemilla)
    (pedersen : Pedersen) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope) := none) : Except FinishError (Finished check) := do
  let sapling ← checkSapling keys scope
  let action ← checkAction check mode scope
  let receiptMode := mode.receiptMode keys.isSome
  let _ ← sproutGuard receiptMode scope receipts sprout
  complete mode sapling action (MixedBlockValidation.finishBound receiptMode blake sinsemilla pedersen scope receipts sprout)

@[no_expose]
def finishLocalProofsM [Monad m] (check : Input → LocalAuthorization.Verdict) (mode : ProofMode)
    (keys : Option SaplingGroth16.Keys) (exchange : List Request → m (List Reply))
    (history : HashCall → Request → m (Except HistoryStaged.Error (List Reply)))
    (notes : NoteTreeStaged.Request → m (Except NoteTreeStaged.Error (List NoteTreeStaged.Reply)))
    (sapling : SaplingTreeStaged.Request → m (Except SaplingTreeStaged.Error (List SaplingTreeStaged.Reply)))
    (job noteJob : Nat) (scope : MixedBlockValidation.Prepared) (receipts : List Receipt)
    (sprout : Option (SproutReady scope) := none) : m (Except FinishError (Finished check)) :=
  match checkSapling keys scope, checkAction check mode scope with
  | .error e, _ | _, .error e => pure (.error e)
  | .ok saplingEvidence, .ok action =>
    let receiptMode := mode.receiptMode keys.isSome
    match sproutGuard receiptMode scope receipts sprout with
    | .error e => pure (.error e)
    | .ok () => complete mode saplingEvidence action <$> MixedBlockValidation.finishBoundM receiptMode
        exchange history notes sapling job noteJob scope receipts sprout

end Zcash.Validation.Historical.Ironwood
