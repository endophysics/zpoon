module

public import Zcash.Validation.Historical.SaplingGroth16.Inventory
import all Zcash.Validation.Historical.RedJubjub.Route

@[expose] public section

namespace Zcash.Validation.Historical.SaplingGroth16

open Zcash.Primitives.Historical
open SaplingAuthorization (Occurrence select Plan.batch)

/-- `nativeRefused` does not attribute a combined batch refusal to any
specific proof or signature. Conversely, success of that batch does not
supply an individual proof verdict. -/
inductive ComparisonError (ε : Type) where
  | association
  | localRefused (job : Job) (error : InventoryError ε)
  | disagreement (job : Job) (error : InventoryError ε)
  | nativeRefused (job : Job) (code : NativeCode)
  | batchMismatch (job : Job)
  | validation (error : MixedBlockValidation.Error)

abbrev Compared (valid : ProofValidity) (source : Occurrence) (receipt : Receipt) :=
  {checked : Inventory valid source // receipt.saplingAuthorization = some (checked.signatures.plan.batch source)}

private def compareAssociated {valid : ProofValidity} {ε : Type} (verify : Verify valid ε)
    (source : Occurrence) (receipt : Receipt) : Except (ComparisonError ε) (Compared valid source receipt) := do
  let checked ← (checkInventory verify source).mapError fun error =>
    if receipt.ok then .disagreement source.job error else .localRefused source.job error
  if !receipt.ok then throw (.nativeRefused source.job receipt.code)
  if h : receipt.saplingAuthorization = some (checked.signatures.plan.batch source) then
    return ⟨checked, h⟩
  else throw (.batchMismatch source.job)

/-- For a single occurrence, establish the full job/context match before
performing or attributing a local check. -/
@[no_expose]
def compareBundle {valid : ProofValidity} {ε : Type} (verify : Verify valid ε)
    (source : Occurrence) (receipt : Receipt) : Except (ComparisonError ε) (Compared valid source receipt) :=
  if receipt.job = source.job then compareAssociated verify source receipt else .error .association

private def compareOne {valid : ProofValidity} {ε : Type} (verify : Verify valid ε)
    (projection : MixedBlockProjection.Projection) (job : Job) (receipt : Receipt) :
    Except (ComparisonError ε) (Option (Sigma (Inventory valid))) := do
  match select projection job with
  | none => return none
  | some source => return some ⟨source, (← compareAssociated verify source receipt).val⟩

private def compareList {valid : ProofValidity} {ε : Type} (verify : Verify valid ε)
    (projection : MixedBlockProjection.Projection) : List Job → List Receipt →
    Except (ComparisonError ε) (List (Sigma (Inventory valid)))
  | _, [] => .ok []
  | [], _ :: _ => .error .association
  | job :: jobs, receipt :: receipts => do
    let item ← compareOne verify projection job receipt
    let tail ← compareList verify projection jobs receipts
    return match item with | none => tail | some checked => checked :: tail

/-- Require genuine successful native receipts for the existing completion
contract in addition to the local verdict. First authenticate the entire
receipt prefix, including the complete ordered previous-output contexts;
then check the source selected with the prepared job, not the echoed job.
The ordinary finisher continues to own V4 and all other receipt policy. -/
@[no_expose]
def compareChecked {valid : ProofValidity} {ε : Type} (verify : Verify valid ε)
    (scope : MixedBlockValidation.Prepared) (receipts : List Receipt) :
    Except (ComparisonError ε) (List (Sigma (Inventory valid))) :=
  if RedJubjub.scheduled scope.prepared.jobs receipts then
    compareList verify scope.commitments.projection scope.prepared.jobs receipts
  else .error .association

end Zcash.Validation.Historical.SaplingGroth16
