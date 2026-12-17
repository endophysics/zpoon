module

public import Zcash.Transaction.V5.Exec
public import Zcash.Transaction.AuthorizationCommitment.V5.Exec
public import Zcash.Transaction.Identity.V5.Exec
public import Zcash.Validation.Historical.V5ComputedProjectionSpec

@[expose] public section

namespace Zcash.Validation.Historical.V5ComputedProjection

open Zcash.Encoding.Fields (Cursor)
open Zcash.Transaction
open Zcash.Validation.Historical.V5Projection

inductive AdmissionReason where
  | outputOrdinalRange
  | orchardFlags
  | saplingAnchor
  deriving DecidableEq, Repr

inductive Error where
  | wire (error : V5.Error)
  | dtoAdmission (reason : AdmissionReason)
  | notV5
  deriving DecidableEq, Repr

/-- Decide precisely the field-admission guards retained by the V5 DTO. This
is intentionally separate from signature/proof validation and money policy. -/
def checkAdmission (body : Body) : Except Error (PLift (DTOAdmission body)) :=
  if outputBound : body.outputs.length ≤ UInt32.size then
    match tail : body.orchard.tail with
    | none =>
      match anchor : body.sapling.anchor with
      | none =>
        if empty : body.sapling.spends = [] then
          pure ⟨{
            outputsBounded := outputBound
            orchardFlags := by
              intro candidate present
              simp [tail] at present
            saplingNoAnchorEmpty := by simpa [anchor] using empty }⟩
        else throw (.dtoAdmission .saplingAnchor)
      | some _ =>
        pure ⟨{
          outputsBounded := outputBound
          orchardFlags := by
            intro candidate present
            simp [tail] at present
          saplingNoAnchorEmpty := by simp [anchor] }⟩
    | some present =>
      if flags : present.flags.toNat < 4 then
        match anchor : body.sapling.anchor with
        | none =>
          if empty : body.sapling.spends = [] then
            pure ⟨{
              outputsBounded := outputBound
              orchardFlags := by
                intro candidate found
                have same : present = candidate := by simpa [tail] using found
                simpa [same] using flags
              saplingNoAnchorEmpty := by simpa [anchor] using empty }⟩
          else throw (.dtoAdmission .saplingAnchor)
        | some _ =>
          pure ⟨{
            outputsBounded := outputBound
            orchardFlags := by
              intro candidate found
              have same : present = candidate := by simpa [tail] using found
              simpa [same] using flags
            saplingNoAnchorEmpty := by simp [anchor] }⟩
      else throw (.dtoAdmission .orchardFlags)
  else throw (.dtoAdmission .outputOrdinalRange)

/-- Compute both digest roles directly from one V5 view after only the DTO's
field-admission guards have been established. -/
def computed (hash : Zcash.Primitives.Blake2b256.Interpretation) (index : Nat)
    (view : V5.View) (admission : DTOAdmission (fields view)) : Transaction :=
  assemble (Scope.ofView index view) (fields view) admission
    (Zcash.Transaction.Identity.V5.digest hash view)
    (Zcash.Transaction.AuthorizationCommitment.V5.digest hash view) ⟨rfl, rfl, rfl⟩

def fromView (hash : Zcash.Primitives.Blake2b256.Interpretation) (index : Nat)
    (view : V5.View) : Except Error Transaction := do
  let admission ← checkAdmission (fields view)
  pure (computed hash index view admission.down)

/-- Decode an exact original transaction interval and install the computed
identity and authorization commitment; no externally supplied digest role is
accepted. -/
def decodeExact (hash : Zcash.Primitives.Blake2b256.Interpretation) (index : Nat)
    (cursor : Cursor) : Except Error (Transaction × V5.View) := do
  let view ← V5.decodeExact cursor |>.mapError .wire
  let transaction ← fromView hash index view
  pure (transaction, view)

/-- Compute a DTO for a V5 view selected by its actual position in a decoded
supported block. -/
def computedAt (hash : Zcash.Primitives.Blake2b256.Interpretation)
    (blockView : Zcash.Block.Supported.View) (index : Nat) : Except Error Transaction :=
  match blockView.transactions[index]? with
  | some (.v5 view) => fromView hash index view
  | _ => .error .notV5

end Zcash.Validation.Historical.V5ComputedProjection
