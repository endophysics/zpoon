module

public import Zcash.Block.Supported.Exec
public import Zcash.Transaction.Identity.PreV5.Exec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec
public import Zcash.Validation.Historical.V5ComputedProjectionExec
public import Zcash.Validation.Historical.V6ComputedProjectionExec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockProjection

open Zcash.Encoding.Fields (Cursor)

inductive Error where
  | wire (error : Zcash.Block.Supported.Error)
  | outputOrdinalRange (index : Nat)
  | v5Admission (index : Nat) (error : Zcash.Validation.Historical.V5ComputedProjection.Error)
  | v6Admission (index : Nat) (error : Zcash.Validation.Historical.V6Projection.GuardError)
  deriving DecidableEq, Repr

/-- Preflight one selected transaction without evaluating either SHA-256 or
BLAKE2b. The retained constructor witnesses are subsequently the only inputs
to projection. -/
def planTransaction (index : Nat) (view : Zcash.Transaction.Supported.View) :
    Except Error PlannedTransaction :=
  match view with
  | .v5 body =>
      match Zcash.Validation.Historical.V5ComputedProjection.checkAdmission
          (Zcash.Validation.Historical.V5Projection.fields body) with
      | .ok admission => pure (.v5 body admission.down)
      | .error error => throw (.v5Admission index error)
  | .v6 body =>
      match Zcash.Validation.Historical.V6Projection.checkAdmission
          (Zcash.Validation.Historical.V6Projection.fields body) with
      | .ok admission => pure (.v6 body admission.down)
      | .error error => throw (.v6Admission index error)
  | _ =>
      if domain : Zcash.Transaction.Identity.PreV5.IdentityDomain view then
        if bounded : view.outputs.length ≤ UInt32.size then
          pure (.preV5 view domain bounded)
        else
          throw (.outputOrdinalRange index)
      else
        throw (.outputOrdinalRange index)

/-- Complete preflight is performed before any block or transaction digest is
constructed. The accumulator-free recursion preserves source order. -/
def planTransactions : Nat → List Zcash.Transaction.Supported.View →
    Except Error (List PlannedTransaction)
  | _, [] => pure []
  | index, view :: views => do
      let planned ← planTransaction index view
      let rest ← planTransactions (index + 1) views
      pure (planned :: rest)

def planFromView (view : Zcash.Block.Supported.View) : Except Error Plan := do
  let transactions ← planTransactions 0 view.transactions
  pure { view, transactions }

/-- Decode the bounded block exactly once, then check all plan guards before
handing a view to any digest construction. -/
def planExact (cursor : Cursor) : Except Error Plan := do
  let view ← Zcash.Block.Supported.decodeExact cursor |>.mapError .wire
  planFromView view

def projectTransaction (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (index : Nat) :
    PlannedTransaction → Zcash.Validation.Historical.Transaction
  | .preV5 view domain bounded =>
      Zcash.Validation.Historical.SupportedProjection.fields
        (Zcash.Transaction.Identity.PreV5.identify sha)
        (Zcash.Validation.Historical.SupportedBlockProjection.restrictedCursor view)
        view domain bounded
  | .v5 view admission =>
      Zcash.Validation.Historical.V5ComputedProjection.computed blake index view admission
  | .v6 view admission =>
      Zcash.Validation.Historical.V6ComputedProjection.computed blake view admission

/-- All digest evaluation is reached only through a complete successful plan. -/
def projectTransactions (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) : Nat →
    List PlannedTransaction → List Zcash.Validation.Historical.Transaction
  | _, [] => []
  | index, planned :: plans =>
      projectTransaction sha blake index planned :: projectTransactions sha blake (index + 1) plans

/-- Project one fully preflighted plan, retaining raw fingerprint, full-header
identity, and all ordered format-specific transaction roles. -/
def Plan.project (plan : Plan) (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) : Projection :=
  plan.assemble
    (fingerprintValue (sha
      (Zcash.Validation.Historical.BlockProjection.originalBlockBytes plan.view)))
    (headerIdentity sha
      (Zcash.Validation.Historical.BlockProjection.originalHeaderBytes plan.view.header))
    (projectTransactions sha blake 0 plan.transactions)

/-- Exact mixed projection is definitionally a successful all-occurrence plan
followed by the deterministic projection of that same plan. -/
def decodeExact (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (cursor : Cursor) :
    Except Error Projection :=
  planExact cursor |>.map (fun plan => plan.project sha blake)

end Zcash.Validation.Historical.MixedBlockProjection
