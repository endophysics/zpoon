module

public import Zcash.Commitments.AuthorizationMerkle.Exec
public import Zcash.Commitments.TransactionMerkle.Exec
public import Zcash.Validation.Historical.MixedBlockProjectionExec
public import Zcash.Validation.Historical.MixedBlockCommitmentsSpec

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockCommitments

open Zcash.Encoding.Fields (Cursor)

inductive Error where
  | projection (error : MixedBlockProjection.Error)
  | empty
  | resource
  | authorization (error : Zcash.Commitments.AuthorizationMerkle.Error)
  deriving DecidableEq, Repr

/-- Reject an empty tree and cap work before running the digest phases. This
is not an era/admission decision. -/
def checkCount (count : Nat) : Except Error Unit :=
  if count = 0 then .error .empty
  else if count > maxPaddedLeaves then .error .resource
  else .ok ()

/-- Reduce trees over this projection's own ordered digest roles. The
historical tail observation is retained, not used as a modern mutation gate. -/
def fromProjection (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation)
    (projection : MixedBlockProjection.Projection) : Except Error Result := do
  let authorizationRoot ← (Zcash.Commitments.AuthorizationMerkle.reduce blake
    projection.authorizationLeaves maxPaddedLeaves).mapError Error.authorization
  pure {
    projection
    transactionTree := Zcash.Commitments.TransactionMerkle.reduce sha projection.transactionLeaves
    authorizationRoot }

/-- One complete bounded original block; late wire or field-admission failure
is found during planning, before projecting any digest. -/
def decodeExact (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (cursor : Cursor) : Except Error Result := do
  let plan ← (MixedBlockProjection.planExact cursor).mapError Error.projection
  checkCount plan.view.transactions.length
  fromProjection sha blake (plan.project sha blake)

/-- Compare the entire historical DTO; agreement retains the derived
construction, never data supplied by the observer. -/
def compareProjection (derived : Result) (observed : Zcash.Primitives.Historical.Block) :
    Option Result :=
  if derived.projection.block = observed then some derived else none

end Zcash.Validation.Historical.MixedBlockCommitments
