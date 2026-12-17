module

public import Zcash.Commitments.AuthorizationMerkle.Spec
public import Zcash.Commitments.TransactionMerkle.Spec
public import Zcash.Validation.Historical.MixedBlockProjectionSpec
public import Zcash.Transaction.Digest.V6.Fields

@[expose] public section

namespace Zcash.Validation.Historical.MixedBlockCommitments

open Zcash.Encoding.Fields (Cursor)
open Zcash.Types (Hash32)

/-- Source construction does not admit a block. The computed roots are separate
from the claims in the retained original header. -/
structure Result where
  projection : MixedBlockProjection.Projection
  transactionTree : Zcash.Commitments.TransactionMerkle.Result
  authorizationRoot : Hash32

/-- An operational bound on the number of padded authorization leaves. The
independent tree relation below does not assume this bound. -/
def maxPaddedLeaves : Nat := 262144

/-- Every input guard for pure construction, expressed without a successful
decode or digest. The framed plan carries the transaction projection guards. -/
def ConstructionDomain (cursor : Cursor) : Prop :=
  ∃ plan : MixedBlockProjection.Plan,
    Zcash.Block.Supported.ViewWireSpec cursor plan.view { cursor with position := cursor.limit } ∧
      plan.Framed ∧ 0 < plan.view.transactions.length ∧ plan.view.transactions.length ≤ maxPaddedLeaves

open Zcash.Transaction in
open MixedBlockProjection in
/-- Pair the same original ordinals in two complete blocks. Legacy bytes
must agree; V5 and V6 witnesses retain their own exact wire intervals and may
differ in authorization payload and size but not in their effect payload. -/
inductive AuthorizationOnly : List PlannedTransaction → List PlannedTransaction → Prop where
  | nil : AuthorizationOnly [] []
  | preV5 {left right : Supported.View}
      {leftDomain : Identity.PreV5.IdentityDomain left} {rightDomain : Identity.PreV5.IdentityDomain right}
      {leftBound : left.outputs.length ≤ UInt32.size} {rightBound : right.outputs.length ≤ UInt32.size}
      {leftRest rightRest : List PlannedTransaction} :
      Identity.PreV5.originalBytes (SupportedBlockProjection.restrictedCursor left) =
        Identity.PreV5.originalBytes (SupportedBlockProjection.restrictedCursor right) →
      AuthorizationOnly leftRest rightRest →
      AuthorizationOnly (.preV5 left leftDomain leftBound :: leftRest) (.preV5 right rightDomain rightBound :: rightRest)
  | v5 {left right : V5.View}
      {leftGuard : V5Projection.DTOAdmission (V5Projection.fields left)}
      {rightGuard : V5Projection.DTOAdmission (V5Projection.fields right)}
      {leftRest rightRest : List PlannedTransaction} :
      V5.ViewWireSpec left.cursor left left.next →
      V5.ViewWireSpec right.cursor right right.next →
      Digest.V5.Fields.effectPayload left = Digest.V5.Fields.effectPayload right →
      AuthorizationOnly leftRest rightRest →
      AuthorizationOnly (.v5 left leftGuard :: leftRest) (.v5 right rightGuard :: rightRest)
  | v6 {left right : V6.View}
      {leftGuard : V6Projection.DTOAdmission (V6Projection.fields left)}
      {rightGuard : V6Projection.DTOAdmission (V6Projection.fields right)}
      {leftRest rightRest : List PlannedTransaction} :
      V6.ViewWireSpec left.cursor left left.next →
      V6.ViewWireSpec right.cursor right right.next →
      Digest.V6.Fields.effectPayload left = Digest.V6.Fields.effectPayload right →
      AuthorizationOnly leftRest rightRest →
      AuthorizationOnly (.v6 left leftGuard :: leftRest) (.v6 right rightGuard :: rightRest)

/-- Two independently framed exact sources linked by their ordered effect
roles. In particular, changed V5 or V6 authorization lengths do not borrow
the other source's intervals. -/
def AuthorizationOnlySource (left right : Cursor) : Prop :=
  ∃ (l r : MixedBlockProjection.Plan),
    Zcash.Block.Supported.ViewWireSpec left l.view { left with position := left.limit } ∧ l.Framed ∧
      Zcash.Block.Supported.ViewWireSpec right r.view { right with position := right.limit } ∧ r.Framed ∧
        AuthorizationOnly l.transactions r.transactions

/-- The selected source, ordered TxIDs and authorization leaves, and the two
independent tree relations. In particular, authorization is not read from a
separate provider or from a caller's transaction list. -/
structure Source (sha : Zcash.Primitives.Sha256.Interpretation)
    (blake : Zcash.Primitives.Blake2b256.Interpretation) (cursor : Cursor)
    (result : Result) : Prop where
  projection : MixedBlockProjection.Source sha blake cursor result.projection
  transactionTree : Zcash.Commitments.TransactionMerkle.TreeSpec sha
    result.projection.transactionLeaves result.transactionTree
  authorizationTree : Zcash.Commitments.AuthorizationMerkle.TreeSpec blake
    result.projection.authorizationLeaves result.authorizationRoot

end Zcash.Validation.Historical.MixedBlockCommitments
