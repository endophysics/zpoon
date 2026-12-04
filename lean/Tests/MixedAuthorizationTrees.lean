import Zcash.Commitments.AuthorizationMerkle.BatchProofs
import Zcash.Commitments.HistoryAuthorization.Proofs

namespace Tests.MixedAuthorizationTrees

open Zcash.Primitives.Blake2b256
open Zcash.Types
open Zcash.Commitments.AuthorizationMerkle
open Zcash.Commitments.HistoryAuthorization

private def zeroHash : Interpretation := fun _ _ =>
  ⟨Hash32.zero.toWireBytes, Zcash.Types.Hash32.toWireBytes_size _⟩

private def singletonPreserved : Bool :=
  match reduce zeroHash [preV5Leaf] 1 with
  | .ok root => root == preV5Leaf
  | .error _ => false

private def emptyRefused : Bool :=
  match reduce zeroHash [] 1 with
  | .error .empty => true
  | _ => false

private def paddedLimitRefused : Bool :=
  match reduce zeroHash [1, 2, 3] 2 with
  | .error .paddedLimit => true
  | _ => false

#guard singletonPreserved
#guard emptyRefused
#guard paddedLimitRefused
#guard preV5Leaf != Hash32.zero
#guard (parentInput 1 2).size == 64
#guard (Input 1 2).size == 96

end Tests.MixedAuthorizationTrees
