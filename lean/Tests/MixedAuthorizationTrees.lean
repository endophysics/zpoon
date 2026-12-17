module

import Zcash.Commitments.AuthorizationMerkle.BatchProofs
import Zcash.Commitments.HistoryAuthorization.Proofs
meta import Zcash.Commitments.AuthorizationMerkle.BatchProofs
meta import Zcash.Commitments.HistoryAuthorization.Proofs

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


/-- Once selected by the mixed projection, a V6 authorization digest is an
ordinary non-padding tree leaf: singleton reduction preserves it verbatim. -/
private def v6LeafPreserved : Bool :=
  let v6 : Hash32 := 0x22
  match reduce zeroHash [v6] 1 with
  | .ok root => root == v6 && v6 != preV5Leaf && v6 != Hash32.zero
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
#guard v6LeafPreserved
#guard paddedLimitRefused
#guard preV5Leaf != Hash32.zero
#guard (parentInput 1 2).size == 64
#guard (Input 1 2).size == 96

end Tests.MixedAuthorizationTrees
