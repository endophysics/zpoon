module

public import Zcash.Commitments.AuthorizationMerkle.Exec
public import Zcash.Primitives.Blake2b256.Batch.Exec

@[expose] public section

namespace Zcash.Commitments.AuthorizationMerkle

open Zcash.Primitives.Blake2b256

/-- Each request retains its tree level as `occurrence` and its pair ordinal as
`index`; equal parent messages therefore remain distinct scheduled work. -/
def parentRequests (job level : Nat) : Nat → List Zcash.Types.Hash32 → List Batch.Request
  | _, [] => []
  | _, [_] => []
  | ordinal, left :: right :: nodes =>
      Batch.request job level ordinal .blockAuthParent parentPersonalization (parentInput left right) ::
        parentRequests job level (ordinal + 1) nodes

/-- Execute one checked level at a time.  Replies are checked before their
converted digests can become the next level's dependencies. -/
def reducePaddedM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply)) (job : Nat) :
    Nat → Nat → List Zcash.Types.Hash32 → m (Except Error Zcash.Types.Hash32)
  | _, _, [] => pure (.error .empty)
  | _, _, [root] => pure (.ok root)
  | 0, _, _ :: _ :: _ => pure (.error .levelLimit)
  | fuel + 1, level, nodes@(_ :: _ :: _) => do
      let requests := parentRequests job level 0 nodes
      match Batch.check requests (← exchange requests) with
      | .error error => pure (.error (.batch error))
      | .ok digests => reducePaddedM exchange job fuel (level + 1) (digests.map digestHash)

/-- Staged authorization-tree reduction has the same public guards as the pure
reducer.  Padding is not allocated or scheduled until both guards pass. -/
def reduceM [Monad m] (exchange : List Batch.Request → m (List Batch.Reply))
    (job : Nat) (leaves : List Zcash.Types.Hash32) (maxPadded : Nat) :
    m (Except Error Zcash.Types.Hash32) :=
  if leaves = [] then pure (.error .empty)
  else if paddedLength leaves ≤ maxPadded then
    reducePaddedM exchange job (paddedLength leaves) 0 (paddedLeaves leaves)
  else pure (.error .paddedLimit)

end Zcash.Commitments.AuthorizationMerkle
