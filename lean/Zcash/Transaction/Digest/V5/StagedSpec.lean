module

public import Zcash.Transaction.Digest.V5.Tree

@[expose] public section

namespace Zcash.Transaction.Digest.V5.Staged

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Stage Request)

abbrev RawDigest := Zcash.Primitives.Blake2b256.Digest

/-- The selected signing request is separate from the input ordinal. Two
checks at the same input can carry different signatures and hash types. -/
structure Scope where
  job : Nat
  occurrence : Nat
  index : Nat
  signingRequest : Option Nat
  version : Option Nat := none
  deriving DecidableEq

def Scope.request (scope : Scope) (stage : Stage) (person : Personalization)
    (input : ByteArray) : Request :=
  ⟨scope.job, scope.occurrence, stage, scope.index, person, input, scope.signingRequest, scope.version⟩

/-- An evaluated child keeps the name of its originating node. Incomplete
parents retain their ordered child locations, not caller-provided digest slots. -/
inductive Work where
  | done (stage : Stage) (digest : RawDigest)
  | hash (stage : Stage) (person : Personalization) (leading : ByteArray)
      (children : List Work) (suffix : ByteArray)

mutual
  def compile (node : Node) : Work :=
    match node with
    | .hash stage person leading children suffix =>
      .hash stage person leading (compileChildren children) suffix
  termination_by structural node

  def compileChildren (nodes : List Node) : List Work :=
    match nodes with
    | [] => []
    | head :: tail => compile head :: compileChildren tail
  termination_by structural nodes
end

mutual
  /-- A preimage footprint bound, independent of successful execution and
  primitive values. Each child contributes exactly 32 bytes. -/
  def Work.Fits (limit : Nat) (work : Work) : Prop :=
    match work with
    | .done .. => True
    | .hash _ _ leading children suffix =>
      leading.size + 32 * children.length + suffix.size ≤ min limit Batch.maxInputBytes ∧
        Work.FitsChildren limit children
  termination_by structural work

  def Work.FitsChildren (limit : Nat) (works : List Work) : Prop :=
    match works with
    | [] => True
    | head :: tail => head.Fits limit ∧ Work.FitsChildren limit tail
  termination_by structural works
end

def WithinLimit (node : Node) (limit : Nat := Batch.maxInputBytes) : Prop :=
  (compile node).Fits limit

end Zcash.Transaction.Digest.V5.Staged
