module

public import Zcash.Transaction.Digest.V5.StagedSpec
public import Zcash.Primitives.Blake2b256.Batch.Exec

@[expose] public section

namespace Zcash.Transaction.Digest.V5.Staged

open Zcash.Primitives.Blake2b256
open Zcash.Primitives.Blake2b256.Batch (Stage Request Reply)

inductive Error where
  | batch (error : Batch.Error)
  | schedule
  deriving DecidableEq, Repr


mutual
  def Work.weight (work : Work) : Nat :=
    match work with
    | .done .. => 0
    | .hash _ _ _ children _ => 1 + Work.weightChildren children
  termination_by structural work

  def Work.weightChildren (works : List Work) : Nat :=
    match works with
    | [] => 0
    | head :: tail => head.weight + Work.weightChildren tail
  termination_by structural works
end

def completed : List Work → Option (List RawDigest)
  | [] => some []
  | .done _ digest :: tail => (completed tail).map (digest :: ·)
  | .hash .. :: _ => none

/-- A frontier is built once. Its continuation consumes the checked replies
in the very same traversal that selected the ready nodes. -/
structure Layer (α : Type) where
  requests : List Request
  fill : List RawDigest → Option (α × List RawDigest)

namespace Layer

def pure (value : α) : Layer α := ⟨[], fun digests => some (value, digests)⟩

def map (f : α → β) (layer : Layer α) : Layer β :=
  ⟨layer.requests, fun digests => (layer.fill digests).map fun (value, tail) => (f value, tail)⟩

def cons (head : Layer α) (tail : Layer (List α)) : Layer (List α) :=
  ⟨head.requests ++ tail.requests, fun digests => do
    let (value, rest) ← head.fill digests
    let (values, rest) ← tail.fill rest
    return (value :: values, rest)⟩

def ask (request : Request) : Layer RawDigest :=
  ⟨[request], fun
    | [] => none
    | digest :: tail => some (digest, tail)⟩

end Layer

mutual
  def Work.layer (scope : Scope) (work : Work) : Layer Work :=
    match work with
    | .done stage digest => Layer.pure (.done stage digest)
    | .hash stage person leading children suffix =>
      match completed children with
      | some digests =>
        (Layer.ask (scope.request stage person (message leading digests suffix))).map (.done stage)
      | none =>
        (Work.layerChildren scope children).map fun next => .hash stage person leading next suffix
  termination_by structural work

  def Work.layerChildren (scope : Scope) (works : List Work) : Layer (List Work) :=
    match works with
    | [] => Layer.pure []
    | head :: tail => (head.layer scope).cons (Work.layerChildren scope tail)
  termination_by structural works
end

/-- Start only after the caller has decoded and validated its context. Each
nonempty batch is checked before a dependent request can be constructed. -/
def runWorkM [Monad m] (exchange : List Request → m (List Reply)) (scope : Scope)
    (limit : Nat) (fuel : Nat) (work : Work) : m (Except Error RawDigest) := do
  match work, fuel with
  | .done _ digest, _ => return .ok digest
  | .hash .., 0 => return .error .schedule
  | .hash .., fuel + 1 =>
    let next := work.layer scope
    match Batch.planWithin next.requests limit with
    | .error error => return .error (.batch error)
    | .ok [] => return .error .schedule
    | .ok (head :: tail) =>
      let requests := head :: tail
      match Batch.check requests (← exchange requests) with
      | .error error => return .error (.batch error)
      | .ok digests =>
        match next.fill digests with
        | some (remaining, []) => runWorkM exchange scope limit fuel remaining
        | _ => return .error .schedule

def runM [Monad m] (exchange : List Request → m (List Reply)) (scope : Scope)
    (node : Node) (limit : Nat := Batch.maxInputBytes) : m (Except Error RawDigest) :=
  let work := compile node
  runWorkM exchange scope limit work.weight work

/-- Derive the message limit from the selected tree before constructing any
frontier preimage. Use only a provider with adequate extent for that tree. -/
def runSelectedM [Monad m] (exchange : List Request → m (List Reply))
    (scope : Scope) (node : Node) : m (Except Error RawDigest) :=
  let work := compile node
  runWorkM exchange scope work.required work.weight work

theorem runSelectedM_eq [Monad m] (exchange : List Request → m (List Reply))
    (scope : Scope) (node : Node) :
    runSelectedM exchange scope node = runM exchange scope node (required node) := rfl

end Zcash.Transaction.Digest.V5.Staged
