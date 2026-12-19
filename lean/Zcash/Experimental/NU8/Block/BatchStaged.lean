module

public import Zcash.Experimental.NU8.Block.BatchCommon
public import Zcash.Transaction.Digest.V5.Staged
import Zcash.Transaction.Digest.V5.StagedProofs
import Zcash.Primitives.Blake2b256.Batch.Proofs

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Batch

open Zcash.Primitives.Blake2b256
open Zcash.Transaction.Digest.V5.Staged

private theorem id_pure (value : α) : (pure value : Id α) = value := rfl
private theorem id_bind (value : α) (next : α → Id β) : value >>= next = next value := rfl
attribute [local simp] id_pure id_bind

/-- Replace only rejected exchanges by ideal replies. -/
def repairBlake (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (requests : List Batch.Request) : List Batch.Reply :=
  match Batch.check requests (exchange requests) with
  | .error _ => requests.map fun request => ⟨request, (hash request.personalization request.input).val⟩
  | .ok _ => exchange requests

theorem repairBlake_truthful (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : BlakeSuccess hash exchange) :
    ∀ requests, Batch.Truthful hash requests (repairBlake hash exchange requests) := by
  intro requests
  unfold repairBlake
  cases checked : Batch.check requests (exchange requests) with
  | error e => simpa [Batch.ideal] using Batch.ideal_truthful hash requests
  | ok ds =>
    apply (Batch.check_iff _ _ _).mp
    rw [← truth requests ds checked]
    exact checked

private theorem runWork_repair (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (scope : Scope) (limit fuel : Nat) (work : Work) (digest : RawDigest)
    (ok : runWorkM (m := Id) exchange scope limit fuel work = .ok digest) :
    runWorkM (m := Id) (repairBlake hash exchange) scope limit fuel work = .ok digest := by
  induction fuel generalizing work with
  | zero =>
    cases work <;> simp [runWorkM] at ok ⊢ <;> exact ok
  | succ fuel ih =>
    cases work with
    | done stage value => simpa [runWorkM] using ok
    | hash stage person leading children suffix =>
      let w := Work.hash stage person leading children suffix
      change runWorkM (m := Id) exchange scope limit (fuel + 1) w = .ok digest at ok
      change runWorkM (m := Id) (repairBlake hash exchange) scope limit (fuel + 1) w = .ok digest
      dsimp only [w] at ok ⊢
      simp only [runWorkM, id_bind, id_pure] at ok ⊢
      change (match Batch.planWithin (w.layer scope).requests limit with
        | .error e => Except.error (Error.batch e)
        | .ok [] => Except.error Error.schedule
        | .ok (head :: tail) =>
          match Batch.check (head :: tail) (exchange (head :: tail)) with
          | .error e => Except.error (Error.batch e)
          | .ok ds => match (w.layer scope).fill ds with
            | some (next, []) => runWorkM (m := Id) exchange scope limit fuel next
            | _ => .error Error.schedule) = .ok digest at ok
      cases planned : Batch.planWithin (w.layer scope).requests limit with
      | error e => simp [planned] at ok
      | ok requests =>
        cases requests with
        | nil => simp [planned] at ok
        | cons head tail =>
          simp only [planned] at ok ⊢
          cases checked : Batch.check (head :: tail) (exchange (head :: tail)) with
          | error e => simp [checked] at ok
          | ok ds =>
            have repaired : Batch.check (head :: tail) (repairBlake hash exchange (head :: tail)) = .ok ds := by
              simp [repairBlake, checked]
            rw [checked] at ok
            rw [repaired]
            change (match (w.layer scope).fill ds with
              | some (next, []) => runWorkM (m := Id) (repairBlake hash exchange) scope limit fuel next
              | _ => .error Error.schedule) = .ok digest
            cases filled : (w.layer scope).fill ds with
            | none => simp [filled] at ok
            | some pair =>
              rcases pair with ⟨next, rest⟩
              cases rest with
              | cons h t => simp [filled] at ok
              | nil =>
                simp only [filled] at ok ⊢
                exact ih next ok

theorem staged_success (hash : Interpretation) (exchange : List Batch.Request → List Batch.Reply)
    (truth : BlakeSuccess hash exchange) (scope : Scope) (node : Zcash.Transaction.Digest.V5.Node) (limit : Nat)
    (digest : RawDigest) (ok : runM (m := Id) exchange scope node limit = .ok digest) :
    digest = node.eval hash := by
  apply Zcash.Transaction.Digest.V5.Staged.run_success hash (repairBlake hash exchange)
    (repairBlake_truthful hash exchange truth) scope node
  exact runWork_repair hash exchange scope limit _ _ digest ok

end Zcash.Experimental.NU8.Block.Batch
