module

public import Zcash.Commitments.History.NodeSpec

@[expose] public section

namespace Zcash.Commitments.History

open Zcash.Encoding.Fields (DecodeError)
open Zcash.Primitives.Blake2b256

/-- Construction and supplied-state failures, not consensus rejection rules. -/
inductive Error where
  | node (error : DecodeError)
  | geometry
  | capacity
  | empty
  | branch
  | range
  | entryWidth
  | entryKind
  | entryPadding
  | rootMismatch
  deriving DecidableEq, Repr

inductive HashRole where
  | carry
  | bag
  | root
  deriving DecidableEq, Repr

/-- A node's identity within one epoch and operation. `start` and `leaves`
address a leaf range, not a byte offset, height or persistent node index. -/
structure HashCall where
  epoch : Epoch
  role : HashRole
  start : Nat
  leaves : Nat
  message : ByteArray
  deriving DecidableEq

/-- A continuation receives only a width-checked primitive digest. The next
hash message is not available before its children's replies are consumed. -/
inductive Plan (α : Type) where
  | done (value : α)
  | fail (error : Error)
  | hash (call : HashCall) (resume : Digest → Plan α)

namespace Plan

def bind (plan : Plan α) (next : α → Plan β) : Plan β :=
  match plan with
  | .done value => next value
  | .fail error => .fail error
  | .hash call resume => .hash call fun digest => bind (resume digest) next

instance : Monad Plan where
  pure := .done
  bind := bind

def ofExcept : Except Error α → Plan α
  | .ok value => .done value
  | .error error => .fail error

def request (call : HashCall) : Plan Digest := .hash call .done

/-- Pure execution under a caller-supplied BLAKE2b interpretation. No cache
or whole-append interpretation is supplied here. -/
def eval (hash : Interpretation) : Plan α → Except Error α
  | .done value => .ok value
  | .fail error => .error error
  | .hash call resume => eval hash (resume (hash call.epoch.personalization call.message))

@[simp] theorem eval_ofExcept (hash : Interpretation) (result : Except Error α) :
    eval hash (ofExcept result) = result := by
  cases result <;> rfl

@[simp] theorem eval_bind (hash : Interpretation) (plan : Plan α) (next : α → Plan β) :
    eval hash (plan >>= next) = (eval hash plan >>= fun value => eval hash (next value)) := by
  induction plan with
  | done value => rfl
  | fail error => rfl
  | hash call resume ih => exact ih (hash call.epoch.personalization call.message)

@[simp] theorem eval_pure (hash : Interpretation) (value : α) :
    eval hash (pure value) = .ok value := rfl

@[simp] theorem eval_request (hash : Interpretation) (call : HashCall) :
    eval hash (request call) = .ok (hash call.epoch.personalization call.message) := rfl

end Plan
end Zcash.Commitments.History
