module

public import Zcash.Pools.Transparent.Script.VM.Spec
public import Zcash.Pools.Transparent.Script.VM.Meaning
public import Zcash.Primitives.Blake2b256.Spec

@[expose] public section

namespace Zcash.Experimental.NU8.Authorization.Legacy
open Zcash.Pools.Transparent.Script

structure Job where
  occurrence : Nat
  context : VM.Context
  unlock : ByteArray
  lock : ByteArray
  message : Zcash.Primitives.Blake2b256.Digest
  deriving DecidableEq

structure Record where
  input : Job
  events : List VM.Event

/-- The ordered big-step derivation chooses continuations. Neither a final
Boolean nor a list of reached attempts is an execution certificate. -/
def Execution (r : Record) (result : Except VM.Failure Unit) : Prop :=
  VM.Evaluation r.input.context r.input.unlock r.input.lock r.events result ∧
  ∀ trial digest b, VM.Event.verify trial digest b ∈ r.events → digest = r.input.message.val

/-- External primitive semantics, with no premise about a whole Script. -/
def Truthful (p : VM.Primitives) (records : List Record) : Prop :=
  ∀ r ∈ records, ∀ e ∈ r.events, VM.Meaning p e

end Zcash.Experimental.NU8.Authorization.Legacy
