module

public import Zcash.Experimental.NU8.Authorization.Shielded.Pallas.Plan
public import Zcash.Validation.Historical.Pallas.Realization
public import Zcash.Primitives.RedPallas.Exec

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance.RedPallas

open Zcash.Types
open Zcash.Experimental.NU8.Authorization.Shielded (Call)
open Zcash.Primitives.Blake2b256 (Digest)
open MixedShielded (Job)

/-- `jobIndex` indexes the mixed schedule, not the transaction list. The immutable
job retains the occurrence, pool and (in V7) original variant-bearing records.
A binding has no local input index. -/
structure Operation where
  jobIndex : Nat
  job : Job
  ordinal : Option Nat
  key : Hash32
  message : Digest
  signature : ByteArray

def Operation.role (op : Operation) : Zcash.Primitives.RedPallas.Role :=
  if op.ordinal.isSome then .spendAuth else .binding

def Operation.verify (op : Operation) : Bool :=
  Zcash.Primitives.RedPallas.verify op.role op.key.toWireBytes op.message.val op.signature

/-- Project only the two RedPallas roles. In particular Sapling binding
signatures have the same wire role but a different algorithm. -/
def operation (i : Nat) (j : Job) (c : Call) : Option Operation :=
  if j.pool = .sapling then none else
    match c.role, c.args with
    | .actionSignature n, .signature k m s => some ⟨i, j, some n, k, m, s⟩
    | .binding, .signature k m s => some ⟨i, j, none, k, m, s⟩
    | _, _ => none

/-- Specification view of the local invocation stream; evaluation consumes
these same calls directly, without allocating a second copy of the list. -/
def operations (i : Nat) (j : Job) (calls : List Call) := calls.filterMap (operation i j)

end Zcash.Experimental.NU8.Acceptance.RedPallas
