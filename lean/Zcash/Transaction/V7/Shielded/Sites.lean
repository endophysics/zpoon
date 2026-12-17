module

public import Zcash.Transaction.V7.Shielded.ProjectionSpec
public import Zcash.Encoding.Fields.Exec

@[expose] public section

namespace Zcash.Transaction.V7.Shielded
open Zcash.Encoding.Fields

/-- The Action proof span is always the entire aggregate, never a proof slice. -/
inductive Role where
  | spend (index : Nat) (effect proof : Span)
  | action (index : Nat) (effect aggregate : Span)
  | binding
  deriving DecidableEq

def Role.index : Role → Option Nat
  | .spend i .. | .action i .. => some i
  | .binding => none

structure UseSite where
  owner : Owner
  role : Role
  record : Record
  deriving DecidableEq

def UseSite.effect (u : UseSite) := match u.role with
  | .spend _ s _ | .action _ s _ => s
  | .binding => u.owner.effect.2.item.body

def UseSite.proof (u : UseSite) := match u.role with
  | .spend _ _ p | .action _ _ p => some p
  | .binding => none

def UseSite.variant (u : UseSite) := u.record.variant u.owner.authCursor.bytes

/-- ZIP 248 lines 1534–1545. No digest is supplied. Unknown variants and
out-of-domain indices have no context here, not an empty or truncated one. -/
def context (variant : Option UInt8) (index : Option Nat) : Option ByteArray :=
  if variant = some 0 then
    match index with
    | none => some .empty
    | some i => if i < 65536 then some (appendLE .empty 2 i) else none
  else none

def UseSite.context (u : UseSite) := Shielded.context u.variant u.role.index

def spendSites (x : Owned Sapling.View) : List UseSite :=
  let a := x.body.auth
  (x.body.effects.spends.zip (a.spendProofs.zip a.spendSigs)).zipIdx.map
    fun ((spend, proof, sig), i) => ⟨x.owner, .spend i spend.span proof, sig⟩

def actionSites (x : Owned Protocol.View) : List UseSite :=
  (x.body.effects.actions.zip x.body.auth.actionSigs).zipIdx.map
    fun ((action, sig), i) => ⟨x.owner, .action i action.span x.body.auth.proof, sig⟩

def saplingBinding (x : Owned Sapling.View) : UseSite := ⟨x.owner, .binding, x.body.auth.binding⟩
def protocolBinding (x : Owned Protocol.View) : UseSite := ⟨x.owner, .binding, x.body.auth.binding⟩

end Zcash.Transaction.V7.Shielded
