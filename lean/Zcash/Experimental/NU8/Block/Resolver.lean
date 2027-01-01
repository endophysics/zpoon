module

public import Zcash.Experimental.NU8.Block.Types
public import Zcash.Experimental.NU8.Authorization.Scope

@[expose] public section

namespace Zcash.Experimental.NU8.Block.Resolver
open Zcash.Experimental.NU8
open Zcash.Network.Historical

inductive Error where
  | context
  | unsupported (ordinal : Nat)
  | order (ordinal : Nat)
  | frame (ordinal : Nat) (cause : Coins.FrameError)
  | identity (ordinal : Nat)
  deriving DecidableEq, Repr

/-- The legacy unflagged aliases are not V5/V6, regardless of their raw word. -/
def capable (r : Row) : Bool :=
  match r.body with
  | .v7 .. => true
  | .old t => t.overwintered && (decide (t.version = 5) || decide (t.version = 6))

def occurrence (r : Row) : Coins.Occurrence := ⟨r.ordinal, r.source, .all⟩

def manifest (b : Result) : List Coins.Occurrence := b.rows.map occurrence

/-- Check the independently computed V7 authorization root as well as the
TxID. A legacy body cannot be substituted for a V7 occurrence or conversely. -/
def sameRoots (r : Row) (f : Coins.Frame) : Bool :=
  match r.body, f.body with
  | .old _, .old _ => true
  | .v7 _ roots, .modern _ actual => decide (roots.auth = actual.auth)
  | _, _ => false

/-- Re-read the exact occurrence with the real resolver and compare its computed
identity to the projected block leaf. No supplied digest list is trusted. -/
def inspect (p : Coins.Parameters) (i : Nat) (r : Row) : Except Error Unit := do
  if !capable r then throw (.unsupported i)
  if r.ordinal != i then throw (.order i)
  let f ← (Coins.readFrame p (occurrence r)).mapError (.frame i)
  if f.txid != r.txid || !sameRoots r f then throw (.identity i)
  pure ()

def inspectRows (p : Coins.Parameters) : Nat → List Row → Except Error Unit
  | _, [] => .ok ()
  | i, r :: rs => do
    inspect p i r
    inspectRows p (i + 1) rs

def request (b : Result) (ctx : Context) (parent : Coins.Parent) (funding : Fees.Scope)
    (job budget : Nat) : Except Error Coins.Request := do
  if ctx.mode ≠ .historyAuthorization ∨ parent.economics.cut ≠ ctx.cut ∨
      b.view.header.parentHash.toWireBytes ≠ ctx.cut.parentId then
    throw .context
  let parameters : Coins.Parameters := ⟨ctx.epoch, job, budget⟩
  inspectRows parameters 0 b.rows
  pure ⟨parent, parameters, funding, manifest b⟩

/-- The original parent is returned on every path; this is not state installation. -/
def submit (p : Profile) (b : Result) (ctx : Context) (parent : Coins.Parent)
    (funding : Fees.Scope) (job budget : Nat) :
    Coins.Parent × Except Error (Except Coins.ResolverError Coins.Proposal) :=
  match request b ctx parent funding job budget with
  | .error e => (parent, .error e)
  | .ok q => (parent, .ok (Authorization.submit p q).2)

end Zcash.Experimental.NU8.Block.Resolver
