module

public import Zcash.Pools.Sapling.Recovery.Concrete
public import Zcash.Primitives.Pedersen.Protocol

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

open Zcash.Primitives.Jubjub.GroupHash
open Zcash.Primitives.Pedersen

/-- DiversifyHash is one group hash. An exceptional diversifier is a refusal,
    never the starting point for a generator search. -/
def diversifyLocal (d : ByteArray) : Option ByteArray :=
  if d.size = 11 then (groupHash diversifyDomain d).map (fun p => wire p.representation) else none

/-- The SDK recovery interface supplies the reduced, canonical scalar. In
    contrast, the statement adapter accepts any 252-bit witness. gd and pkd
    here are committed verbatim; address validity has its own recovery checks. -/
def commitCanonical (rcm gd pkd value : ByteArray) : Option ByteArray :=
  if rcm.size = 32 ∧ gd.size = 32 ∧ pkd.size = 32 ∧ value.size = 8 then
    let n := number rcm
    if h : n < Statement.jubjubR then
      let scalar : Statement.ScalarBits := ⟨n, h.trans (by decide)⟩
      let point := Protocol.noteCommit scalar (BitVec.ofNat 256 (number gd))
        (BitVec.ofNat 256 (number pkd)) (UInt64.ofNat (number value))
      some (le 32 point.u.val)
    else none
  else none

/-- The outer option denotes ownership of the operation; the inner option
    is the real outcome and may reject. The two must never be conflated. -/
def localPedersenAnswer : Operation → Option (Option ByteArray)
  | .Gd d => some (diversifyLocal d)
  | .Commit r g q v => some (commitCanonical r g q v)
  | _ => none

def pedersenPrimitives (p : Primitives) : Primitives :=
  { concretePrimitives p with diversify := diversifyLocal, commit := commitCanonical }

/-- Only the unreplaced native meanings remain. They concern authenticated
    decryption, recipient admission and multiplication, not the commitment. -/
def Residual (p : Primitives) (calls : List Call) : Prop :=
  ∀ c ∈ calls, ∀ op : Operation, localPedersenAnswer op = none → concreteAnswer op = none → op.Valid →
    c.role = op.role → c.input = op.input → op.eval (pedersenPrimitives p) = some c.output

/-- An observer cannot supply an answer. It is called exactly where a selected,
    structurally associated request has been evaluated, even if it disagrees. -/
def Plan.replayPedersenM [Monad m] (observe : Operation → ByteArray → Option ByteArray → m Unit) :
    Plan α → List Call → m (Except Error α)
  | .done a, [] => pure (.ok a)
  | .failed e, _ => pure (.error e)
  | .request op next, c :: cs => do
    if op.Valid ∧ c.role = op.role ∧ c.input = op.input ∧ c.output.size = op.width then
      let accepted ← match localPedersenAnswer op with
        | some answer => do
          observe op c.output answer
          pure (answer.any (fun expected => expected == c.output))
        | none => pure ((concreteAnswer op).all (fun expected => expected == c.output))
      if accepted then (next c.output).replayPedersenM observe cs else pure (.error .transcript)
    else pure (.error .transcript)
  | _, _ => pure (.error .transcript)

def checkPedersenM [Monad m] (observe : Operation → ByteArray → Option ByteArray → m Unit)
    (input : Input) (calls : List Call) : m (Except Error Note) :=
  (plan input).replayPedersenM observe calls

def checkPedersen (input : Input) (calls : List Call) : Except Error Note :=
  checkPedersenM (m := Id) (fun _ _ _ => ()) input calls

end Zcash.Pools.Sapling.Recovery
