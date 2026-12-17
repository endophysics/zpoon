module

public import Zcash.Pools.Orchard.Recovery.Spec

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

/-- Transcript errors are operational; the other constructors describe
failure in the recovery algorithm or an exceptional primitive result. -/
inductive Error where
  | transcript | actionWidth | outgoingScalar | outgoingPoint
  | authenticationFailure | exceptional
  | plaintextVersion | eskMismatch | commitmentMismatch | ephemeralKeyMismatch
  deriving DecidableEq, BEq, Repr

/-- A dependent, sequential primitive plan. A continuation is constructed only
after the previous operation returned successfully. -/
inductive Plan (α : Type) where
  | done (value : α)
  | failed (error : Error)
  | request (operation : Operation) (next : ByteArray → Plan α)

namespace Plan

def bind : Plan α → (α → Plan β) → Plan β
  | .done a, f => f a
  | .failed e, _ => .failed e
  | .request op next, f => .request op (fun b => bind (next b) f)

instance : Monad Plan where
  pure := .done
  bind := bind

def require (condition : Bool) (error : Error) : Plan Unit :=
  if condition then .done () else .failed error

def ask (op : Operation) : Plan ByteArray := .request op .done

def failure : Operation → Error
  | .Out .. | .Note .. => .authenticationFailure
  | .Pkd .. | .Shared .. => .outgoingPoint
  | _ => .exceptional

/-- Interpret the primitives directly. Wrong-width successful primitive results
are execution-contract errors, not consensus failures. -/
def eval (p : Primitives) : Plan α → Except Error α
  | .done a => .ok a
  | .failed e => .error e
  | .request op next =>
    match op.eval p with
    | none => .error (failure op)
    | some b => if b.size == op.width then eval p (next b) else .error .transcript

end Plan

/-- Ironwood coinbase recovery from the original Action fields. -/
def plan (input : Input) : Plan Note := do
  Plan.require (input.encCiphertext.size == 580 && input.outCiphertext.size == 80) .actionWidth
  let cv := wire input.cv
  let rho := wire input.nullifier
  let cmx := wire input.cmx
  let epk := wire input.ephemeralKey
  let ock ← Plan.ask (.Ock cv cmx epk)
  let out ← Plan.ask (.Out ock input.outCiphertext)
  let pkd := part out 0 32
  let esk := part out 32 32
  Plan.require (number esk > 0 && number esk < scalarModulus) .outgoingScalar
  let affine ← Plan.ask (.Pkd pkd)
  Plan.require (validPoint pkd affine) .outgoingPoint
  let shared ← Plan.ask (.Shared esk pkd)
  let kdf ← Plan.ask (.Kdf shared epk)
  let plaintext ← Plan.ask (.Note kdf input.encCiphertext)
  Plan.require (plaintext[0]! == 3) .plaintextVersion
  let d := part plaintext 1 11
  let valueBytes := part plaintext 12 8
  let seed := part plaintext 20 32
  let expandedEsk ← Plan.ask (.Esk seed rho)
  Plan.require (le 32 (number expandedEsk % scalarModulus) == esk) .eskMismatch
  let gd ← Plan.ask (.Gd d)
  let expandedPsi ← Plan.ask (.Psi seed rho)
  let psi := le 32 (number expandedPsi % baseModulus)
  let expandedRcm ← Plan.ask (.Rcm seed gd pkd valueBytes rho psi)
  let rcm := le 32 (number expandedRcm % scalarModulus)
  let commitment ← Plan.ask (.Commit rcm gd pkd valueBytes rho psi)
  Plan.require (commitment == cmx) .commitmentMismatch
  let derivedEpk ← Plan.ask (.Epk esk gd)
  Plan.require (derivedEpk == epk) .ephemeralKeyMismatch
  pure ⟨plaintext, pkd⟩

def run (p : Primitives) (input : Input) : Except Error Note :=
  (plan input).eval p

end Zcash.Pools.Orchard.Recovery
