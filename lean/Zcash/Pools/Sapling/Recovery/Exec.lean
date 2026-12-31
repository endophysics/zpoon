module

public import Zcash.Pools.Sapling.Recovery.Spec
public import Zcash.Primitives.Blake2b256.Exec

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

/-- The executable hash refines the independent parameter-block model. -/
def hash256Exec (p : Zcash.Primitives.Blake2b256.Personalization) (msg : ByteArray) : ByteArray :=
  (Zcash.Primitives.Blake2b256.hash p msg).val

def Operation.actual (op : Operation) (p : Primitives) : Option ByteArray :=
  match op with
  | .Ock cv cmu epk => some (hash256Exec ockPersonal (zeros 32 ++ cv ++ cmu ++ epk))
  | .Kdf shared epk => some (hash256Exec kdfPersonal (shared ++ epk))
  | _ => op.eval p

/-- Hash results in transcripts are checked against in-process BLAKE2b-256. -/
def Operation.localCheck (op : Operation) (out : ByteArray) : Bool :=
  match op with
  | .Ock cv cmu epk => out == hash256Exec ockPersonal (zeros 32 ++ cv ++ cmu ++ epk)
  | .Kdf shared epk => out == hash256Exec kdfPersonal (shared ++ epk)
  | _ => true

inductive Error where
  | transcript | outputWidth | outgoingScalar | outgoingPoint
  | authenticationFailure | exceptional | plaintextVersion | plaintextScalar | eskMismatch
  | commitmentMismatch | ephemeralKeyMismatch
  deriving DecidableEq, BEq, Repr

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
def eval (p : Primitives) : Plan α → Except Error α
  | .done a => .ok a
  | .failed e => .error e
  | .request op next =>
    match op.actual p with
    | none => .error (failure op)
    | some b => if b.size == op.width then eval p (next b) else .error .transcript
end Plan

/-- The two plaintext policies share the same sender-side authenticated
decryption and outgoing-key admission. The continuation sees the original
commitment and ephemeral-key bytes, not reconstructed wire fields. -/
def Plan.withPlaintext (input : Input)
    (next : ByteArray → ByteArray → ByteArray → ByteArray → ByteArray → Plan α) : Plan α := do
  Plan.require (input.encCiphertext.size == 580 && input.outCiphertext.size == 80) .outputWidth
  let cv := wire input.cv
  let cmu := wire input.cmu
  let epk := wire input.ephemeralKey
  let ock ← Plan.ask (.Ock cv cmu epk)
  let out ← Plan.ask (.Out ock input.outCiphertext)
  let pkd := part out 0 32
  let esk := part out 32 32
  Plan.require (number esk < scalarModulus) .outgoingScalar
  let canonical ← Plan.ask (.Pkd pkd)
  Plan.require (canonical == pkd) .outgoingPoint
  let shared ← Plan.ask (.Shared (le 32 (8 * number esk)) pkd)
  let kdf ← Plan.ask (.Kdf shared epk)
  let plaintext ← Plan.ask (.Note kdf input.encCiphertext)
  next cmu epk pkd esk plaintext

def plan (input : Input) : Plan Note :=
  Plan.withPlaintext input fun cmu epk pkd esk plaintext => do
  Plan.require (plaintext[0]! == 2) .plaintextVersion
  let d := part plaintext 1 11
  let valueBytes := part plaintext 12 8
  let seed := part plaintext 20 32
  let expandedEsk ← Plan.ask (.Esk seed)
  Plan.require (le 32 (number expandedEsk % scalarModulus) == esk) .eskMismatch
  let expandedRcm ← Plan.ask (.Rcm seed)
  let rcm := le 32 (number expandedRcm % scalarModulus)
  let gd ← Plan.ask (.Gd d)
  let commitment ← Plan.ask (.Commit rcm gd pkd valueBytes)
  Plan.require (commitment == cmu) .commitmentMismatch
  let derivedEpk ← Plan.ask (.Epk esk gd)
  Plan.require (derivedEpk == epk) .ephemeralKeyMismatch
  pure ⟨plaintext, pkd⟩

def run (p : Primitives) (input : Input) : Except Error Note := (plan input).eval p

end Zcash.Pools.Sapling.Recovery
