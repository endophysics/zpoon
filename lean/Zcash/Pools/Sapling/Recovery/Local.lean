module

public import Zcash.Pools.Sapling.Recovery.Aead

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery.Local

/-- The selected coinbase policy, not a dispatch on decrypted bytes. -/
inductive Version where
  | v1 | v2
  deriving DecidableEq, BEq, Repr

def Version.tag : Version → Nat
  | .v1 => 1
  | .v2 => 2

/-- Before ZIP 212 the plaintext carries the scalar `rcm` itself. Check the
wire `epk` using the `esk` recovered from the outgoing plaintext, without
deriving a secret key from a seed. Output authorization remains separate. -/
def planV1 (input : Input) : Plan Note :=
  Plan.withPlaintext input fun cmu epk pkd esk plaintext => do
    Plan.require (plaintext[0]! == 1) .plaintextVersion
    let rcm := part plaintext 20 32
    Plan.require (number rcm < scalarModulus) .plaintextScalar
    let gd ← Plan.ask (.Gd (part plaintext 1 11))
    let commitment ← Plan.ask (.Commit rcm gd pkd (part plaintext 12 8))
    Plan.require (commitment == cmu) .commitmentMismatch
    let derivedEpk ← Plan.ask (.Epk esk gd)
    Plan.require (derivedEpk == epk) .ephemeralKeyMismatch
    return ⟨plaintext, pkd⟩

def program : Version → Input → Plan Note
  | .v1 => planV1
  | .v2 => plan

/-- V1 authenticates the same full plaintext using the outgoing `esk` and
wire `epk`; its randomness field is a canonical, unexpanded scalar. -/
def PlaintextV1 (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  i.encCiphertext.size = 580 ∧
  p.mul (le 32 (8 * number w.esk)) n.pkd = some w.shared ∧ w.shared.size = 32 ∧
  w.kdf = hash256 kdfPersonal (w.shared ++ wire i.ephemeralKey) ∧
  w.kdf.size = 32 ∧ n.plaintext.size = 564 ∧ n.version = 1 ∧
  p.aead w.kdf (zeros 12) ByteArray.empty i.encCiphertext = some n.plaintext

def RandomnessV1 (p : Primitives) (n : Note) (w : Witness) : Prop :=
  w.rcm = part n.plaintext 20 32 ∧ number w.rcm < scalarModulus ∧
    p.diversify n.diversifier = some w.gd ∧ w.gd.size = 32

def RelatedV1 (p : Primitives) (i : Input) (n : Note) : Prop :=
  ∃ w, OutgoingClause p i n w ∧ PlaintextV1 p i n w ∧ RandomnessV1 p n w ∧
    CommitmentClause p i n w ∧ EphemeralClause p i n w

def Related (p : Primitives) : Version → Input → Note → Prop
  | .v1 => RelatedV1 p
  | .v2 => Recovery.Related p

/-- Every operation is owned. In particular either AEAD's `none` is a final
answer, never a request for provider-supplied plaintext. Expansion uses the
local executable hash, with the fixed personalization of the existing plan. -/
def answer (op : Operation) : Option ByteArray :=
  match op with
  | .Esk _ | .Rcm _ => concreteAnswer op
  | _ => op.actual localPrimitives

structure Stop where
  stage : Error
  operation : Option String
  calls : List Call
  deriving DecidableEq

def Stop.contractFailure (s : Stop) : Bool :=
  s.stage == .transcript || s.stage == .outputWidth

/-- The interpreter retains exactly the completed prefix, even when the next
operation returns an owned failure. `rev` is only an internal accumulator. -/
def execute (p : Plan α) (rev : List Call := []) : Except Stop (α × List Call) :=
  match p with
  | .done a => .ok (a, rev.reverse)
  | .failed e => .error ⟨e, none, rev.reverse⟩
  | .request op next =>
    if ¬ op.Valid then .error ⟨.transcript, some op.role, rev.reverse⟩ else
    match answer op with
    | none => .error ⟨Plan.failure op, some op.role, rev.reverse⟩
    | some b =>
      if b.size = op.width then execute (next b) (⟨op.role, op.input, b⟩ :: rev)
      else .error ⟨.transcript, some op.role, rev.reverse⟩

def recover (version : Version) (input : Input) : Except Stop (Note × List Call) :=
  execute (program version input)

end Zcash.Pools.Sapling.Recovery.Local
