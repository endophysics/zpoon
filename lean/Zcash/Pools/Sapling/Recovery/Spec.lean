module
import all Init.Data.String.Defs

public import Zcash.Pools.Sapling.Recovery.Types
public import Zcash.Pools.Sapling.WireV5.Spec
public import Zcash.Pools.Sapling
public import Zcash.Primitives.Blake2b256.Model

@[expose] public section

namespace Zcash.Pools.Sapling.Recovery

open Zcash.Encoding.Fields
abbrev Input := Zcash.Pools.Sapling.WireV5.Output.Value

def scalarModulus : Nat := 0x0e7db4ea6533afa906673b0101343b00a6682093ccc81082d0970e5ed6f72cb7
def le (n v : Nat) : ByteArray := appendLE ByteArray.empty n v
def number (b : ByteArray) : Nat := littleEndianValue b 0 b.size
def part (b : ByteArray) (start width : Nat) : ByteArray := b.extract start (start + width)
def zeros (n : Nat) : ByteArray := le n 0
def wire (v : Zcash.Types.Hash32) : ByteArray := le 32 v.toNat

structure Note where
  plaintext : ByteArray
  pkd : ByteArray
  deriving DecidableEq, BEq

def Note.diversifier (n : Note) : ByteArray := part n.plaintext 1 11
def Note.valueBytes (n : Note) : ByteArray := part n.plaintext 12 8
def Note.value (n : Note) : Nat := number n.valueBytes
def Note.seed (n : Note) : ByteArray := part n.plaintext 20 32
def Note.memo (n : Note) : ByteArray := part n.plaintext 52 512
def Note.version (n : Note) : Nat := n.plaintext[0]!.toNat
def Note.project (n : Note) (index : Nat) : Zcash.Validation.Historical.RecoveredOutput :=
  ⟨index, n.diversifier ++ n.pkd, Int.ofNat n.value, n.version⟩

/-- `blake512` is full BLAKE2b-512 with a separate 16-byte personalization.
`aead` is IETF ChaCha20-Poly1305 decryption, including its authentication tag.
`pkd` decodes a Jubjub point, rejects identity and points outside the prime
subgroup, and returns its canonical compressed encoding. `mul` multiplies
the decoded point by the little-endian integer scalar, returning its compressed
encoding. `diversify` is Sapling DiversifyHash and fails on its exceptional
result. `commit` computes Sapling NoteCommit: PedersenHash of the 64
little-endian value bits followed by the 256 bits of each compressed gd and
pkd, adds the fixed randomness-base multiple of the reduced rcm, then extracts
and encodes the u-coordinate. These are granular interpretations, not a
whole-output validity oracle. -/
structure Primitives where
  blake512 : ByteArray → ByteArray → ByteArray
  aead : ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray
  pkd : ByteArray → Option ByteArray
  mul : ByteArray → ByteArray → Option ByteArray
  diversify : ByteArray → Option ByteArray
  commit : ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray

def ockPersonal : Zcash.Primitives.Blake2b256.Personalization := ⟨"Zcash_Derive_ock".toUTF8, by decide +kernel⟩
def kdfPersonal : Zcash.Primitives.Blake2b256.Personalization := ⟨"Zcash_SaplingKDF".toUTF8, by decide +kernel⟩
def hash256 (p : Zcash.Primitives.Blake2b256.Personalization) (msg : ByteArray) : ByteArray :=
  (Zcash.Primitives.Blake2b256.Model.hash p msg).val

inductive Operation where
  | Ock (cv cmu epk : ByteArray)
  | Out (key ciphertext : ByteArray)
  | Pkd (encoded : ByteArray)
  | Shared (scalar pkd : ByteArray)
  | Kdf (shared epk : ByteArray)
  | Note (key ciphertext : ByteArray)
  | Esk (seed : ByteArray)
  | Rcm (seed : ByteArray)
  | Gd (d : ByteArray)
  | Commit (rcm gd pkd value : ByteArray)
  | Epk (scalar gd : ByteArray)

def Operation.role : Operation → String
  | .Ock .. => "ock" | .Out .. => "out" | .Pkd .. => "pkd"
  | .Shared .. => "shared" | .Kdf .. => "kdf" | .Note .. => "note"
  | .Esk .. => "esk" | .Rcm .. => "rcm" | .Gd .. => "gd"
  | .Commit .. => "commit" | .Epk .. => "epk"

def Operation.input : Operation → ByteArray
  | .Ock cv cmu epk => "Zcash_Derive_ock".toUTF8 ++ zeros 32 ++ cv ++ cmu ++ epk
  | .Out key c | .Note key c => key ++ zeros 12 ++ c
  | .Pkd encoded => encoded
  | .Shared s p | .Epk s p => s ++ p
  | .Kdf shared epk => "Zcash_SaplingKDF".toUTF8 ++ shared ++ epk
  | .Esk seed => "Zcash_ExpandSeed".toUTF8 ++ seed ++ ByteArray.empty.push 5
  | .Rcm seed => "Zcash_ExpandSeed".toUTF8 ++ seed ++ ByteArray.empty.push 4
  | .Gd d => d
  | .Commit r gd pkd v => r ++ gd ++ pkd ++ v

def Operation.Valid : Operation → Prop
  | .Ock cv cmu epk => cv.size = 32 ∧ cmu.size = 32 ∧ epk.size = 32
  | .Out k c => k.size = 32 ∧ c.size = 80
  | .Note k c => k.size = 32 ∧ c.size = 580
  | .Pkd p => p.size = 32
  | .Shared s p | .Epk s p => s.size = 32 ∧ p.size = 32
  | .Kdf s e => s.size = 32 ∧ e.size = 32
  | .Esk s | .Rcm s => s.size = 32
  | .Gd d => d.size = 11
  | .Commit r g p v => r.size = 32 ∧ g.size = 32 ∧ p.size = 32 ∧ v.size = 8

instance (op : Operation) : Decidable op.Valid := by
  cases op <;> unfold Operation.Valid <;> infer_instance

def Operation.width : Operation → Nat
  | .Out .. | .Esk .. | .Rcm .. => 64
  | .Note .. => 564
  | _ => 32

def Operation.eval (op : Operation) (p : Primitives) : Option ByteArray :=
  match op with
  | .Ock cv cmu epk => some (hash256 ockPersonal (zeros 32 ++ cv ++ cmu ++ epk))
  | .Out k c | .Note k c => p.aead k (zeros 12) ByteArray.empty c
  | .Pkd b => p.pkd b
  | .Shared s q | .Epk s q => p.mul s q
  | .Kdf s e => some (hash256 kdfPersonal (s ++ e))
  | .Esk s => some (p.blake512 "Zcash_ExpandSeed".toUTF8 (s ++ ByteArray.empty.push 5))
  | .Rcm s => some (p.blake512 "Zcash_ExpandSeed".toUTF8 (s ++ ByteArray.empty.push 4))
  | .Gd d => p.diversify d
  | .Commit r g q v => p.commit r g q v

def Operation.external : Operation → Bool
  | .Ock .. | .Kdf .. => false
  | _ => true

def Meaning (p : Primitives) (c : Call) : Prop :=
  ∀ op : Operation, op.external = true → op.Valid → c.role = op.role →
    c.input = op.input → op.eval p = some c.output
def Truthful (p : Primitives) (calls : List Call) : Prop := ∀ c ∈ calls, Meaning p c

structure Witness where
  outgoing : ByteArray
  ock : ByteArray
  esk : ByteArray
  shared : ByteArray
  kdf : ByteArray
  gd : ByteArray
  rcm : ByteArray

def OutgoingClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  i.outCiphertext.size = 80 ∧
  w.ock = hash256 ockPersonal (zeros 32 ++ wire i.cv ++ wire i.cmu ++ wire i.ephemeralKey) ∧
  w.ock.size = 32 ∧ w.outgoing.size = 64 ∧
  p.aead w.ock (zeros 12) ByteArray.empty i.outCiphertext = some w.outgoing ∧
  n.pkd = part w.outgoing 0 32 ∧ w.esk = part w.outgoing 32 32 ∧
  number w.esk < scalarModulus ∧ p.pkd n.pkd = some n.pkd

def PlaintextClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  i.encCiphertext.size = 580 ∧
  p.mul (le 32 (8 * number w.esk)) n.pkd = some w.shared ∧ w.shared.size = 32 ∧
  w.kdf = hash256 kdfPersonal (w.shared ++ wire i.ephemeralKey) ∧
  w.kdf.size = 32 ∧ n.plaintext.size = 564 ∧ n.version = 2 ∧
  p.aead w.kdf (zeros 12) ByteArray.empty i.encCiphertext = some n.plaintext

def SeedClause (p : Primitives) (_i : Input) (n : Note) (w : Witness) : Prop :=
  ∃ eh rh, eh = p.blake512 "Zcash_ExpandSeed".toUTF8 (n.seed ++ ByteArray.empty.push 5) ∧
    eh.size = 64 ∧ le 32 (number eh % scalarModulus) = w.esk ∧
    rh = p.blake512 "Zcash_ExpandSeed".toUTF8 (n.seed ++ ByteArray.empty.push 4) ∧
    rh.size = 64 ∧ w.rcm = le 32 (number rh % scalarModulus) ∧
    p.diversify n.diversifier = some w.gd ∧ w.gd.size = 32

def CommitmentClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  p.commit w.rcm w.gd n.pkd n.valueBytes = some (wire i.cmu)
def EphemeralClause (p : Primitives) (i : Input) (_n : Note) (w : Witness) : Prop :=
  p.mul w.esk w.gd = some (wire i.ephemeralKey)
def Related (p : Primitives) (input : Input) (note : Note) : Prop :=
  ∃ w, OutgoingClause p input note w ∧ PlaintextClause p input note w ∧
    SeedClause p input note w ∧ CommitmentClause p input note w ∧ EphemeralClause p input note w

end Zcash.Pools.Sapling.Recovery
