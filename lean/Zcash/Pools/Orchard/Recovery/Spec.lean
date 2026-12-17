module

public import Zcash.Pools.Orchard.Recovery.Types
public import Zcash.Pools.Orchard.WireV5.Spec
public import Zcash.Pools.Sapling
public import Zcash.Encoding.Fields.LittleEndian

@[expose] public section

namespace Zcash.Pools.Orchard.Recovery

abbrev Input := Zcash.Pools.Orchard.WireV5.Action.Value
open Zcash.Encoding.Fields

def baseModulus : Nat := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
def scalarModulus : Nat := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

def le (n : Nat) (v : Nat) : ByteArray := appendLE ByteArray.empty n v
def number (b : ByteArray) : Nat := littleEndianValue b 0 b.size
def part (b : ByteArray) (start width : Nat) : ByteArray := b.extract start (start + width)
def zeros (n : Nat) : ByteArray := le n 0
def wire (v : Zcash.Types.Hash32) : ByteArray := le 32 v.toNat

def bits (b : ByteArray) (width : Nat) : List Bool :=
  let n := number b
  (List.range width).map (fun i => (n / 2^i) % 2 == 1)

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

/-- Residual deterministic cryptographic interpretations, not a recovery oracle.
BLAKE2b-256/512 are unkeyed with the given 16-byte personalization (no truncation).
AEAD is IETF ChaCha20-Poly1305 (key, nonce, associated data, ciphertext with
tag), `none` on authentication failure. Pallas elements use canonical compressed
encodings; `decodePoint` gives affine xLE || yLE. `pointMul` takes a scalar then
a point. `hashToCurve` is the Pallas group hash. Sinsemilla hashes the given
bits in order, failing on exceptional additions. `fixedBaseMul D r` is
[r]GroupHash(D, empty); addition is complete Pallas addition and Extract is
the 32-byte x coordinate (zero on identity). No operation sees the target note. -/
structure Primitives where
  blake256 : ByteArray → ByteArray → ByteArray
  blake512 : ByteArray → ByteArray → ByteArray
  aead : ByteArray → ByteArray → ByteArray → ByteArray → Option ByteArray
  decodePoint : ByteArray → Option ByteArray
  pointMul : ByteArray → ByteArray → Option ByteArray
  hashToCurve : ByteArray → ByteArray → ByteArray
  sinsemilla : ByteArray → List Bool → Option ByteArray
  fixedBaseMul : ByteArray → ByteArray → Option ByteArray
  pointAdd : ByteArray → ByteArray → Option ByteArray
  extractX : ByteArray → Option ByteArray

/-- DiversifyHash retries the fixed empty message exactly when the first
hash-to-curve result is the identity, whose canonical encoding is zero. -/
def diversifyPrimitive (p : Primitives) (d : ByteArray) : ByteArray :=
  let point := p.hashToCurve "z.cash:Orchard-gd".toUTF8 d
  if point == zeros 32 then p.hashToCurve "z.cash:Orchard-gd".toUTF8 ByteArray.empty
  else point

def commitBits (gd pkd value rho psi : ByteArray) : List Bool :=
  bits gd 256 ++ bits pkd 256 ++ bits value 64 ++ bits rho 255 ++ bits psi 255

def commitPrimitive (p : Primitives) (rcm gd pkd value rho psi : ByteArray) : Option ByteArray := do
  let h ← p.sinsemilla "z.cash:Orchard-NoteCommit-M".toUTF8 (commitBits gd pkd value rho psi)
  let r ← p.fixedBaseMul "z.cash:Orchard-NoteCommit-r".toUTF8 rcm
  let c ← p.pointAdd h r
  p.extractX c

/-- Typed primitive requests expose their byte domains without parsing a
transport echo back into cryptographic arguments. -/
inductive Operation where
  | Ock (cv cmx epk : ByteArray)
  | Out (key ciphertext : ByteArray)
  | Pkd (encoded : ByteArray)
  | Shared (esk pkd : ByteArray)
  | Kdf (shared epk : ByteArray)
  | Note (key ciphertext : ByteArray)
  | Esk (seed rho : ByteArray)
  | Gd (d : ByteArray)
  | Psi (seed rho : ByteArray)
  | Rcm (seed gd pkd value rho psi : ByteArray)
  | Commit (rcm gd pkd value rho psi : ByteArray)
  | Epk (esk gd : ByteArray)

def Operation.role : Operation → String
  | .Ock .. => "ock" | .Out .. => "out" | .Pkd .. => "pkd"
  | .Shared .. => "shared" | .Kdf .. => "kdf" | .Note .. => "note"
  | .Esk .. => "esk" | .Gd .. => "gd" | .Psi .. => "psi"
  | .Rcm .. => "rcm" | .Commit .. => "commit" | .Epk .. => "epk"

def Operation.input : Operation → ByteArray
  | .Ock cv cmx eph => "Zcash_Orchardock".toUTF8 ++ zeros 32 ++ cv ++ cmx ++ eph
  | .Out key c | .Note key c => key ++ zeros 12 ++ c
  | .Pkd encoded => encoded
  | .Shared esk pkd | .Epk esk pkd => esk ++ pkd
  | .Kdf shared eph => "Zcash_OrchardKDF".toUTF8 ++ shared ++ eph
  | .Esk seed rho => "Zcash_ExpandSeed".toUTF8 ++ seed ++ ByteArray.empty.push 4 ++ rho
  | .Gd d => "z.cash:Orchard-gd".toUTF8 ++ d
  | .Psi seed rho => "Zcash_ExpandSeed".toUTF8 ++ seed ++ ByteArray.empty.push 9 ++ rho
  | .Rcm seed gd pkd value rho psi =>
      "Zcash_ExpandSeed".toUTF8 ++ seed ++ ByteArray.empty.push 11 ++ gd ++ pkd ++ value ++ rho ++ psi
  | .Commit rcm gd pkd value rho psi =>
      "z.cash:Orchard-NoteCommit".toUTF8 ++ rcm ++ gd ++ pkd ++ value ++ rho ++ psi

/-- Fixed source domains make the request encoding injective in its component
partition; malformed, variably partitioned interpretations are excluded. -/
def Operation.Valid : Operation → Prop
  | .Ock cv cmx epk => cv.size = 32 ∧ cmx.size = 32 ∧ epk.size = 32
  | .Out key c => key.size = 32 ∧ c.size = 80
  | .Note key c => key.size = 32 ∧ c.size = 580
  | .Pkd encoded => encoded.size = 32
  | .Shared esk pkd | .Epk esk pkd => esk.size = 32 ∧ pkd.size = 32
  | .Kdf shared epk => shared.size = 32 ∧ epk.size = 32
  | .Esk seed rho | .Psi seed rho => seed.size = 32 ∧ rho.size = 32
  | .Gd d => d.size = 11
  | .Rcm seed gd pkd value rho psi =>
      seed.size = 32 ∧ gd.size = 32 ∧ pkd.size = 32 ∧ value.size = 8 ∧
        rho.size = 32 ∧ psi.size = 32
  | .Commit rcm gd pkd value rho psi =>
      rcm.size = 32 ∧ gd.size = 32 ∧ pkd.size = 32 ∧ value.size = 8 ∧
        rho.size = 32 ∧ psi.size = 32

instance (op : Operation) : Decidable op.Valid := by
  cases op <;> unfold Operation.Valid <;> infer_instance

def Operation.width : Operation → Nat
  | .Out .. | .Pkd .. | .Esk .. | .Psi .. | .Rcm .. => 64
  | .Note .. => 564
  | _ => 32

def Operation.eval (op : Operation) (p : Primitives) : Option ByteArray :=
  match op with
  | .Ock cv cmx eph => some (p.blake256 "Zcash_Orchardock".toUTF8 (zeros 32 ++ cv ++ cmx ++ eph))
  | .Out key c | .Note key c => p.aead key (zeros 12) ByteArray.empty c
  | .Pkd encoded => p.decodePoint encoded
  | .Shared esk pkd | .Epk esk pkd => p.pointMul esk pkd
  | .Kdf shared eph => some (p.blake256 "Zcash_OrchardKDF".toUTF8 (shared ++ eph))
  | .Esk seed rho => some (p.blake512 "Zcash_ExpandSeed".toUTF8 (seed ++ ByteArray.empty.push 4 ++ rho))
  | .Gd d => some (diversifyPrimitive p d)
  | .Psi seed rho => some (p.blake512 "Zcash_ExpandSeed".toUTF8 (seed ++ ByteArray.empty.push 9 ++ rho))
  | .Rcm seed gd pkd value rho psi =>
      some (p.blake512 "Zcash_ExpandSeed".toUTF8 (seed ++ ByteArray.empty.push 11 ++ gd ++ pkd ++ value ++ rho ++ psi))
  | .Commit rcm gd pkd value rho psi => commitPrimitive p rcm gd pkd value rho psi

def Meaning (p : Primitives) (c : Call) : Prop :=
  ∀ op : Operation, op.Valid → c.role = op.role → c.input = op.input → op.eval p = some c.output

def Truthful (p : Primitives) (calls : List Call) : Prop := ∀ c ∈ calls, Meaning p c

/-- Canonical nonidentity Pallas point encoding with its affine decode. -/
def validPoint (encoded affine : ByteArray) : Bool := Id.run do
  let x := number (part affine 0 32)
  let y := number (part affine 32 32)
  return encoded != zeros 32 && x < baseModulus && y < baseModulus &&
    (y*y) % baseModulus == (x*x*x + 5) % baseModulus &&
    encoded == le 32 (x + (y % 2) * 2^255)

/-- Intermediate mathematical witnesses, not provider-supplied summaries. -/
structure Witness where
  outgoing : ByteArray
  ock : ByteArray
  esk : ByteArray
  affine : ByteArray
  shared : ByteArray
  kdf : ByteArray
  gd : ByteArray
  psi : ByteArray
  rcm : ByteArray

def OutgoingClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  i.outCiphertext.size = 80 ∧
  w.ock = p.blake256 "Zcash_Orchardock".toUTF8
    (zeros 32 ++ wire i.cv ++ wire i.cmx ++ wire i.ephemeralKey) ∧
  w.ock.size = 32 ∧ w.outgoing.size = 64 ∧
  p.aead w.ock (zeros 12) ByteArray.empty i.outCiphertext = some w.outgoing ∧
  n.pkd = part w.outgoing 0 32 ∧ w.esk = part w.outgoing 32 32 ∧
  0 < number w.esk ∧ number w.esk < scalarModulus ∧
  p.decodePoint n.pkd = some w.affine ∧ w.affine.size = 64 ∧
  validPoint n.pkd w.affine = true

def PlaintextClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  i.encCiphertext.size = 580 ∧
  p.pointMul w.esk n.pkd = some w.shared ∧ w.shared.size = 32 ∧
  w.kdf = p.blake256 "Zcash_OrchardKDF".toUTF8 (w.shared ++ wire i.ephemeralKey) ∧
  w.kdf.size = 32 ∧ n.plaintext.size = 564 ∧ n.version = 3 ∧
  p.aead w.kdf (zeros 12) ByteArray.empty i.encCiphertext = some n.plaintext

def SeedClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  ∃ eskHash psiHash rcmHash,
    eskHash = p.blake512 "Zcash_ExpandSeed".toUTF8 (n.seed ++ ByteArray.empty.push 4 ++ wire i.nullifier) ∧
    eskHash.size = 64 ∧ le 32 (number eskHash % scalarModulus) = w.esk ∧
    diversifyPrimitive p n.diversifier = w.gd ∧ w.gd.size = 32 ∧
    psiHash = p.blake512 "Zcash_ExpandSeed".toUTF8 (n.seed ++ ByteArray.empty.push 9 ++ wire i.nullifier) ∧
    psiHash.size = 64 ∧ w.psi = le 32 (number psiHash % baseModulus) ∧
    rcmHash = p.blake512 "Zcash_ExpandSeed".toUTF8
      (n.seed ++ ByteArray.empty.push 11 ++ w.gd ++ n.pkd ++ n.valueBytes ++ wire i.nullifier ++ w.psi) ∧
    rcmHash.size = 64 ∧ w.rcm = le 32 (number rcmHash % scalarModulus)

def CommitmentClause (p : Primitives) (i : Input) (n : Note) (w : Witness) : Prop :=
  commitPrimitive p w.rcm w.gd n.pkd n.valueBytes (wire i.nullifier) w.psi = some (wire i.cmx)

def EphemeralClause (p : Primitives) (i : Input) (_n : Note) (w : Witness) : Prop :=
  p.pointMul w.esk w.gd = some (wire i.ephemeralKey)

/-- Independent Ironwood recovery relation, stated by cryptographic stages. -/
def Related (p : Primitives) (input : Input) (note : Note) : Prop :=
  ∃ w, OutgoingClause p input note w ∧ PlaintextClause p input note w ∧
    SeedClause p input note w ∧ CommitmentClause p input note w ∧
    EphemeralClause p input note w

end Zcash.Pools.Orchard.Recovery
