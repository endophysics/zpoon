module

public import Zcash.Primitives.Groth16.Keys

@[expose] public section

namespace Zcash.Primitives.Groth16

open EthLib.Cryptography.Bls EthLib.Base Zcash.Pools.Sapling

/-- `groth16` 0.2.2 `Proof::write`, not the parameter serialization. -/
def Proof.encode (p : Proof) : ByteArray :=
  bytesOfVector (G1.compress p.a) ++ bytesOfVector (G2.compress p.b) ++
    bytesOfVector (G1.compress p.c)

/-- Raw compressed points admit the canonical infinity. The three proof
    components do not. In both cases enforce subgroup membership. -/
def compressedG1 (raw : ByteArray) : Except DecodeError G1 := do
  let bytes ← exactBytes 48 raw (fun _ => .invalidG1)
  let p ← (G1.uncompress bytes).mapError fun _ => .invalidG1
  if G1.inSubgroup p then return p else throw .subgroup

def compressedG2 (raw : ByteArray) : Except DecodeError G2 := do
  let bytes ← exactBytes 96 raw (fun _ => .invalidG2)
  let p ← (G2.uncompress bytes).mapError fun _ => .invalidG2
  if G2.inSubgroup p then return p else throw .subgroup

def decodeProof (raw : ByteArray) : Except DecodeError Proof := do
  if raw.size != 192 then throw .proofLength
  let a ← compressedG1 (raw.extract 0 48)
  if a.isInfinity then throw .infinity
  let b ← compressedG2 (raw.extract 48 144)
  if b.isInfinity then throw .infinity
  let c ← compressedG1 (raw.extract 144 192)
  if c.isInfinity then throw .infinity
  return ⟨a, b, c⟩

namespace KeyWire

def infinity (n : Nat) : ByteArray :=
  bytesOfVector ((Vector.replicate n (0 : UInt8)).setIfInBounds 0 0x40)

def encodeG1 (p : G1) : ByteArray :=
  if p.isInfinity then infinity 96 else
    let (x, y) := p.toAffine
    x.toBytesBE ++ y.toBytesBE

def encodeG2 (p : G2) : ByteArray :=
  if p.isInfinity then infinity 192 else
    let (x, y) := p.toAffine
    G2.fp2ToBytes x ++ G2.fp2ToBytes y

/-- For finite points all three flag bits must be zero. Do not mask them:
    each nonzero flag makes the first field word at least 2^381 > p. -/
def readG1 (raw : ByteArray) : Except DecodeError G1 := do
  if raw.size != 96 then throw .invalidG1
  if raw == infinity 96 then return G1.zero
  let x ← (Fp.fromBytesBE (raw.extract 0 48)).mapError fun _ => .invalidG1
  let y ← (Fp.fromBytesBE (raw.extract 48 96)).mapError fun _ => .invalidG1
  if !(y * y).beq (x * x * x + Fp.ofNat 4) then throw .invalidG1
  let p : G1 := ⟨x, y, Fp.one⟩
  if G1.inSubgroup p then return p else throw .subgroup

def readFp2 (raw : ByteArray) : Except DecodeError Fp2 := do
  if raw.size != 96 then throw .invalidG2
  let c1 ← (Fp.fromBytesBE (raw.extract 0 48)).mapError fun _ => .invalidG2
  let c0 ← (Fp.fromBytesBE (raw.extract 48 96)).mapError fun _ => .invalidG2
  return ⟨c0, c1⟩

def readG2 (raw : ByteArray) : Except DecodeError G2 := do
  if raw.size != 192 then throw .invalidG2
  if raw == infinity 192 then return G2.zero
  let x ← readFp2 (raw.extract 0 96)
  let y ← readFp2 (raw.extract 96 192)
  if !(y * y).beq (x * x * x + G2.bTwist) then throw .invalidG2
  let p : G2 := ⟨x, y, Fp2.one⟩
  if G2.inSubgroup p then return p else throw .subgroup

def countBytes (count : Nat) : ByteArray := bytesOfVector (ByteOrder.toBE 4 count)

/-- Only IC points are explicitly checked for infinity by `VerifyingKey::read`.
    Index the original buffer in place; do not copy the unconsumed suffix. -/
def readIC (raw : ByteArray) (start : Nat) : Nat → Except DecodeError (List G1)
  | 0 => .ok []
  | n + 1 => do
    let p ← readG1 (raw.extract start (start + 96))
    if p.isInfinity then throw .infinity
    let tail ← readIC raw (start + 96) n
    return p :: tail

def read (n : Nat) (raw : ByteArray) : Except DecodeError VerifyingKey := do
  if n ≥ 2^32 || raw.extract 864 868 != countBytes n then throw .icLength
  let alpha ← readG1 (raw.extract 0 96)
  let betaG1 ← readG1 (raw.extract 96 192)
  let beta ← readG2 (raw.extract 192 384)
  let gamma ← readG2 (raw.extract 384 576)
  let deltaG1 ← readG1 (raw.extract 576 672)
  let delta ← readG2 (raw.extract 672 864)
  let ic ← readIC raw 868 n
  return ⟨alpha, betaG1, beta, gamma, deltaG1, delta, ic⟩

end KeyWire

open KeyWire

def VerifyingKey.encode (key : VerifyingKey) : ByteArray :=
  key.ic.foldl (fun out p => out ++ encodeG1 p)
    (encodeG1 key.alpha ++ encodeG1 key.betaG1 ++ encodeG2 key.beta ++ encodeG2 key.gamma ++
      encodeG1 key.deltaG1 ++ encodeG2 key.delta ++ countBytes key.ic.length)

/-- A standalone VK consumes the entire buffer. `n` is the caller's expected
    IC count, not a length to allocate on the authority of untrusted bytes. -/
def decodeKey (n : Nat) (raw : ByteArray) : Except DecodeError VerifyingKey :=
  if raw.size = keySize n then KeyWire.read n raw else .error .keyLength

/-- A parameter reader intentionally leaves the proving-data suffix untouched. -/
def decodeKeyPrefix (n : Nat) (raw : ByteArray) : Except DecodeError (VerifyingKey × Nat) := do
  if raw.size < keySize n then throw .keyLength
  let key ← KeyWire.read n raw
  return (key, keySize n)

/-- The witness is an equality at these immutable bytes. Neither a digest nor
    the expected length by itself can certify an arbitrary key for a role. -/
structure SelectedKey (k : SaplingCircuitKind) where
  key : VerifyingKey
  decoded : decodeKey (k.arity + 1) (selectedBytes k) = .ok key

def selectedKey (k : SaplingCircuitKind) : Except DecodeError (SelectedKey k) :=
  match h : decodeKey (k.arity + 1) (selectedBytes k) with
  | .error e => .error e
  | .ok key => .ok ⟨key, h⟩

theorem selectedKey_unique {k} (x y : SelectedKey k) : x = y := by
  cases x with | mk a ha =>
    cases y with | mk b hb =>
      have : a = b := Except.ok.inj (ha.symm.trans hb)
      subst b
      rfl

end Zcash.Primitives.Groth16
