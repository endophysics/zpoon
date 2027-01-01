module

public import Zcash.Primitives.PHGR.Curve
public import Zcash.Primitives.EthLib.Base.ByteOrder
public import Zcash.Primitives.EthLib.Base.Bytes
import Zcash.Primitives.EthLib.Base.Proofs.ByteOrder

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Base EthLib.Base.ByteOrder

inductive DecodeError where
  | length
  | tag
  | coordinate
  | curve
  | subgroup
  deriving DecidableEq, Repr

def proofSize : Nat := 296

structure RawPoint where
  tag : UInt8
  coordinate : Nat
  deriving DecidableEq

def pointTag (base : UInt8) (sign : Bool) : UInt8 :=
  if sign then base + 1 else base

/-- Read the tag and the entire unsigned big-endian coordinate, without field conversion. -/
def RawPoint.read (bytes : ByteArray) (start width : Nat) : RawPoint :=
  ⟨bytes[start]!, ofBE (bytes.extract (start + 1) (start + 1 + width)).data.toList⟩

/-- The fixed-width digits have a unique representation even when the first digit is zero. -/
theorem RawPoint.coordinateBytes (bytes : ByteArray) {start width : Nat}
    (bound : start + 1 + width ≤ bytes.size) :
    (toBE width (RawPoint.read bytes start width).coordinate).toList =
      (bytes.extract (start + 1) (start + 1 + width)).data.toList := by
  apply toList_toBE_ofBE_of_length
  simp [ByteArray.size_data]
  omega

def RawPoint.encode (raw : RawPoint) (width : Nat) : ByteArray :=
  ByteArray.empty.push raw.tag ++ bytesOfVector (toBE width raw.coordinate)

theorem RawPoint.encode_read (bytes : ByteArray) {start width : Nat}
    (bound : start + 1 + width ≤ bytes.size) :
    (RawPoint.read bytes start width).encode width = bytes.extract start (start + 1 + width) := by
  have tag : ByteArray.empty.push bytes[start]! = bytes.extract start (start + 1) := by
    apply ByteArray.ext
    apply Array.ext
    · change 1 = (bytes.extract start (start + 1)).size
      rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]
      omega
    · intro i hi _
      have : i = 0 := by change i < 1 at hi; omega
      subst i
      change bytes[start]! = (bytes.extract start (start + 1))[0]
      rw [ByteArray.getElem_extract]
      exact getElem!_pos bytes start (by omega)
  have coord : bytesOfVector (toBE width (RawPoint.read bytes start width).coordinate) =
      bytes.extract (start + 1) (start + 1 + width) := by
    apply ByteArray.ext
    exact Array.toList_inj.mp (RawPoint.coordinateBytes bytes bound)
  unfold RawPoint.encode
  rw [show (RawPoint.read bytes start width).tag = bytes[start]! from rfl, tag, coord,
    ← ByteArray.extract_eq_extract_append_extract (start + 1) (by omega) (by omega)]

structure RawProof where
  a : RawPoint
  aPrime : RawPoint
  b : RawPoint
  bPrime : RawPoint
  c : RawPoint
  cPrime : RawPoint
  k : RawPoint
  h : RawPoint
  deriving DecidableEq

/-- Unchecked field locations; use `parseProof` to enforce the standalone wire length. -/
def RawProof.ofWire (bytes : ByteArray) : RawProof :=
  ⟨.read bytes 0 32, .read bytes 33 32, .read bytes 66 64, .read bytes 131 32,
    .read bytes 164 32, .read bytes 197 32, .read bytes 230 32, .read bytes 263 32⟩

def RawProof.encode (raw : RawProof) : ByteArray :=
  raw.a.encode 32 ++ raw.aPrime.encode 32 ++ raw.b.encode 64 ++ raw.bPrime.encode 32 ++
    raw.c.encode 32 ++ raw.cPrime.encode 32 ++ raw.k.encode 32 ++ raw.h.encode 32

theorem RawProof.ofWire_encode (bytes : ByteArray) (size : bytes.size = proofSize) :
    (RawProof.ofWire bytes).encode = bytes := by
  have hs : bytes.size = 296 := size
  simp only [RawProof.ofWire, RawProof.encode,
    RawPoint.encode_read bytes (start := 0) (width := 32) (by omega),
    RawPoint.encode_read bytes (start := 33) (width := 32) (by omega),
    RawPoint.encode_read bytes (start := 66) (width := 64) (by omega),
    RawPoint.encode_read bytes (start := 131) (width := 32) (by omega),
    RawPoint.encode_read bytes (start := 164) (width := 32) (by omega),
    RawPoint.encode_read bytes (start := 197) (width := 32) (by omega),
    RawPoint.encode_read bytes (start := 230) (width := 32) (by omega),
    RawPoint.encode_read bytes (start := 263) (width := 32) (by omega)]
  simp only [Nat.reduceAdd]
  rw [← ByteArray.extract_eq_extract_append_extract (i := 0) (k := 66) 33 (by decide) (by decide),
    ← ByteArray.extract_eq_extract_append_extract (i := 0) (k := 131) 66 (by decide) (by decide),
    ← ByteArray.extract_eq_extract_append_extract (i := 0) (k := 164) 131 (by decide) (by decide),
    ← ByteArray.extract_eq_extract_append_extract (i := 0) (k := 197) 164 (by decide) (by decide),
    ← ByteArray.extract_eq_extract_append_extract (i := 0) (k := 230) 197 (by decide) (by decide),
    ← ByteArray.extract_eq_extract_append_extract (i := 0) (k := 263) 230 (by decide) (by decide),
    ← ByteArray.extract_eq_extract_append_extract (i := 0) (k := 296) 263 (by decide) (by decide),
    ← hs, ByteArray.extract_zero_size]

def parseProof (bytes : ByteArray) :
    Except DecodeError {raw : RawProof // bytes.size = proofSize ∧ raw = RawProof.ofWire bytes} :=
  if length : bytes.size = proofSize then .ok ⟨RawProof.ofWire bytes, length, rfl⟩ else .error .length

structure Proof where
  a : G1
  aPrime : G1
  b : G2
  bPrime : G1
  c : G1
  cPrime : G1
  k : G1
  h : G1

/-- PHGR proof points in G1 have no infinity encoding. Every rational point on
this curve is in the prime-order group; there is no separate G1 order test. -/
def RawPoint.RepresentsG1 (raw : RawPoint) (point : G1) : Prop :=
  ∃ x y, point = .point x y ∧ raw.coordinate < q ∧ x.toNat = raw.coordinate ∧
    raw.tag = pointTag 2 (G1.sign y) ∧ G1.OnCurve point

/-- For B, the integer is `im*q + re` (not two 32-byte coordinates).
The SORT sign is the comparison with the negative in this same representation. -/
def RawPoint.RepresentsG2 (raw : RawPoint) (point : G2) : Prop :=
  ∃ x y, point = .point x y ∧ raw.coordinate < q * q ∧
    x.im.toNat * q + x.re.toNat = raw.coordinate ∧ raw.tag = pointTag 10 (G2.sign y) ∧
    G2.OnCurve point ∧ G2.InSubgroup point

def RawPoint.admitG1 (raw : RawPoint) : Except DecodeError {p : G1 // raw.RepresentsG1 p} := do
  let sign := raw.tag == 3
  if tag : raw.tag = pointTag 2 sign then
    if range : raw.coordinate < q then
      let x := Fq.ofNat raw.coordinate
      match h : G1.recoverY x sign with
      | none => throw .curve
      | some y =>
        let spec := G1.recoverY_spec h
        return ⟨.point x y, x, y, rfl, range, Fq.toNat_ofNat_lt _ range,
          by rw [spec.2]; exact tag, spec.1⟩
    else throw .coordinate
  else throw .tag

def RawPoint.admitG2 (raw : RawPoint) : Except DecodeError {p : G2 // raw.RepresentsG2 p} := do
  let sign := raw.tag == 11
  if tag : raw.tag = pointTag 10 sign then
    if range : raw.coordinate < q * q then
      let x : Fq2 := ⟨Fq.ofNat (raw.coordinate % q), Fq.ofNat (raw.coordinate / q)⟩
      match h : G2.recoverY x sign with
      | none => throw .curve
      | some y =>
        let p : G2 := .point x y
        if subgroup : G2.mul r p = .infinity then
          have re : raw.coordinate % q < q := Nat.mod_lt _ (by decide)
          have im : raw.coordinate / q < q := Nat.div_lt_of_lt_mul range
          have coord : x.im.toNat * q + x.re.toNat = raw.coordinate := by
            change (Fq.ofNat (raw.coordinate / q)).toNat * q +
              (Fq.ofNat (raw.coordinate % q)).toNat = raw.coordinate
            rw [Fq.toNat_ofNat_lt _ im, Fq.toNat_ofNat_lt _ re, Nat.mul_comm, Nat.add_comm]
            exact Nat.mod_add_div _ _
          let spec := G2.recoverY_spec h
          return ⟨p, x, y, rfl, range, coord, by rw [spec.2]; exact tag,
            spec.1, ⟨spec.1, subgroup⟩⟩
        else throw .subgroup
    else throw .coordinate
  else throw .tag

structure RawProof.Represents (raw : RawProof) (proof : Proof) : Prop where
  a : raw.a.RepresentsG1 proof.a
  aPrime : raw.aPrime.RepresentsG1 proof.aPrime
  b : raw.b.RepresentsG2 proof.b
  bPrime : raw.bPrime.RepresentsG1 proof.bPrime
  c : raw.c.RepresentsG1 proof.c
  cPrime : raw.cPrime.RepresentsG1 proof.cPrime
  k : raw.k.RepresentsG1 proof.k
  h : raw.h.RepresentsG1 proof.h

def RawProof.admit (raw : RawProof) : Except DecodeError {p : Proof // raw.Represents p} := do
  let a ← raw.a.admitG1
  let aPrime ← raw.aPrime.admitG1
  let b ← raw.b.admitG2
  let bPrime ← raw.bPrime.admitG1
  let c ← raw.c.admitG1
  let cPrime ← raw.cPrime.admitG1
  let k ← raw.k.admitG1
  let h ← raw.h.admitG1
  return ⟨⟨a.val, aPrime.val, b.val, bPrime.val, c.val, cPrime.val, k.val, h.val⟩,
    a.property, aPrime.property, b.property, bPrime.property, c.property, cPrime.property,
    k.property, h.property⟩

/-- A proof admitted from all and only the original bytes. Each field's `Represents`
property gives the exact unchanged tag and coordinate; `RawPoint.coordinateBytes`
recovers the original coordinate bytes at its fixed position. -/
structure AdmittedProof (bytes : ByteArray) where
  point : Proof
  size : bytes.size = proofSize
  represents : (RawProof.ofWire bytes).Represents point

theorem AdmittedProof.exactBytes {bytes : ByteArray} (proof : AdmittedProof bytes) :
    (RawProof.ofWire bytes).encode = bytes :=
  RawProof.ofWire_encode bytes proof.size

def decodeProof (bytes : ByteArray) : Except DecodeError (AdmittedProof bytes) := do
  let raw ← parseProof bytes
  let point ← raw.val.admit
  return ⟨point.val, raw.property.1,
    Eq.mp (congrArg (fun parsed => parsed.Represents point.val) raw.property.2) point.property⟩

end Zcash.Primitives.PHGR
