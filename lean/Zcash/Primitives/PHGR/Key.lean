module

public import Zcash.Primitives.PHGR.Encoding
public import Zcash.Primitives.PHGR.SelectedBytes
public import Zcash.Primitives.Sha256.Exec

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Base

inductive CheckError where
  | keyIdentity
  | keyLength
  | keyLayout
  | keyPoint
  | proof (error : DecodeError)
  | arity
  | scalar
  | commitmentA
  | commitmentB
  | commitmentC
  | divisibility
  | consistency
  deriving DecidableEq, Repr

def phgrArity : Nat := 9

def keySha256 : ByteArray :=
  bytesOfVector (ByteOrder.toBE 32 0x4bd498dae0aacfd8e98dc306338d017d9c08dd0918ead18172bd0aec2fc5df82)

structure VerifyingKey where
  alphaA : G2
  alphaB : G1
  alphaC : G2
  gamma : G2
  gammaBeta1 : G1
  gammaBeta2 : G2
  rCZ : G2
  icBase : G1
  ic : List G1

/-- The selected `BINARY_OUTPUT`, `MONTGOMERY_OUTPUT` and `NO_PT_COMPRESSION`
stream uses four little-endian 64-bit limbs per Fq coefficient. Its Montgomery
radix is 2^256. This is not the compressed transaction proof codec. -/
def montgomeryWord (bytes : ByteArray) (start : Nat) : Nat :=
  ByteOrder.ofLE (bytes.extract start (start + 32)).data.toVector

def montgomeryInv : Nat :=
  20988524275117001072002809824448087578619730785600314334253784976379291040311

theorem montgomeryInv_correct : ((2 : Nat)^256 * montgomeryInv) % q = 1 := by decide

def MontgomeryCoordinate (bytes : ByteArray) (start : Nat) (v : Fq) : Prop :=
  montgomeryWord bytes start < q ∧ v.toNat = (montgomeryWord bytes start * montgomeryInv) % q

/-- Re-encoding a decoded coordinate in the original Montgomery radix yields
the original integer; the range check rules out a different residue encoding. -/
theorem MontgomeryCoordinate.originalWord {bytes start v} (h : MontgomeryCoordinate bytes start v) :
    (v.toNat * 2^256) % q = montgomeryWord bytes start := by
  rw [h.2, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm montgomeryInv, ← Nat.mul_mod_mod,
    montgomeryInv_correct, Nat.mul_one, Nat.mod_eq_of_lt h.1]

def readKeyCoordinate (bytes : ByteArray) (start : Nat) :
    Except CheckError {v : Fq // MontgomeryCoordinate bytes start v} :=
  let word := montgomeryWord bytes start
  if h : word < q then
    let n := (word * montgomeryInv) % q
    .ok ⟨Fq.ofNat n, h, Fq.toNat_ofNat_lt n (Nat.mod_lt _ (by decide))⟩
  else .error .keyPoint

/-- Every point of this particular key has the ASCII non-infinity marker '0'. -/
def KeyG1At (bytes : ByteArray) (start : Nat) (p : G1) : Prop :=
  ∃ x y, p = .point x y ∧ bytes[start]! = 48 ∧
    MontgomeryCoordinate bytes (start + 1) x ∧ MontgomeryCoordinate bytes (start + 33) y ∧
    G1.OnCurve p

/-- The two Fq2 coefficients are serialized real-first, independently for x and y. -/
def KeyG2At (bytes : ByteArray) (start : Nat) (p : G2) : Prop :=
  ∃ x y, p = .point x y ∧ bytes[start]! = 48 ∧
    MontgomeryCoordinate bytes (start + 1) x.re ∧ MontgomeryCoordinate bytes (start + 33) x.im ∧
    MontgomeryCoordinate bytes (start + 65) y.re ∧ MontgomeryCoordinate bytes (start + 97) y.im ∧
    G2.OnCurve p ∧ G2.InSubgroup p

def readKeyG1 (bytes : ByteArray) (start : Nat) :
    Except CheckError {p : G1 // KeyG1At bytes start p} := do
  if flag : bytes[start]! = 48 then
    let x ← readKeyCoordinate bytes (start + 1)
    let y ← readKeyCoordinate bytes (start + 33)
    let p : G1 := .point x.val y.val
    if curve : G1.onCurve p = true then
      return ⟨p, x.val, y.val, rfl, flag, x.property, y.property, (G1.onCurve_eq_true p).mp curve⟩
    else throw .keyPoint
  else throw .keyPoint

def readKeyG2 (bytes : ByteArray) (start : Nat) :
    Except CheckError {p : G2 // KeyG2At bytes start p} := do
  if flag : bytes[start]! = 48 then
    let a ← readKeyCoordinate bytes (start + 1)
    let b ← readKeyCoordinate bytes (start + 33)
    let c ← readKeyCoordinate bytes (start + 65)
    let d ← readKeyCoordinate bytes (start + 97)
    let x : Fq2 := ⟨a.val, b.val⟩
    let y : Fq2 := ⟨c.val, d.val⟩
    let p : G2 := .point x y
    if subgroup : G2.inSubgroup p = true then
      let valid := (G2.inSubgroup_eq_true p).mp subgroup
      return ⟨p, x, y, rfl, flag, a.property, b.property, c.property, d.property, valid.1, valid⟩
    else throw .keyPoint
  else throw .keyPoint

/-- Ordered correspondence between the dense query and its serialized values. -/
inductive KeyQueryAt (bytes : ByteArray) : Nat → List G1 → Prop where
  | nil (start : Nat) : KeyQueryAt bytes start []
  | cons {start : Nat} {point : G1} {tail : List G1} :
      KeyG1At bytes start point → KeyQueryAt bytes (start + 65) tail →
        KeyQueryAt bytes start (point :: tail)

def readKeyQuery (bytes : ByteArray) (start : Nat) : (n : Nat) →
    Except CheckError {ps : List G1 // ps.length = n ∧ KeyQueryAt bytes start ps}
  | 0 => .ok ⟨[], rfl, .nil start⟩
  | n + 1 => do
    let head ← readKeyG1 bytes start
    let tail ← readKeyQuery bytes (start + 65) n
    return ⟨head.val :: tail.val, congrArg (· + 1) tail.property.1,
      .cons head.property tail.property.2⟩

/-- libsnark's sparse-vector stream still writes the domain size, index count,
indices and value count in decimal. The production query covers every index
0–8 in order, and its separately serialized base is the implicit constant. -/
def queryHeader : ByteArray := "9\n9\n0\n1\n2\n3\n4\n5\n6\n7\n8\n9\n".toUTF8

structure KeyCoordinates (bytes : ByteArray) (key : VerifyingKey) : Prop where
  size : bytes.size = 1449
  header : bytes.extract 840 864 = queryHeader
  alphaA : KeyG2At bytes 0 key.alphaA
  alphaB : KeyG1At bytes 129 key.alphaB
  alphaC : KeyG2At bytes 194 key.alphaC
  gamma : KeyG2At bytes 323 key.gamma
  gammaBeta1 : KeyG1At bytes 452 key.gammaBeta1
  gammaBeta2 : KeyG2At bytes 517 key.gammaBeta2
  rCZ : KeyG2At bytes 646 key.rCZ
  icBase : KeyG1At bytes 775 key.icBase
  icArity : key.ic.length = phgrArity
  ic : KeyQueryAt bytes 864 key.ic

/-- Decode the exact deployed stream shape. There is deliberately no general
libsnark key-import profile or caller-supplied precomputation. -/
def decodeKey (bytes : ByteArray) :
    Except CheckError {key : VerifyingKey // KeyCoordinates bytes key} := do
  if size : bytes.size = 1449 then
    if header : bytes.extract 840 864 = queryHeader then
      let a ← readKeyG2 bytes 0
      let b ← readKeyG1 bytes 129
      let c ← readKeyG2 bytes 194
      let g ← readKeyG2 bytes 323
      let gb1 ← readKeyG1 bytes 452
      let gb2 ← readKeyG2 bytes 517
      let z ← readKeyG2 bytes 646
      let base ← readKeyG1 bytes 775
      let ic ← readKeyQuery bytes 864 phgrArity
      return ⟨⟨a.val, b.val, c.val, g.val, gb1.val, gb2.val, z.val, base.val, ic.val⟩,
        size, header, a.property, b.property, c.property, g.property, gb1.property,
        gb2.property, z.property, base.property, ic.property.1, ic.property.2⟩
    else throw .keyLayout
  else throw .keyLength

structure SelectedKey where
  decodedKey : {key : VerifyingKey // KeyCoordinates sproutKeyBytes key}
  decoded : decodeKey sproutKeyBytes = .ok decodedKey
  digest : (Sha256.hash sproutKeyBytes).val = keySha256

abbrev SelectedKey.key (selected : SelectedKey) : VerifyingKey := selected.decodedKey.val

theorem SelectedKey.coordinates (selected : SelectedKey) : KeyCoordinates sproutKeyBytes selected.key :=
  selected.decodedKey.property

theorem SelectedKey.arity (selected : SelectedKey) : selected.key.ic.length = phgrArity :=
  selected.coordinates.icArity

theorem SelectedKey.unique (x y : SelectedKey) : x = y := by
  have same := Except.ok.inj (x.decoded.symm.trans y.decoded)
  cases x; cases y; cases same; rfl

/-- Checked, provider-free initialization. Failure is a key error, never a proof verdict. -/
def selectedKey : Except CheckError SelectedKey :=
  if digest : (Sha256.hash sproutKeyBytes).val = keySha256 then
    match h : decodeKey sproutKeyBytes with
    | .error e => .error e
    | .ok key => .ok ⟨key, h, digest⟩
  else .error .keyIdentity

/-- An installation with external key bytes must match the immutable key itself,
not just carry a claimed identity or precomputed coordinates. -/
def loadSelectedKey (bytes : ByteArray) : Except CheckError SelectedKey :=
  if bytes = sproutKeyBytes then selectedKey else .error .keyIdentity

end Zcash.Primitives.PHGR
