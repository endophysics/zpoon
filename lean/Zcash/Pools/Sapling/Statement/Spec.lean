module

public import Zcash.Types
public import Zcash.Primitives.Blake2b256.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.Statement

open Zcash.Types

def jubjubQ : Nat := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
def jubjubR : Nat := 6554484396890773809930967563523245729705921265872317281365359162392183254199
abbrev BaseField := Fin jubjubQ
abbrev ScalarBits := Fin (2^252)
abbrev MerkleBits := Fin (2^255)
instance : NeZero jubjubQ := ⟨by decide⟩
instance : NeZero jubjubR := ⟨by decide⟩

def baseOfNat (n : Nat) : BaseField := Fin.ofNat jubjubQ n

def decodeBase (raw : Hash32) : Option BaseField :=
  if h : raw.value < jubjubQ then some ⟨raw.value, h⟩ else none

def encodeBase (x : BaseField) : Hash32 := BitVec.ofNat 256 x.val

/-- An interpreted represented point. The provider must supply faithful curve
coordinates and canonical compressed representation; no subgroup membership is
assumed. This type deliberately does not implement point decompression. -/
structure Point where
  u : BaseField
  v : BaseField
  representation : Hash32
  deriving DecidableEq, Repr

def Point.Decodes (raw : Hash32) (p : Point) : Prop := p.representation = raw

instance (raw : Hash32) (p : Point) : Decidable (p.Decodes raw) :=
  inferInstanceAs (Decidable (p.representation = raw))

/-- Independently checkable mathematical representation obligations for a
concrete point provider (`jubjub`). Clearing the denominator 10241 avoids a
field-inversion primitive. ZIP-216 canonical encoding stores v and the parity
of u. These predicates do not assert that an arbitrary `Point` satisfies them. -/
def Point.OnCurve (p : Point) : Prop :=
  let u : Int := Int.ofNat p.u.val
  let v : Int := Int.ofNat p.v.val
  (10241 * (v*v - u*u) + 10240*u*u*v*v - 10241) % Int.ofNat jubjubQ = 0

def Point.Canonical (p : Point) : Prop :=
  p.representation = BitVec.ofNat 256 (p.v.val + 2^255 * (p.u.val % 2))

def Point.WellFormed (p : Point) : Prop := p.OnCurve ∧ p.Canonical

/-- Twisted Edwards addition, with the curve parameter's denominator cleared.
This identifies the group operation rather than merely postulating an abstract
abelian group structure on represented points. -/
def Point.Adds (a b c : Point) : Prop :=
  let u₁ : Int := Int.ofNat a.u.val
  let v₁ : Int := Int.ofNat a.v.val
  let u₂ : Int := Int.ofNat b.u.val
  let v₂ : Int := Int.ofNat b.v.val
  let u₃ : Int := Int.ofNat c.u.val
  let v₃ : Int := Int.ofNat c.v.val
  let t := u₁*u₂*v₁*v₂
  (u₃*(10241 - 10240*t) - 10241*(u₁*v₂ + v₁*u₂)) % Int.ofNat jubjubQ = 0 ∧
  (v₃*(10241 + 10240*t) - 10241*(v₁*v₂ + u₁*u₂)) % Int.ofNat jubjubQ = 0


/-- Operations are interpreted on the full Jubjub group, not just its prime
subgroup. `scale` accepts integer scalars, including negative balance values. -/
structure GroupOps where
  identity : Point
  add : Point → Point → Point
  neg : Point → Point
  scale : Int → Point → Point
  valueBase : Point
  randomnessBase : Point
  spendBase : Point
  provingBase : Point

def GroupOps.nonSmall (g : GroupOps) (p : Point) : Bool :=
  decide (g.scale 8 p ≠ g.identity)

def GroupOps.sum (g : GroupOps) (ps : List Point) : Point := ps.foldr g.add g.identity

def GroupOps.InSubgroup (g : GroupOps) (p : Point) : Prop :=
  p.WellFormed ∧ g.scale (Int.ofNat jubjubR) p = g.identity

/-- Laws apply only to represented curve points. All operations close on that
domain, and addition agrees with the actual Edwards-coordinate equations.
The fixed bases lie in the prime-order subgroup; arbitrary decoded points need
not. Integer multiplication is reduced modulo r only for subgroup points. -/
structure GroupLaws (g : GroupOps) : Prop where
  identityWellFormed : g.identity.WellFormed
  identityU : g.identity.u = 0
  identityV : g.identity.v = 1
  addClosed : ∀ a b, a.WellFormed → b.WellFormed → (g.add a b).WellFormed
  negClosed : ∀ a, a.WellFormed → (g.neg a).WellFormed
  scaleClosed : ∀ n a, a.WellFormed → (g.scale n a).WellFormed
  addCoordinates : ∀ a b, a.WellFormed → b.WellFormed → Point.Adds a b (g.add a b)
  addAssoc : ∀ a b c, a.WellFormed → b.WellFormed → c.WellFormed →
    g.add (g.add a b) c = g.add a (g.add b c)
  addComm : ∀ a b, a.WellFormed → b.WellFormed → g.add a b = g.add b a
  addIdentity : ∀ a, a.WellFormed → g.add a g.identity = a
  addNeg : ∀ a, a.WellFormed → g.add a (g.neg a) = g.identity
  scaleZero : ∀ a, a.WellFormed → g.scale 0 a = g.identity
  scaleOne : ∀ a, a.WellFormed → g.scale 1 a = a
  scaleAdd : ∀ x y a, a.WellFormed →
    g.scale (x + y) a = g.add (g.scale x a) (g.scale y a)
  scaleMul : ∀ x y a, a.WellFormed → g.scale (x * y) a = g.scale x (g.scale y a)
  fullGroupOrder : ∀ a, a.WellFormed → g.scale (Int.ofNat (8 * jubjubR)) a = g.identity
  subgroupScaleMod : ∀ n a, g.InSubgroup a →
    g.scale (n % Int.ofNat jubjubR) a = g.scale n a
  valueBaseSubgroup : g.InSubgroup g.valueBase
  randomnessBaseSubgroup : g.InSubgroup g.randomnessBase
  spendBaseSubgroup : g.InSubgroup g.spendBase
  provingBaseSubgroup : g.InSubgroup g.provingBase
  valueBaseNonzero : g.valueBase ≠ g.identity
  randomnessBaseNonzero : g.randomnessBase ≠ g.identity
  spendBaseNonzero : g.spendBase ≠ g.identity
  provingBaseNonzero : g.provingBase ≠ g.identity

def GroupOps.bindingKey (g : GroupOps) (spends outputs : List Point) (balance : Int) : Point :=
  g.add (g.add (g.sum spends) (g.neg (g.sum outputs))) (g.neg (g.scale balance g.valueBase))

def GroupOps.valueCommit (g : GroupOps) (v : UInt64) (r : ScalarBits) : Point :=
  g.add (g.scale (Int.ofNat v.toNat) g.valueBase) (g.scale (Int.ofNat r.val) g.randomnessBase)

/-- Primitive operations correspond to the Sapling Pedersen note commitment,
position mixing, PRFs, and Merkle CRH. Their implementation/faithfulness is an
explicit interpretation assumption, not a cryptographic theorem.

Source note: `cctsaplingoutput` labels its value `vOld`, but the normative
`outputstatement` uses `vNew`; this model follows that statement. The
`cctsaplingspend` IVK note describes truncation to 251 bits, reflected below.
The circuit field is BLS12-381 Fr, equal to Jubjub's base field (`jubjub`,
`blspairing`), not its subgroup order. The protocol's circuit counts include
the Groth16 leading one; the SDK accepts only the explicit elements. -/
structure Primitives where
  noteCommit : ScalarBits → Hash32 → Hash32 → UInt64 → Point
  positionBase : Point
  prfNf : Hash32 → Hash32 → Hash32
  crhIvk : Hash32 → Hash32 → Fin (2^251)
  merkleCRH : Nat → MerkleBits → MerkleBits → BaseField

/-- Domain facts for the interpreted Pedersen primitives. Note commitments
are subgroup points even when the Output recipient bytes do not decode. -/
structure Primitives.DomainLaws (p : Primitives) (g : GroupOps) : Prop where
  positionBaseSubgroup : g.InSubgroup p.positionBase
  positionBaseNonzero : p.positionBase ≠ g.identity
  noteCommitSubgroup : ∀ r base recipient value,
    g.InSubgroup (p.noteCommit r base recipient value)

/-- Identification of the fixed bases with the protocol's interpreted
FindGroupHash operation, including its personalization and message bytes. -/
def Primitives.ProtocolBases (p : Primitives) (g : GroupOps)
    (findGroupHash : String → String → Point) : Prop :=
  g.valueBase = findGroupHash "Zcash_cv" "v" ∧
  g.randomnessBase = findGroupHash "Zcash_cv" "r" ∧
  g.spendBase = findGroupHash "Zcash_G_" "" ∧
  g.provingBase = findGroupHash "Zcash_H_" "" ∧
  p.positionBase = findGroupHash "Zcash_J_" ""


/-- `concretepedersenhash`: position mixing is group addition, not an
independently interpreted nullifier. -/
def Primitives.mix (p : Primitives) (g : GroupOps) (cm : Point) (position : UInt32) : Point :=
  g.add cm (g.scale (Int.ofNat position.toNat) p.positionBase)

structure MerklePath where
  siblings : List MerkleBits
  depth : siblings.length = 32
  position : UInt32

/-- Intermediate decompositions are 255-bit representatives congruent to the
previous field result, not necessarily canonical. Layers are numbered from the
root, so the first compression uses layer 31. -/
def MerkleWalk (p : Primitives) : Nat → Nat → BaseField → List MerkleBits → BaseField → Prop
  | _, _, node, [], anchor => node = anchor
  | level, position, node, sibling :: rest, anchor =>
      ∃ bits : MerkleBits, baseOfNat bits.val = node ∧
        MerkleWalk p (level - 1) (position / 2)
          (if position % 2 = 0 then p.merkleCRH level bits sibling
           else p.merkleCRH level sibling bits) rest anchor

def MerklePath.Valid (path : MerklePath) (p : Primitives) (leaf anchor : BaseField) : Prop :=
  MerkleWalk p 31 path.position.toNat leaf path.siblings anchor

structure SpendInputs where
  anchor : BaseField
  cv : Point
  nullifier : Hash32
  rk : Point
  deriving DecidableEq, Repr

structure OutputInputs where
  cv : Point
  cmu : BaseField
  ephemeralKey : Point
  deriving DecidableEq, Repr

structure SpendWitness where
  path : MerklePath
  diversifiedBase : Point
  transmissionKey : Point
  value : UInt64
  valueRandomness : ScalarBits
  oldCommitment : Point
  noteRandomness : ScalarBits
  randomizer : ScalarBits
  authorizationKey : Point
  provingKey : ScalarBits

structure OutputWitness where
  diversifiedBase : Point
  transmissionKey : Hash32
  value : UInt64
  valueRandomness : ScalarBits
  noteRandomness : ScalarBits
  ephemeralSecret : ScalarBits

def SpendInputs.Domain (i : SpendInputs) : Prop := i.cv.WellFormed ∧ i.rk.WellFormed
def OutputInputs.Domain (i : OutputInputs) : Prop := i.cv.WellFormed ∧ i.ephemeralKey.WellFormed

/-- Declared point domains only; no subgroup membership is imposed. The
fixed-width types already enforce value, position and randomness widths. -/
def SpendWitness.Domain (w : SpendWitness) : Prop :=
  w.diversifiedBase.WellFormed ∧ w.transmissionKey.WellFormed ∧
  w.oldCommitment.WellFormed ∧ w.authorizationKey.WellFormed

/-- The Output recipient is a 256-bit representation, not a decoded point. -/
def OutputWitness.Domain (w : OutputWitness) : Prop := w.diversifiedBase.WellFormed


def SpendWitness.nullifierKey (g : GroupOps) (w : SpendWitness) : Hash32 :=
  (g.scale (Int.ofNat w.provingKey.val) g.provingBase).representation

structure SpendRelation (g : GroupOps) (p : Primitives) (i : SpendInputs) (w : SpendWitness) : Prop where
  noteCommitment : w.oldCommitment = p.noteCommit w.noteRandomness w.diversifiedBase.representation w.transmissionKey.representation w.value
  pathValidity : w.value = 0 ∨ w.path.Valid p w.oldCommitment.u i.anchor
  valueCommitment : i.cv = g.valueCommit w.value w.valueRandomness
  baseNonSmall : g.nonSmall w.diversifiedBase = true
  authorizationNonSmall : g.nonSmall w.authorizationKey = true
  nullifierIntegrity : i.nullifier = p.prfNf (w.nullifierKey g) (p.mix g w.oldCommitment w.path.position).representation
  spendAuthority : i.rk = g.add w.authorizationKey (g.scale (Int.ofNat w.randomizer.val) g.spendBase)
  addressIntegrity : w.transmissionKey = g.scale (Int.ofNat (p.crhIvk w.authorizationKey.representation (w.nullifierKey g)).val) w.diversifiedBase

structure OutputRelation (g : GroupOps) (p : Primitives) (i : OutputInputs) (w : OutputWitness) : Prop where
  noteCommitment : i.cmu = (p.noteCommit w.noteRandomness w.diversifiedBase.representation w.transmissionKey w.value).u
  valueCommitment : i.cv = g.valueCommit w.value w.valueRandomness
  baseNonSmall : g.nonSmall w.diversifiedBase = true
  ephemeralIntegrity : i.ephemeralKey = g.scale (Int.ofNat w.ephemeralSecret.val) w.diversifiedBase

/-- Full mathematical meanings, including the represented-point domains.
The clause-only relations remain useful for independent toy countermodels. -/
def SpendMeaning (g : GroupOps) (p : Primitives) (i : SpendInputs) (w : SpendWitness) : Prop :=
  i.Domain ∧ w.Domain ∧ SpendRelation g p i w

def OutputMeaning (g : GroupOps) (p : Primitives) (i : OutputInputs) (w : OutputWitness) : Prop :=
  i.Domain ∧ w.Domain ∧ OutputRelation g p i w


def SpendInputs.Admitted (g : GroupOps) (i : SpendInputs) : Prop :=
  g.nonSmall i.cv = true ∧ g.nonSmall i.rk = true

def OutputInputs.Admitted (g : GroupOps) (i : OutputInputs) : Prop :=
  g.nonSmall i.cv = true ∧ g.nonSmall i.ephemeralKey = true

def SpendInputs.instanceValues (i : SpendInputs) : List BaseField :=
  [i.rk.u, i.rk.v, i.cv.u, i.cv.v, i.anchor,
   baseOfNat (i.nullifier.value % 2^254), baseOfNat (i.nullifier.value / 2^254)]

def SpendInputs.primaryInputs (i : SpendInputs) : List BaseField := 1 :: i.instanceValues

def OutputInputs.instanceValues (i : OutputInputs) : List BaseField :=
  [i.cv.u, i.cv.v, i.ephemeralKey.u, i.ephemeralKey.v, i.cmu]

def OutputInputs.primaryInputs (i : OutputInputs) : List BaseField := 1 :: i.instanceValues

/-- ZIP-216 RedJubjub on represented full-group keys. The challenge primitive
is the personalized Blake2b-512 hash-to-scalar over exactly R || repr(vk) || M.
The decoder interpretation must recognize canonical compressed Jubjub points. -/
structure RedJubjubPrimitives where
  decodePoint : Hash32 → Option Point
  challenge : Hash32 → Hash32 → Zcash.Primitives.Blake2b256.Digest → Fin jubjubR

namespace RedJubjub

def Valid (g : GroupOps) (p : RedJubjubPrimitives) (generator key : Point)
    (message : Zcash.Primitives.Blake2b256.Digest) (signature : ByteArray) : Prop :=
  signature.size = 64 ∧
  ∃ (r : Point) (rBytes : Hash32) (s : Nat),
    Hash32.ofWireBytes (signature.extract 0 32) = some rBytes ∧
    p.decodePoint rBytes = some r ∧ r.Decodes rBytes ∧ r.WellFormed ∧
    s = Zcash.Encoding.Fields.littleEndianValue signature 32 32 ∧ s < jubjubR ∧
    g.scale 8 (g.add (g.add (g.neg (g.scale (Int.ofNat s) generator)) r)
      (g.scale (Int.ofNat (p.challenge rBytes key.representation message).val) key)) = g.identity

def SpendValid (g : GroupOps) (p : RedJubjubPrimitives) (key : Point)
    (message : Zcash.Primitives.Blake2b256.Digest) (signature : ByteArray) : Prop :=
  Valid g p g.spendBase key message signature

def BindingValid (g : GroupOps) (p : RedJubjubPrimitives) (key : Point)
    (message : Zcash.Primitives.Blake2b256.Digest) (signature : ByteArray) : Prop :=
  Valid g p g.randomnessBase key message signature

end RedJubjub
end Zcash.Pools.Sapling.Statement
