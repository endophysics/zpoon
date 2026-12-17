module

public import Zcash.Pools.Orchard.Historical

@[expose] public section

namespace Zcash.Pools.Orchard.Statement

open Zcash.Types
open Zcash.Pools.Orchard.Historical (CircuitRevision)

/-- `pallasandvesta`: field modulus and (different) group order. -/
def pallasQ : Nat := 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
def pallasR : Nat := 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

abbrev BaseField := Fin pallasQ
abbrev Scalar := Fin pallasR
abbrev ScalarBits := Fin (2^255)

instance : NeZero pallasQ := ⟨by decide⟩
instance : NeZero pallasR := ⟨by decide⟩

def baseOfNat (n : Nat) : BaseField := Fin.ofNat pallasQ n
def scalarOfInt (z : Int) : Scalar :=
  ⟨(z % (pallasR : Int)).toNat, by
    have pos : (0 : Int) < (pallasR : Int) := by decide
    have lo := Int.emod_nonneg z (Int.ne_of_gt pos)
    have hi := Int.emod_lt_of_pos z pos
    omega⟩

@[simp] theorem scalarOfInt_zero : scalarOfInt 0 = 0 := by decide

/-- First take the canonical integer of the base-field element, then interpret
it as a scalar. A congruent but noncanonical 255-bit integer is not used. -/
def BaseField.canonicalScalar (x : BaseField) : Scalar :=
  ⟨x.val, Nat.lt_trans x.isLt (by decide : pallasQ < pallasR)⟩

@[simp] theorem BaseField.canonicalScalar_val (x : BaseField) :
    x.canonicalScalar.val = x.val := rfl

/-- Unlike a canonical base-field lift, a 255-bit trapdoor is allowed to be at
least the group order. Its scalar action uses its residue modulo that order. -/
def ScalarBits.toScalar (bits : ScalarBits) : Scalar := Fin.ofNat pallasR bits.val

def decodeBase (raw : Hash32) : Option BaseField :=
  if h : raw.value < pallasQ then some ⟨raw.value, h⟩ else none

def encodeBase (x : BaseField) : Hash32 := BitVec.ofNat 256 x.val

@[simp] theorem encodeBase_value (x : BaseField) : (encodeBase x).value = x.val := by
  have h : pallasQ < 2^256 := by decide
  exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt h)

theorem decodeBase_eq_some_iff (raw : Hash32) (x : BaseField) :
    decodeBase raw = some x ↔ raw.value = x.val := by
  unfold decodeBase
  split
  · simp [Fin.ext_iff]
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun eq => h (eq ▸ x.isLt)

@[simp] theorem decodeBase_encodeBase (x : BaseField) : decodeBase (encodeBase x) = some x :=
  (decodeBase_eq_some_iff _ _).mpr (encodeBase_value x)

/-- `pallasandvesta`: affine points satisfy y² = x³ + 5. The same source
records that no affine point has x = 0 or y = 0. Make these facts of the
concrete curve explicit in the domain, rather than proving primality and
quadratic/cubic non-residuosity as part of this statement model. -/
inductive Point where
  | identity
  | affine (x y : BaseField) (onCurve :
      baseOfNat (y.val * y.val) = baseOfNat (x.val * x.val * x.val + 5))
      (xNonzero : x.val ≠ 0) (yNonzero : y.val ≠ 0)
  deriving DecidableEq

def Point.coordinates : Point → BaseField × BaseField
  | .identity => (0, 0)
  | .affine x y _ _ _ => (x, y)

def Point.extract (p : Point) : BaseField := p.coordinates.1

def Point.representation : Point → Hash32
  | .identity => 0
  | .affine x y _ _ _ => BitVec.ofNat 256 (x.val + 2^255 * (y.val % 2))

/-- Canonical decoding as a relation, not a square-root implementation: the
candidate is on the curve, with the original canonical x and sign bit; only
identity corresponds to zero. This also excludes the sign-only encoding. -/
def Point.Decodes (raw : Hash32) (p : Point) : Prop := p.representation = raw

instance (raw : Hash32) (p : Point) : Decidable (Point.Decodes raw p) :=
  inferInstanceAs (Decidable (p.representation = raw))

@[simp] theorem Point.identity_coordinates : Point.identity.coordinates = (0, 0) := rfl
@[simp] theorem Point.identity_representation : Point.identity.representation = 0 := rfl

theorem Point.representation_affine_value (x y : BaseField) (h nx ny) :
    (Point.affine x y h nx ny).representation.value = x.val + 2^255 * (y.val % 2) := by
  have limit : pallasQ < 2^255 := by decide
  have xlt := Nat.lt_trans x.isLt limit
  have parity := Nat.mod_lt y.val (by decide : 0 < 2)
  change (x.val + 2^255 * (y.val % 2)) % 2^256 = _
  apply Nat.mod_eq_of_lt
  omega

theorem Point.decodes_affine_iff (raw : Hash32) (x y : BaseField) (h nx ny) :
    Point.Decodes raw (.affine x y h nx ny) ↔
      raw.value % 2^255 = x.val ∧ raw.value / 2^255 = y.val % 2 := by
  have xlt := Nat.lt_trans x.isLt (by decide : pallasQ < 2^255)
  have encoded := Point.representation_affine_value x y h nx ny
  constructor
  · intro eq
    rw [eq] at encoded
    exact ⟨by omega, by omega⟩
  · intro ⟨xEq, yEq⟩
    have splitRaw := Nat.mod_add_div raw.value (2^255)
    apply BitVec.eq_of_toNat_eq
    change (Point.affine x y h nx ny).representation.value = raw.value
    rw [encoded, ← xEq, ← yEq, splitRaw]

theorem Point.extract_eq_zero_iff (p : Point) : p.extract = 0 ↔ p = .identity := by
  cases p with
  | identity => simp [Point.extract]
  | affine x y h nx ny =>
    simp only [Point.extract, Point.coordinates, reduceCtorEq, iff_false]
    exact fun eq => nx (congrArg Fin.val eq)

theorem Point.decodes_zero_iff (p : Point) : Point.Decodes 0 p ↔ p = .identity := by
  cases p with
  | identity => simp [Point.Decodes]
  | affine x y h nx ny =>
    simp only [Point.Decodes, reduceCtorEq, iff_false]
    intro eq
    have e := congrArg Hash32.value eq
    rw [Point.representation_affine_value] at e
    change x.val + 2^255 * (y.val % 2) = 0 at e
    omega

theorem Point.decodes_x_bound {raw : Hash32} {p : Point} (h : Point.Decodes raw p) :
    raw.value % 2^255 < pallasQ := by
  rw [← h]
  cases p with
  | identity => decide
  | affine x y eq nx ny =>
    rw [Point.representation_affine_value]
    have limit : pallasQ < 2^255 := by decide
    simp [Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt limit)]

theorem Point.not_decodes_sign_only (p : Point) : ¬ Point.Decodes (BitVec.ofNat 256 (2^255)) p := by
  cases p with
  | identity => decide
  | affine x y eq nx ny =>
    intro h
    have e := congrArg Hash32.value h
    rw [Point.representation_affine_value] at e
    change x.val + 2^255 * (y.val % 2) = 2^255 at e
    have xlt := Nat.lt_trans x.isLt (by decide : pallasQ < 2^255)
    have parity := Nat.mod_lt y.val (by decide : 0 < 2)
    omega

abbrev NonidentityPoint := {p : Point // p ≠ .identity}

/-- Explicit Pallas operations and fixed bases. `GroupLaws` states the small
algebra used in the balance proof; `Primitives.ProtocolBases` identifies the
protocol generators. Neither is a theorem about a provider implementation. -/
structure GroupOps where
  add : Point → Point → Point
  neg : Point → Point
  scale : Scalar → Point → Point
  valueBase : Point
  randomnessBase : Point
  spendBase : Point

def GroupOps.commit (g : GroupOps) (r : Scalar) (b : Int) : Point :=
  g.add (g.scale (scalarOfInt b) g.valueBase) (g.scale r g.randomnessBase)

def GroupOps.sum (g : GroupOps) (commitments : List Point) : Point :=
  commitments.foldr g.add .identity

/-- The selected pool's commitments, with their original multiplicity, minus
its own signed public balancing value with zero randomness. -/
def GroupOps.bindingKey (g : GroupOps) (commitments : List Point) (b : Int) : Point :=
  g.add (g.sum commitments) (g.neg (g.commit 0 b))

structure GroupLaws (g : GroupOps) : Prop where
  addAssoc : ∀ a b c, g.add (g.add a b) c = g.add a (g.add b c)
  addComm : ∀ a b, g.add a b = g.add b a
  addIdentity : ∀ a, g.add a .identity = a
  addNeg : ∀ a, g.add a (g.neg a) = .identity
  scaleZero : ∀ p, g.scale 0 p = .identity
  scaleIntAdd : ∀ (a b : Int) p, g.scale (scalarOfInt (a + b)) p =
    g.add (g.scale (scalarOfInt a) p) (g.scale (scalarOfInt b) p)

/-- Interpreted primitive mathematics, not Halo2 predicates. The Sinsemilla
operations take a domain string and the exact fixed-width bit message in
little-endian order (bit 0 first); `none` is the specified incomplete-addition
result. Poseidon is the Orchard two-element PRF, with key first. -/
structure Primitives where
  groupHash : String → String → Point
  sinsemillaCommit : {n : Nat} → String → Scalar → BitVec n → Option Point
  sinsemillaHashToPoint : {n : Nat} → String → BitVec n → Option NonidentityPoint
  poseidon : BaseField → BaseField → BaseField

def Primitives.ProtocolBases (p : Primitives) (g : GroupOps) : Prop :=
  g.valueBase = p.groupHash "z.cash:Orchard-cv" "v" ∧
  g.randomnessBase = p.groupHash "z.cash:Orchard-cv" "r" ∧
  g.spendBase = p.groupHash "z.cash:Orchard" "G"

/-- The NoteCommit message: repr(g_d) || repr(pk_d) || LE64(v) ||
LE255(rho) || LE255(psi). `append` puts the operand written last at bit 0. -/
def noteCommitInput (base transmission : Point) (value : UInt64) (rho psi : BaseField) : BitVec 1086 :=
  (BitVec.ofNat 255 psi.val).append ((BitVec.ofNat 255 rho.val).append
    ((BitVec.ofNat 64 value.toNat).append (transmission.representation.append base.representation)))

def Primitives.noteCommit (p : Primitives) (rcm : ScalarBits) (base transmission : Point)
    (value : UInt64) (rho psi : BaseField) : Option Point :=
  p.sinsemillaCommit "z.cash:Orchard-NoteCommit" rcm.toScalar
    (noteCommitInput base transmission value rho psi)

def Primitives.commitIvk (p : Primitives) (rivk : ScalarBits) (ak nk : BaseField) : Option BaseField :=
  (p.sinsemillaCommit "z.cash:Orchard-CommitIvk" rivk.toScalar
    ((BitVec.ofNat 255 nk.val).append (BitVec.ofNat 255 ak.val))).map Point.extract

/-- `rho` and `psi` are distinct old-note randomness components. Add Poseidon
and psi in F_q, lift the result canonically, act on K in the Pallas group,
then add the old note commitment and extract its x coordinate. -/
def Primitives.deriveNullifier (p : Primitives) (g : GroupOps) (nk rho psi : BaseField)
    (cm : Point) : BaseField :=
  let t := baseOfNat ((p.poseidon nk rho).val + psi.val)
  (g.add (g.scale t.canonicalScalar (p.groupHash "z.cash:Orchard" "K")) cm).extract

/-- The Merkle prefix counts layers from the leaves (0 for the first hash),
which is depth - 1 - layer in the protocol's root-based numbering. -/
def Primitives.merkleCRH (p : Primitives) (level : Nat) (left right : ScalarBits) : BaseField :=
  ((p.sinsemillaHashToPoint "z.cash:Orchard-MerkleCRH"
    ((BitVec.ofNat 255 right.val).append ((BitVec.ofNat 255 left.val).append
      (BitVec.ofNat 10 level)))).map fun point => point.val.extract).getD 0

theorem Primitives.merkleCRH_zero_iff (p : Primitives) (level : Nat) (left right : ScalarBits) :
    p.merkleCRH level left right = 0 ↔
    p.sinsemillaHashToPoint "z.cash:Orchard-MerkleCRH"
      ((BitVec.ofNat 255 right.val).append ((BitVec.ofNat 255 left.val).append
        (BitVec.ofNat 10 level))) = none := by
  unfold Primitives.merkleCRH
  generalize p.sinsemillaHashToPoint "z.cash:Orchard-MerkleCRH"
    ((BitVec.ofNat 255 right.val).append ((BitVec.ofNat 255 left.val).append
      (BitVec.ofNat 10 level))) = result
  cases result with
  | none => simp
  | some pt => simpa [Point.extract_eq_zero_iff] using pt.property

structure MerklePath where
  /-- Ordered bottom-up, beginning with the sibling of the leaf. -/
  siblings : List BaseField
  depth : siblings.length = 32
  position : UInt32

/-- At each layer the two 255-bit input decompositions are constrained only
modulo q. A zero compression permits the remaining validity check to pass;
it does not exempt an arbitrary wrong anchor on a nonexceptional trail. -/
def MerkleWalk (p : Primitives) (allowZero : Bool) (position level : Nat)
    (node : BaseField) (siblings : List BaseField) (anchor : BaseField) : Prop :=
  match siblings with
  | [] => node = anchor
  | sibling :: rest => ∃ a b : ScalarBits,
    baseOfNat a.val = node ∧ baseOfNat b.val = sibling ∧
    let next := if position % 2 = 0 then p.merkleCRH level a b else p.merkleCRH level b a
    (allowZero = true ∧ next = 0) ∨ MerkleWalk p allowZero (position / 2) (level + 1) next rest anchor

def MerklePath.Valid (path : MerklePath) (p : Primitives) (leaf anchor : BaseField) : Prop :=
  MerkleWalk p true path.position.toNat 0 leaf path.siblings anchor

/-- Remove only the exceptional zero shortcut; decomposition still need not
be canonical. -/
def MerklePath.Ordinary (path : MerklePath) (p : Primitives) (leaf anchor : BaseField) : Prop :=
  MerkleWalk p false path.position.toNat 0 leaf path.siblings anchor

theorem MerkleWalk.ordinary_of_nonzero {p : Primitives}
    (nonzero : ∀ level left right, p.merkleCRH level left right ≠ 0)
    {position level node siblings anchor}
    (h : MerkleWalk p true position level node siblings anchor) :
    MerkleWalk p false position level node siblings anchor := by
  induction siblings generalizing position level node with
  | nil => exact h
  | cons sibling rest ih =>
    obtain ⟨a, b, ha, hb, step⟩ := h
    refine ⟨a, b, ha, hb, Or.inr (ih ?_)⟩
    rcases step with ex | ordinary
    · split at ex
      · exact (nonzero _ _ _ ex.2).elim
      · exact (nonzero _ _ _ ex.2).elim
    · exact ordinary

structure PublicInputs where
  anchor : BaseField
  cv : Point
  nullifier : BaseField
  rk : Point
  cmx : BaseField
  enableSpends : Bool
  enableOutputs : Bool
  disableCrossAddress : Option Bool
  deriving DecidableEq

def flagField (flag : Bool) : BaseField := if flag then 1 else 0

def PublicInputs.instanceValues (i : PublicInputs) : List BaseField :=
  [i.anchor, i.cv.coordinates.1, i.cv.coordinates.2, i.nullifier,
    i.rk.coordinates.1, i.rk.coordinates.2, i.cmx,
    flagField i.enableSpends, flagField i.enableOutputs] ++
    (i.disableCrossAddress.map flagField).toList

def PublicInputs.CircuitDomain (i : PublicInputs) : CircuitRevision → Prop
  | .insecurePreNu62 | .fixedPostNu62 => i.disableCrossAddress = none
  | .postNu63 => i.disableCrossAddress.isSome = true

instance (i : PublicInputs) (revision : CircuitRevision) : Decidable (i.CircuitDomain revision) := by
  cases revision <;> unfold PublicInputs.CircuitDomain <;> infer_instance

/-- The wire-level nonidentity condition on rk is independent of the circuit
clause for randomization; cv has no analogous condition. -/
def PublicInputs.Admitted (i : PublicInputs) (revision : CircuitRevision) : Prop :=
  i.CircuitDomain revision ∧ i.rk ≠ .identity

instance (i : PublicInputs) (revision : CircuitRevision) : Decidable (i.Admitted revision) :=
  inferInstanceAs (Decidable (i.CircuitDomain revision ∧ i.rk ≠ .identity))

def instanceArity : CircuitRevision → Nat
  | .insecurePreNu62 | .fixedPostNu62 => 9
  | .postNu63 => 10

theorem PublicInputs.instanceValues_length {i : PublicInputs} {revision : CircuitRevision}
    (h : i.CircuitDomain revision) : i.instanceValues.length = instanceArity revision := by
  cases revision <;> cases c : i.disableCrossAddress <;>
    simp_all [PublicInputs.CircuitDomain, PublicInputs.instanceValues, instanceArity]

structure AuxiliaryInputs where
  path : MerklePath
  oldBase : NonidentityPoint
  oldTransmission : NonidentityPoint
  oldValue : UInt64
  rhoOld : BaseField
  psiOld : BaseField
  rcmOld : ScalarBits
  cmOld : Point
  alpha : ScalarBits
  ak : NonidentityPoint
  nk : BaseField
  rivk : ScalarBits
  newBase : NonidentityPoint
  newTransmission : NonidentityPoint
  newValue : UInt64
  psiNew : BaseField
  rcmNew : ScalarBits
  rcv : ScalarBits

def AuxiliaryInputs.net (w : AuxiliaryInputs) : Int := (w.oldValue.toNat : Int) - w.newValue.toNat

def AuxiliaryInputs.oldCommitment (w : AuxiliaryInputs) (p : Primitives) : Option Point :=
  p.noteCommit w.rcmOld w.oldBase.val w.oldTransmission.val w.oldValue w.rhoOld w.psiOld

def AuxiliaryInputs.newCommitment (w : AuxiliaryInputs) (p : Primitives) (i : PublicInputs) :
    Option BaseField :=
  (p.noteCommit w.rcmNew w.newBase.val w.newTransmission.val w.newValue i.nullifier w.psiNew).map Point.extract

def AuxiliaryInputs.incomingViewingKey (w : AuxiliaryInputs) (p : Primitives) : Option BaseField :=
  p.commitIvk w.rivk w.ak.val.extract w.nk

def AuxiliaryInputs.SameReceiver (w : AuxiliaryInputs) : Prop :=
  w.oldBase.val = w.newBase.val ∧ w.oldTransmission.val = w.newTransmission.val

/-- The intended relation (`actionstatement`), not the meaning of successful
verification under any concrete key. The pre-NU6.2 implementation's known
soundness bug does not change the intended clauses or instance order. -/
structure ActionRelation (g : GroupOps) (p : Primitives) (revision : CircuitRevision)
    (i : PublicInputs) (w : AuxiliaryInputs) : Prop where
  domain : i.CircuitDomain revision
  oldNoteCommitmentIntegrity : w.oldCommitment p = some w.cmOld ∨ w.oldCommitment p = none
  merklePathValidity : w.oldValue = 0 ∨ w.path.Valid p w.cmOld.extract i.anchor
  valueCommitmentIntegrity : i.cv = g.commit w.rcv.toScalar w.net
  nullifierIntegrity : i.nullifier = p.deriveNullifier g w.nk w.rhoOld w.psiOld w.cmOld
  spendAuthority : i.rk = g.add w.ak.val (g.scale w.alpha.toScalar g.spendBase)
  diversifiedAddressIntegrity : w.incomingViewingKey p = none ∨
    ∃ ivk : BaseField, w.incomingViewingKey p = some ivk ∧
      w.oldTransmission.val = g.scale ivk.canonicalScalar w.oldBase.val
  newNoteCommitmentIntegrity : w.newCommitment p i = some i.cmx ∨ w.newCommitment p i = none
  enableSpendCondition : w.oldValue = 0 ∨ i.enableSpends = true
  enableOutputCondition : w.newValue = 0 ∨ i.enableOutputs = true
  crossAddressCondition : revision = .postNu63 →
    i.disableCrossAddress = some false ∨ w.SameReceiver

namespace ActionRelation

variable {g : GroupOps} {p : Primitives} {revision : CircuitRevision}
  {i : PublicInputs} {w : AuxiliaryInputs} (h : ActionRelation g p revision i w)

include h

theorem oldNote_of_nonexceptional (ordinary : w.oldCommitment p ≠ none) :
    w.oldCommitment p = some w.cmOld := h.oldNoteCommitmentIntegrity.resolve_right ordinary

theorem newNote_of_nonexceptional (ordinary : w.newCommitment p i ≠ none) :
    w.newCommitment p i = some i.cmx := h.newNoteCommitmentIntegrity.resolve_right ordinary

theorem receiver_of_nonexceptional (ordinary : w.incomingViewingKey p ≠ none) :
    ∃ ivk : BaseField, w.incomingViewingKey p = some ivk ∧
      w.oldTransmission.val = g.scale ivk.canonicalScalar w.oldBase.val :=
  h.diversifiedAddressIntegrity.resolve_left ordinary

theorem path_of_nonzero (value : w.oldValue ≠ 0) : w.path.Valid p w.cmOld.extract i.anchor :=
  h.merklePathValidity.resolve_left value

theorem ordinaryPath (value : w.oldValue ≠ 0)
    (nonexceptional : ∀ level left right, p.merkleCRH level left right ≠ 0) :
    w.path.Ordinary p w.cmOld.extract i.anchor :=
  MerkleWalk.ordinary_of_nonzero nonexceptional (h.path_of_nonzero value)

theorem oldValue_of_disabled (flag : i.enableSpends = false) : w.oldValue = 0 :=
  h.enableSpendCondition.resolve_right (by simp [flag])

theorem newValue_of_disabled (flag : i.enableOutputs = false) : w.newValue = 0 :=
  h.enableOutputCondition.resolve_right (by simp [flag])

theorem sameReceiver_of_restricted (rev : revision = .postNu63)
    (flag : i.disableCrossAddress = some true) : w.SameReceiver :=
  (h.crossAddressCondition rev).resolve_left (by simp [flag])

end ActionRelation
end Zcash.Pools.Orchard.Statement
