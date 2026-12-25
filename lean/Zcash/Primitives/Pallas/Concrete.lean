module

public import Zcash.Primitives.Pallas.Decode
public import Zcash.Primitives.Pallas.Order
public import Zcash.Pools.Orchard.Statement.Balance

@[expose] public section

namespace Zcash.Primitives.Pallas

open Zcash.Types Zcash.Pools.Orchard.Statement

/-! Decimal values are never parsed out of a digest string. These affine
    coordinates are the points at the three `ProtocolBases` sites; their
    membership and encoded constants are checked below, not hash-to-curve. -/

def valueBase : Point := .affine
  ⟨0x2f70597a8e3d0f42f7a86a704f9bb232fe04a37f2b5a7c8c2aa7bd6e3af94367, by decide⟩
  ⟨0x2d0e5169311919af1e917f63136d6c421d9ea766a7ffe3dba413c47eaf5af28e, by decide⟩
  (by decide) (by decide) (by decide)

def randomnessBase : Point := .affine
  ⟨0x07f444550fa409bb4f66235bea8d2048406ed745ee90802f0ec3c668883c5a91, by decide⟩
  ⟨0x24136777af26628c21562cc9e46fb7c2279229f1f39281460e2f46c8a772d9ca, by decide⟩
  (by decide) (by decide) (by decide)

def spendBase : Point := .affine
  ⟨0x375523b328f1d6063b8d187c3e5f445f0c7f0ce37b70a10c8d1a7284b875c963, by decide⟩
  ⟨0x1ad0357fdf1a66db7b10bcfcfed624fbdfc914fec005bdd84ce33e817b0c3bc9, by decide⟩
  (by decide) (by decide) (by decide)

def group : GroupOps where
  add p q := fromSW (toSW p + toSW q)
  neg p := fromSW (-toSW p)
  scale s p := fromSW (s.val • toSW p)
  valueBase := valueBase
  randomnessBase := randomnessBase
  spendBase := spendBase

/-- The only group-hash agreement needed for these constants. Words are
    numeric `Hash32`s, hence the high bit of the last one is the sign. -/
structure FixedBaseAgreement (p : Primitives) : Prop where
  value : (p.groupHash "z.cash:Orchard-cv" "v").representation =
    0x2f70597a8e3d0f42f7a86a704f9bb232fe04a37f2b5a7c8c2aa7bd6e3af94367
  randomness : (p.groupHash "z.cash:Orchard-cv" "r").representation =
    0x07f444550fa409bb4f66235bea8d2048406ed745ee90802f0ec3c668883c5a91
  spend : (p.groupHash "z.cash:Orchard" "G").representation =
    0xb75523b328f1d6063b8d187c3e5f445f0c7f0ce37b70a10c8d1a7284b875c963

theorem protocolBases_iff (p : Primitives) : p.ProtocolBases group ↔ FixedBaseAgreement p := by
  constructor
  · rintro ⟨v, r, g⟩
    constructor
    · rw [← v]; rfl
    · rw [← r]; rfl
    · rw [← g]; rfl
  · intro h
    exact ⟨representation_injective h.value.symm, representation_injective h.randomness.symm,
      representation_injective h.spend.symm⟩

@[simp] theorem toSW_add (p q : Point) : toSW (group.add p q) = toSW p + toSW q :=
  toSW_fromSW _

@[simp] theorem toSW_neg (p : Point) : toSW (group.neg p) = -toSW p := toSW_fromSW _

theorem toSW_scale (s : Scalar) (p : Point) :
    toSW (group.scale s p) = s.val • toSW p := toSW_fromSW _

/-- This reduction uses the checked cardinality of the entire curve, not a
    subgroup assumption on the input. The integer can be arbitrarily signed. -/
@[simp] theorem toSW_scaleInt (b : Int) (p : Point) :
    toSW (group.scale (scalarOfInt b) p) = b • toSW p := by
  rw [toSW_scale, ← natCast_zsmul]
  change ((↑(b % (pallasR : Int)).toNat : Int) • toSW p) = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (pallasR : Int) ≠ 0)),
    scalar_modulus, ← card_eq, mod_natCard_zsmul]

theorem toSW_scaleBits (bits : ScalarBits) (p : Point) :
    toSW (group.scale bits.toScalar p) = bits.val • toSW p := by
  rw [scalarBits_toScalar_eq, toSW_scaleInt, natCast_zsmul]

theorem laws : GroupLaws group where
  addAssoc a b c := toSW_injective (by simp only [toSW_add, add_assoc])
  addComm a b := toSW_injective (by rw [toSW_add, toSW_add, add_comm])
  addIdentity a := toSW_injective (by rw [toSW_add, toSW_identity, add_zero])
  addNeg a := toSW_injective (by rw [toSW_add, toSW_neg, add_neg_cancel, toSW_identity])
  scaleZero p := toSW_injective (by rw [toSW_scale, toSW_identity]; exact zero_nsmul _)
  scaleIntAdd a b p := toSW_injective (by rw [toSW_scaleInt, toSW_add, toSW_scaleInt,
    toSW_scaleInt, add_zsmul])

theorem toSW_sum (points : List Point) :
    toSW (group.sum points) = (points.map toSW).sum := by
  induction points with
  | nil => rfl
  | cons p tail ih =>
    change toSW (group.add p (group.sum tail)) = _
    rw [toSW_add, ih, List.map_cons, List.sum_cons]

/-- A fold over *all* supplied commitments, in order. This public arithmetic
    entry point need not evaluate `[0] randomnessBase`. -/
def bindingKey (points : List Point) (balance : Int) : Point :=
  group.add (points.foldl group.add .identity)
    (group.neg (group.scale (scalarOfInt balance) valueBase))

theorem bindingKey_eq (points : List Point) (balance : Int) :
    bindingKey points balance = group.bindingKey points balance := by
  unfold bindingKey GroupOps.bindingKey GroupOps.commit
  rw [laws.scaleZero, laws.addIdentity, laws.sum_eq_foldl]
  rfl

theorem bindingKey_spec (points : List Point) (balance : Int) :
    toSW (group.bindingKey points balance) = (points.map toSW).sum - balance • toSW valueBase := by
  rw [← bindingKey_eq, bindingKey, ← laws.sum_eq_foldl, toSW_add, toSW_sum, toSW_neg,
    toSW_scaleInt, sub_eq_add_neg]

/-- This is only an algebraic symmetry, not permission to reorder instances. -/
theorem bindingKey_perm {a b : List Point} (perm : a.Perm b) (balance : Int) :
    bindingKey a balance = bindingKey b balance := by
  apply toSW_injective
  rw [bindingKey_eq, bindingKey_eq, bindingKey_spec, bindingKey_spec, (perm.map toSW).sum_eq]

def addBytes (a b : ByteArray) : Option ByteArray := do
  return encode (group.add (← decodeBytes a) (← decodeBytes b))

def scaleBytes (b : Int) (bytes : ByteArray) : Option ByteArray := do
  return encode (group.scale (scalarOfInt b) (← decodeBytes bytes))

def bindingKeyBytes (commitments : List ByteArray) (balance : Int) : Option ByteArray := do
  return encode (bindingKey (← commitments.mapM decodeBytes) balance)

theorem bindingKeyBytes_encode (points : List Point) (balance : Int) :
    bindingKeyBytes (points.map encode) balance = some (encode (group.bindingKey points balance)) := by
  have read : (points.map encode).mapM decodeBytes = some points := by
    induction points with
    | nil => rfl
    | cons p ps ih => simp [List.mapM_cons, ih]
  simp [bindingKeyBytes, read, bindingKey_eq]

end Zcash.Primitives.Pallas
