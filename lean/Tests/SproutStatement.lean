module

import Zcash.Pools.Sprout.Statement.Relation
import Zcash.Pools.Sprout.Statement.Ed25519
meta import Zcash.Pools.Sprout.Statement.Relation
namespace Tests.SproutStatement

open Zcash.Types Zcash.Pools.Sprout.Statement
open Zcash.Validation.Historical.JoinSplitPlan (PublicInputs)

private def hSig : Hash32 := 0x84a8f4
private def seed : RhoSeed := 0x679ab
private def path : AuthenticationPath := ⟨Vector.replicate _ 0, 0⟩

private def old (sk : SpendingSecret) (value : UInt64) (rho : Hash32) : OldNote :=
  ⟨⟨prfAddr sk 0, value, rho, 0⟩, sk, path, false⟩

private def new (slot : Slot) (value : UInt64) : Note :=
  ⟨0x1234, value, prfRho seed slot hSig, 0xabcd⟩

private def witness (old0 old1 new0 new1 : UInt64) : Witness :=
  ⟨fun i => if i = 0 then old 0x3412 old0 0x52 else old 0x7856 old1 0x29,
    fun i => new i (if i = 0 then new0 else new1), seed⟩

private def inputs (old new : UInt64) (w : Witness) : PublicInputs :=
  ⟨0, prfNf (w.old 0).secret (w.old 0).note.rho,
    prfNf (w.old 1).secret (w.old 1).note.rho,
    (w.new 0).commitment, (w.new 1).commitment, old, new, hSig,
    prfMac (w.old 0).secret 0 hSig, prfMac (w.old 1).secret 1 hSig⟩

private theorem casesSlot {p : Slot → Prop} (first : p 0) (second : p 1) (i : Slot) : p i := by
  have bound : i.val < 2 := i.isLt
  have split : i.val = 0 ∨ i.val = 1 := by omega
  have split' : i = 0 ∨ i = 1 := split.imp Fin.ext Fin.ext
  rcases split' with rfl | rfl
  · exact first
  · exact second

private theorem membership (w : Witness) (p : PublicInputs) (disabled : ∀ i, (w.old i).enforcePath = false) :
    ∀ i, (w.old i).enforcePath = true → (w.old i).path.root (w.old i).note.commitment = p.anchor := by
  intro i h
  simp [disabled i] at h

private theorem nullifiers (a b : UInt64) (w : Witness) :
    ∀ i, nullifierAt (inputs a b w) i = prfNf (w.old i).secret (w.old i).note.rho :=
  casesSlot rfl rfl

private theorem macs (a b : UInt64) (w : Witness) :
    ∀ i, macAt (inputs a b w) i = prfMac (w.old i).secret i (inputs a b w).hSig :=
  casesSlot rfl rfl

private theorem commitments (a b : UInt64) (w : Witness) :
    ∀ i, commitmentAt (inputs a b w) i = (w.new i).commitment :=
  casesSlot rfl rfl

private theorem spendAuthority (a b c d : UInt64) : ∀ i,
    ((witness a b c d).old i).note.addressKey = prfAddr ((witness a b c d).old i).secret 0 :=
  casesSlot rfl rfl

private theorem rhos (a b c d : UInt64) : ∀ i,
    ((witness a b c d).new i).rho = prfRho (witness a b c d).phi i hSig := by
  intro i
  rfl

private theorem enabled_zero {w : Witness} (allZero : ∀ i, (w.old i).note.value = 0) :
    ∀ i, (w.old i).note.value ≠ 0 → (w.old i).enforcePath = true := by
  intro i h
  exact (h (allZero i)).elim

-- Pure valid witness with both old path flags off. Its old-note credentials
-- still have deterministic requirements; no proof or ciphertext is involved.
private theorem validZero : Holds (inputs 5 0 (witness 0 0 2 3)) (witness 0 0 2 3) := by
  let w := witness 0 0 2 3
  refine ⟨membership w _ (casesSlot rfl rfl), enabled_zero (casesSlot rfl rfl),
    ⟨rfl, by decide⟩, nullifiers 5 0 _, spendAuthority 0 0 2 3, macs 5 0 _, rhos 0 0 2 3,
    commitments 5 0 _⟩

-- The independent vector derives each PRF block and pads each commitment with
-- the full SHA-256 algorithm. These distinguish both slots and the nonzero
-- low secret nibble, so swapping the pair or using i instead of i-1 fails.
#guard
  let w := witness 0 0 2 3
  let p := inputs 5 0 w
  [ (w.old 0).note.addressKey, p.nullifier0, p.mac0, (w.new 0).rho, p.commitment0,
    (w.old 1).note.addressKey, p.nullifier1, p.mac1, (w.new 1).rho, p.commitment1 ] ==
  [ 0x6a5c64237035c72ccd1a6463a3d6bfbad1bb4493df86145ddfe3aca8a7b33846,
    0xa4a3fce08dfcedd87e29141cfc7596fe7007f5df969c5d760b6601dd9d0c7c67,
    0x8b72eb7cb13689aa8674721f1ad836e239108699c28a2f945c48a7a6878049f2,
    0x80fa6e09e39ab4af90f927238c0e35c3a48920ec9ddf4c7440dc6a529829b080,
    0x03e9da3028df38c4305d2e202fdd1f5464a46008866ba4334ad6ab5c8ba26129,
    0xe3086458b33b99ad4f0639d7b164af3ad21b9b9fa768deb4ded78dd5f96fedf7,
    0xbda5c391d5316a9a66873836cc9cec479e4a352bd60803e029ffff8e9ba26332,
    0xd0835dcd85a56681bce83a981d71ba97d8d2bf812c035936fad54c19132b1018,
    0xe658a342c835e737a9cfd071c900b38341800cdd2a104d9dcc45e7fbfb01369d,
    0xba93db0c9013a7426589071507760b4ebf2f20293fc807d0e8c7efa617f443ff ]

-- Without the nonzero enforcement implication, the other seven clauses allow
-- both positive old notes to bypass the anchor altogether.
example :
    let w := witness 3 2 0 0
    let p := inputs 0 5 w
    (∀ i, (w.old i).enforcePath = true → (w.old i).path.root (w.old i).note.commitment = p.anchor) ∧
    Balance p w ∧
    (∀ i, nullifierAt p i = prfNf (w.old i).secret (w.old i).note.rho) ∧
    (∀ i, (w.old i).note.addressKey = prfAddr (w.old i).secret 0) ∧
    (∀ i, macAt p i = prfMac (w.old i).secret i p.hSig) ∧
    (∀ i, (w.new i).rho = prfRho w.phi i p.hSig) ∧
    (∀ i, commitmentAt p i = (w.new i).commitment) ∧
    ¬ Holds p w := by
  let w := witness 3 2 0 0
  let p := inputs 0 5 w
  refine ⟨membership w p (casesSlot rfl rfl), ⟨rfl, by decide⟩, nullifiers 0 5 w,
    spendAuthority 3 2 0 0, macs 0 5 w, rhos 3 2 0 0, commitments 0 5 w, ?_⟩
  intro h
  have impossible := h.enforcement 0 (by decide)
  change false = true at impossible
  contradiction

-- Zero old values make the membership premises vacuous but do not make
-- altered public nullifiers/MACs satisfy the intended relation.
private def different (word : Hash32) : Hash32 := if word = 0 then 1 else 0

private theorem different_ne (word : Hash32) : different word ≠ word := by
  unfold different
  split
  · rename_i h
    rw [h]
    decide
  · rename_i h
    exact fun eq => h eq.symm

example :
    let w := witness 0 0 2 3
    let p := inputs 5 0 w
    let changed := { p with nullifier0 := different p.nullifier0 }
    Balance changed w ∧ ¬ Holds changed w := by
  refine ⟨⟨validZero.balance.conserved, validZero.balance.inValueType⟩, ?_⟩
  intro bad
  exact different_ne _ ((bad.nullifierIntegrity 0).trans (validZero.nullifierIntegrity 0).symm)

example :
    let w := witness 0 0 2 3
    let p := inputs 5 0 w
    let changed := { p with mac1 := different p.mac1 }
    Balance changed w ∧ ¬ Holds changed w := by
  refine ⟨⟨validZero.balance.conserved, validZero.balance.inValueType⟩, ?_⟩
  intro bad
  exact different_ne _ ((bad.nonMalleability 1).trans (validZero.nonMalleability 1).symm)

-- Equality and separately in-range operands do not suffice. The public
-- contribution of one zatoshi is contextually small, but the common sum here
-- is exactly 2^64, not a ValueType value.
example :
    let w := witness 0xffffffffffffffff 0 0xffffffffffffffff 1
    let p := inputs 1 0 w
    p.vpubOld.toNat + w.oldValue = p.vpubNew.toNat + w.newValue ∧ ¬ Balance p w := by
  refine ⟨rfl, ?_⟩
  intro bad
  have impossible := bad.inValueType
  change 2 ^ 64 < 2 ^ 64 at impossible
  exact (Nat.lt_irrefl _) impossible

-- Swapping the two small public words changes the conservation equation even
-- though the value domain and the contextual exclusivity check are unchanged.
example : ¬ Balance (inputs 0 5 (witness 0 0 2 3)) (witness 0 0 2 3) := by
  intro bad
  have wrong := bad.conserved
  change (0 : Nat) = 10 at wrong
  contradiction

-- This public word is positive in the statement, not an Int64 interpreted
-- sign bit. The contextual MAX_MONEY check is a separate matter.
example : publicDelta (inputs 0x8000000000000000 1 (witness 0 0 0 0)) = 9223372036854775807 := by
  decide

-- Relaxed Ed25519 decoding treats the sign-bit encoding of x = 0 and y = p+1
-- as an encoding of the identity. The pre-Canopy R list checks byte strings,
-- not decoded point identities (no signature is supplied in this test).
example : Ed25519.Decodes (2 ^ 255 + Ed25519.p + 1) Ed25519.identity := by
  unfold Ed25519.Decodes Ed25519.Point.onCurve Ed25519.congruent
  decide

end Tests.SproutStatement
