module

public import Zcash.Pools.Sapling.Circuit.GadgetBits
import Mathlib.Tactic.Ring

@[expose] public section

namespace Zcash.Pools.Sapling.Circuit

open Statement Statement.Jubjub

/-- `to_bits_le_strict` scans q−1 in big-endian order. At zero bits the
    conditional allocator uses the conjunction of all previously scanned
    one-bits, materialized by Bellman once per run. -/
def StrictScan (equal : Bool) : List Bool → List Bool → Prop
  | [], [] => True
  | true :: limit, b :: bits => StrictScan (equal && b) limit bits
  | false :: limit, b :: bits => (equal = true → b = false) ∧ StrictScan equal limit bits
  | _, _ => False

def bitsBE (bs : List Bool) : Nat := bitsNat bs.reverse

theorem bitsNat_append (xs ys : List Bool) : bitsNat (xs ++ ys) = bitsNat xs + 2^xs.length * bitsNat ys := by
  induction xs with
  | nil => simp [bitsNat]
  | cons x xs ih => simp only [List.cons_append, bitsNat, ih, List.length_cons, pow_succ]; ring

theorem bitsBE_cons (b : Bool) (bs : List Bool) :
    bitsBE (b :: bs) = b.toNat * 2^bs.length + bitsBE bs := by
  simp [bitsBE, List.reverse_cons, bitsNat_append, bitsNat, Nat.mul_comm, Nat.add_comm]

theorem strictScan_iff (equal : Bool) (limit bits : List Bool) :
    StrictScan equal limit bits ↔ limit.length = bits.length ∧ (equal = true → bitsBE bits ≤ bitsBE limit) := by
  induction limit generalizing equal bits with
  | nil => cases bits <;> simp [StrictScan]
  | cons m limit ih =>
    cases bits with
    | nil => simp [StrictScan]
    | cons b bits =>
      have hb : bitsBE bits < 2 ^ bits.length := by simpa [bitsBE] using bitsNat_lt bits.reverse
      have hm : bitsBE limit < 2 ^ limit.length := by simpa [bitsBE] using bitsNat_lt limit.reverse
      by_cases len : limit.length = bits.length
      · have hp : (2 : Nat)^limit.length = 2^bits.length := congrArg (fun n => 2^n) len
        rw [bitsBE_cons, bitsBE_cons, hp]
        rw [hp] at hm
        generalize hk : 2 ^ bits.length = k at hb hm ⊢
        cases equal <;> cases m <;> cases b <;>
          simp [StrictScan, ih, len, show false.toNat = 0 by rfl, show true.toNat = 1 by rfl] <;> omega
      · cases equal <;> cases m <;> cases b <;> simp [StrictScan, ih, len]

/-- The selected strict scan plus its unpacking row identifies exactly the
    canonical residue. The non-strict Merkle gadget does not use this lemma. -/
theorem strict_value (limit bits : List Bool) (hlim : bitsBE limit = jubjubQ - 1)
    (hscan : StrictScan true limit bits) (x : Fr) (hpack : (bitsBE bits : Fr) = x) :
    bitsBE bits = x.val := by
  have le := ((strictScan_iff true limit bits).mp hscan).2 rfl
  have hq : 0 < jubjubQ := NeZero.pos _
  rw [hlim] at le
  rw [← hpack, ZMod.val_natCast_of_lt (by omega)]

/-- Encode the full group point from its two canonical natural residues, as
    in `EdwardsPoint::repr`: 255 bits of v and the lowest bit of u. -/
theorem canonical_representation (w : Point) (hw : w.WellFormed) :
    w.representation = BitVec.ofNat 256 ((toField w.v).val + 2^255 * ((toField w.u).val % 2)) := by
  have hv := congrArg Fin.val (ofField_toField w.v)
  have hu := congrArg Fin.val (ofField_toField w.u)
  rw [hw.2]
  change (toField w.v).val = w.v.val at hv
  change (toField w.u).val = w.u.val at hu
  rw [hv, hu]

end Zcash.Pools.Sapling.Circuit
