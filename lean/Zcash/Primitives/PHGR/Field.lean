module

public import Mathlib.Data.ZMod.Basic
public import Zcash.Primitives.EthLib.Cryptography.Fp2

/-! Historical Sprout BN fields (protocol §5.4.9.1). Canonical integers are
`ZMod` representatives; wire admission checks the bounds before calling `ofNat`. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

open EthLib.Cryptography

/-- The order of the base field. -/
abbrev q : Nat := 21888242871839275222246405745257275088696311157297823662689037894645226208583

/-- The scalar modulus (the order of the source groups). -/
abbrev r : Nat := 21888242871839275222246405745257275088548364400416034343698204186575808495617

abbrev Fq := ZMod q
abbrev Fr := ZMod r

namespace Fq

@[inline] def ofNat (n : Nat) : Fq := n
@[inline] def toNat (x : Fq) : Nat := x.val
@[inline] def neg (x : Fq) : Fq := -x
@[inline] def mul (x y : Fq) : Fq := x * y

@[simp] theorem toNat_ofNat (n : Nat) : toNat (ofNat n) = n % q := ZMod.val_natCast q n

theorem toNat_ofNat_lt (n : Nat) (h : n < q) : toNat (ofNat n) = n := by
  rw [toNat_ofNat, Nat.mod_eq_of_lt h]

theorem toNat_lt (x : Fq) : toNat x < q := ZMod.val_lt x

theorem ofNat_toNat (x : Fq) : ofNat (toNat x) = x := ZMod.natCast_zmod_val x

/-- Square and multiply, reducing after each multiplication. -/
def pow (a : Fq) (n : Nat) : Fq :=
  if n = 0 then 1
  else if n = 1 then a
  else
    let b := pow (a * a) (n / 2)
    if n % 2 = 1 then a * b else b
termination_by n
decreasing_by omega

theorem pow_eq (a : Fq) (n : Nat) : pow a n = a ^ n := by
  induction n using Nat.strongRecOn generalizing a with
  | _ n ih =>
    rw [pow]
    split_ifs with h0 h1 hodd
    · simp [h0]
    · simp [h1]
    · rw [ih (n / 2) (by omega), ← pow_two, ← pow_mul, ← pow_succ',
        show 2 * (n / 2) + 1 = n by omega]
    · rw [ih (n / 2) (by omega), ← pow_two, ← pow_mul, show 2 * (n / 2) = n by omega]

@[inline] def invSqrtCandidate (x : Fq) : Fq := pow x ((q - 3) / 4)

/-- The base modulus is 3 modulo 4. Check the power's square before returning it. -/
def sqrt (x : Fq) : Option Fq :=
  let y := x * invSqrtCandidate x
  if y * y = x then some y else none

instance : BaseField Fq where
  zero := 0
  one := 1
  ofNat := ofNat
  beq a b := decide (a = b)
  isZero a := decide (a = 0)
  inverse a := a⁻¹
  powNat := pow
  sqrt := sqrt
  invSqrtCandidate := invSqrtCandidate
  sgn0 a := decide (a.toNat % 2 = 1)

end Fq

namespace Fr

@[inline] def ofNat (n : Nat) : Fr := n
@[inline] def toNat (x : Fr) : Nat := x.val

@[simp] theorem toNat_ofNat (n : Nat) : toNat (ofNat n) = n % r := ZMod.val_natCast r n

theorem toNat_ofNat_lt (n : Nat) (h : n < r) : toNat (ofNat n) = n := by
  rw [toNat_ofNat, Nat.mod_eq_of_lt h]

theorem toNat_lt (x : Fr) : toNat x < r := ZMod.val_lt x

theorem ofNat_toNat (x : Fr) : ofNat (toNat x) = x := ZMod.natCast_zmod_val x

end Fr

/-- `Fq[t]/(t²+1)`, represented as `re + im·t`. -/
abbrev Fq2 := EthLib.Cryptography.Fp2 Fq

namespace Fq2

instance : Inv Fq2 := ⟨Fp2.inverse⟩

@[inline] def mk (re im : Fq) : Fq2 := ⟨re, im⟩
@[inline] def re (x : Fq2) : Fq := x.c0
@[inline] def im (x : Fq2) : Fq := x.c1
@[inline] def neg (x : Fq2) : Fq2 := -x
@[inline] def ofFq (x : Fq) : Fq2 := Fp2.ofFp x
@[inline] def ofNats (re im : Nat) : Fq2 := mk (Fq.ofNat re) (Fq.ofNat im)

/-- The BN sextic twist and target extension use `t+9`, not the BLS `t+1`. -/
def xi : Fq2 := ofNats 9 1

/-- Multiplication by `t+9` uses two small base-field products. -/
@[inline] def mulXi (x : Fq2) : Fq2 := mk (9 * x.re - x.im) (9 * x.im + x.re)

end Fq2

end Zcash.Primitives.PHGR
