module

public import Zcash.Primitives.PHGR.Field

/-! The BN target tower `Fq2[v]/(v³-ξ)[w]/(w²-v)`, with `ξ = 9+t`. -/

@[expose] public section

namespace Zcash.Primitives.PHGR

/-- `c0 + c1 v + c2 v²`, where `v³ = ξ`. -/
structure Fq6 where
  c0 : Fq2
  c1 : Fq2
  c2 : Fq2
  deriving DecidableEq, Repr

namespace Fq6

instance : Zero Fq6 := ⟨⟨0, 0, 0⟩⟩
instance : One Fq6 := ⟨⟨1, 0, 0⟩⟩
instance : Add Fq6 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Sub Fq6 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Neg Fq6 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2⟩⟩

@[inline] def mulV (a : Fq6) : Fq6 := ⟨Fq2.mulXi a.c2, a.c0, a.c1⟩

/-- Karatsuba multiplication, reducing `v³` to `ξ`. -/
def mul (a b : Fq6) : Fq6 :=
  let t0 := a.c0 * b.c0
  let t1 := a.c1 * b.c1
  let t2 := a.c2 * b.c2
  ⟨t0 + Fq2.mulXi ((a.c1 + a.c2) * (b.c1 + b.c2) - t1 - t2),
    (a.c0 + a.c1) * (b.c0 + b.c1) - t0 - t1 + Fq2.mulXi t2,
    (a.c0 + a.c2) * (b.c0 + b.c2) - t0 - t2 + t1⟩

instance : Mul Fq6 := ⟨mul⟩

end Fq6

/-- `c0 + c1 w`, where `w² = v`. Equivalently, `w⁶ = ξ`. -/
structure Fq12 where
  c0 : Fq6
  c1 : Fq6
  deriving DecidableEq, Repr

namespace Fq12

instance : Zero Fq12 := ⟨⟨0, 0⟩⟩
instance : One Fq12 := ⟨⟨1, 0⟩⟩
instance : Add Fq12 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Sub Fq12 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1⟩⟩
instance : Neg Fq12 := ⟨fun a => ⟨-a.c0, -a.c1⟩⟩

/-- Karatsuba multiplication, reducing `w²` to `v`. -/
def mul (a b : Fq12) : Fq12 :=
  let t0 := a.c0 * b.c0
  let t1 := a.c1 * b.c1
  ⟨t0 + t1.mulV, (a.c0 + a.c1) * (b.c0 + b.c1) - t0 - t1⟩

instance : Mul Fq12 := ⟨mul⟩

/-- The same product as `a * a`, using two rather than three cubic products. -/
def square (a : Fq12) : Fq12 :=
  let t := a.c0 * a.c1
  ⟨(a.c0 + a.c1) * (a.c0 + a.c1.mulV) - t - t.mulV, t + t⟩

/-- Exponentiation of a target element by an integer, not a scalar residue. -/
def pow (a : Fq12) (n : Nat) : Fq12 :=
  if n = 0 then 1
  else if n = 1 then a
  else
    let b := pow a.square (n / 2)
    if n % 2 = 1 then a * b else b
termination_by n
decreasing_by omega

end Fq12

end Zcash.Primitives.PHGR
