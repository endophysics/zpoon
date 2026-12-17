module

public import Zcash.Pools.Sapling.Statement.Spec

@[expose] public section

namespace Zcash.Pools.Sapling.Statement.Coordinates

/-! Public-data interpretation for checking the SDK's coordinate witnesses.
Not constant time; neither a signing primitive nor a proof of the group laws.
The SDK supplies affine pairs, never an unconstrained decompression oracle. -/

def point (u v : Nat) : Point :=
  let x := baseOfNat u
  let y := baseOfNat v
  ⟨x, y, BitVec.ofNat 256 (y.val + 2^255 * (x.val % 2))⟩

private def power (x n : Nat) : Nat :=
  if _h : n = 0 then 1 else
    let a := power (x*x % jubjubQ) (n/2)
    if n % 2 = 0 then a else x*a % jubjubQ
termination_by n

def neg (p : Point) : Point := point (jubjubQ - p.u.val) p.v.val

private def d : Nat := (jubjubQ - 10240) * power 10241 (jubjubQ - 2) % jubjubQ

/-- Complete twisted Edwards addition for a = -1. Invert (1+t)(1-t)
once. The two decoded inputs must first pass the full-curve equation. -/
@[no_expose]
def add (p q : Point) : Point :=
  let uu := p.u.val * q.u.val
  let vv := p.v.val * q.v.val
  let t := d * uu * vv % jubjubQ
  let plus := 1 + t
  let minus := jubjubQ + 1 - t
  let inv := power (plus * minus % jubjubQ) (jubjubQ - 2)
  point ((p.u.val*q.v.val + p.v.val*q.u.val) * minus * inv) ((vv + uu) * plus * inv)

private def multiple (n : Nat) (p : Point) : Point :=
  if h : n = 0 then point 0 1 else if n = 1 then p else
    let a := multiple (n/2) (add p p)
    if n % 2 = 0 then a else add p a
termination_by n

@[no_expose]
def scale (k : Int) (p : Point) : Point :=
  let a := multiple k.natAbs p
  if k < 0 then neg a else a

/-- The selected Sapling generators, in canonical natural coordinates
(sapling-crypto 0.9.0 constants.rs, least significant limb first there).
Integer multiplication retains torsion; it never reduces an arbitrary point's
multiplier modulo the prime subgroup order. -/
def group : GroupOps where
  identity := point 0 1
  add := add
  neg := neg
  scale := scale
  valueBase := point 0x273f910d9ecc1615d8618ed1d15fef4e9472c89ac043042d36183b2cb4d7ef51
    0x466a7e3a82f67ab1d32294fd89774ad6bc3332d0fa1ccd18a77a81f50667c8d7
  randomnessBase := point 0x6800f4fa0f001cfc7ff6826ad58004b4d1d8da41af03744e3bce3b7793664337
    0x6d81d3a9cb45dedbe6fb2a6e1e22ab50ad46f1b0473b803b3caefab9380b6a8b
  spendBase := point 0x0926d4f32059c712d418a7ff26753b6ad5b9a7d3ef8e282747bf46920a95a753
    0x57a1019e6de9b67553bb37d0c21cfd056d65674dcedbddbc305632adaaf2b530
  provingBase := point 0x1457a50231cde2df704303f1e8906081adf2d038f2fbb8203af2dbefb96e2571
    0x54b6d10718df2a7adec901840f4948cc50df51eaf5a149d2467af9f7e05de8e7

end Zcash.Pools.Sapling.Statement.Coordinates
