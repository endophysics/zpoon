module

public import Zcash.Pools.Sprout.Statement.Ed25519.Field
public import CompElliptic.Fields.Sqrt

@[expose] public section

namespace Zcash.Pools.Sprout.Statement.Ed25519

open CompElliptic.Fields

/-- The existing verified Tonelli–Shanks algorithm, specialized to
`p - 1 = 4 * ((p - 1) / 4)` with `sqrtM1` of exact order four. -/
def sqrtProfile : TonelliShanks F where
  twoAdicity := 2
  oddPart := (p - 1) / 4
  rootOfUnity := sqrtM1
  valid := {
    rootOfUnity_order := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
      · change sqrtM1 ^ 2 ≠ 1
        rw [sqrtM1_sq]
        exact Ring.neg_one_ne_one_of_char_ne_two (by
          change ringChar (ZMod p) ≠ 2
          rw [ZMod.ringChar_zmod_n]
          decide)
      · change sqrtM1 ^ (2 * 2) = 1
        rw [pow_mul, sqrtM1_sq]
        exact neg_one_sq }

end Zcash.Pools.Sprout.Statement.Ed25519
