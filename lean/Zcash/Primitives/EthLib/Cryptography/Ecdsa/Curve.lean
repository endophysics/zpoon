module

public import Zcash.Primitives.EthLib.Cryptography.ShortWeierstrass

/-!
# ECDSA over a short Weierstrass curve

Verification from SEC 1 v2 §4.1.4, for curves of cofactor 1.
-/

@[expose] public section

namespace EthLib.Cryptography.Ecdsa

open ShortWeierstrass

/-- A curve over the integers mod `p`, with a base point `G` of prime order `n`, as ECDSA uses it.

The curve has cofactor 1, so every point on it has order dividing `n`.

Each curve gives its own scalar products and its own inverse mod `n`. -/
structure Curve (p n : Nat) where
  /-- The base point `G`. -/
  generator : Point (Fin p)
  /-- The product `k P`. -/
  mul : (k : Fin n) → (P : Point (Fin p)) → Point (Fin p)
  /-- The sum `k P + l Q`. -/
  mulAdd : (k : Fin n) → (P : Point (Fin p)) → (l : Fin n) → (Q : Point (Fin p)) → Point (Fin p)
  /-- The inverse mod `n`, and `0` for `0`. -/
  inv : (a : Fin n) → Fin n

namespace Curve

variable {p n : Nat} [NeZero p] [NeZero n] [Params (Fin p)] (C : Curve p n)

/-- Whether `(r, s)` is a valid signature on the hash integer `e` under the public key `q`.

It is the verifying operation of SEC 1 v2 §4.1.4.

`e` acts mod `n`, like every scalar. -/
@[inline] def verify (q : Point (Fin p)) (e r s : Nat) : Bool :=
  -- Step 1: if `r` and `s` are not both integers in `[1, n-1]`, output "invalid".
  if hr : 0 < r ∧ r < n then
    if hs : 0 < s ∧ s < n then
      -- Not a step of §4.1.4: steps 1 and 2 of SEC 1 v2 §3.2.2.1, not `O` and on the curve.
      --
      -- The range of the coordinates in step 2 holds by the type, and step 3 is for `F_2^m`.
      --
      -- Its step 4, `n Q = O`, holds for every point of a curve of cofactor 1.
      --
      -- The key `O` would accept any `r` that some `u1 G` hits.
      if q ≠ .infinity ∧ q.isOnCurve then
        -- Steps 2 and 3 are done by the caller, which passes the integer `e` of the hash.
        --
        -- `e` is taken mod `n` here, which leaves `u1` of step 4 unchanged.
        --
        -- Step 4: `u1 = e s^(-1) mod n` and `u2 = r s^(-1) mod n`.
        let sInv := C.inv ⟨s, hs.2⟩
        let u1 := (Fin.ofNat _ e : Fin n) * sInv
        let u2 := (⟨r, hr.2⟩ : Fin n) * sInv
        -- Step 5: `R = (x_R, y_R) = u1 G + u2 Q_U`, and "invalid" if `R = O`.
        --
        match C.mulAdd u1 C.generator u2 q with
        | .infinity => false
        -- Steps 6 to 8: `v = x_R mod n`, and "valid" exactly when `v = r`.
        --
        | .affine x _ => x.val % n == r
      else false
    else false
  else false

end Curve

end EthLib.Cryptography.Ecdsa
