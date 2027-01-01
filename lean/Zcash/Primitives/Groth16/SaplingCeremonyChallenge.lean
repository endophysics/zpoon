module

public import Zcash.Primitives.Groth16.KeyPoints
import Zcash.Primitives.ChaCha20Poly1305.EthLib.Core

/-! Historical Sapling phase-2 transcript challenges, not the RFC 9380 hash to curve.

The operational sources are `phase2` 0.2.2 `hash_to_g2`, `rand` 0.4.2
`prng/chacha.rs` and `Rand`, and `pairing` 0.14.2 `bls12_381/{ec,fq,fq2}.rs`,
as pinned in the historical `sapling-mpc` lockfile.
-/

public section

namespace Zcash.Primitives.Groth16.SaplingCeremonyChallenge

open EthLib.Cryptography.Bls
open EthLib.Cryptography.Montgomery (wordBE)
open Zcash.Primitives.ChaCha20Poly1305.EthLib (State doubleRound)

private abbrev Seed := Vector UInt32 8

/-- `rand` seeds with words and emits words, not serialized ChaCha blocks.
    Its upper three counter words remain zero throughout our bounded draw. -/
private def block (key : Seed) (counter : UInt32) : State :=
  let initial : State := #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
    key[0], key[1], key[2], key[3], key[4], key[5], key[6], key[7], counter, 0, 0, 0]
  let final := (List.range 10).foldl (fun s _ => doubleRound s) initial
  Vector.zipWith (· + ·) final initial

private structure Stream where
  nextBlock : UInt32
  words : State
  index : Nat

private def nextWord (key : Seed) (s : Stream) : UInt32 × Stream :=
  if h : s.index < 16 then
    (s.words[s.index], { s with index := s.index + 1 })
  else
    let words := block key s.nextBlock
    (words[0], ⟨s.nextBlock + 1, words, 1⟩)

private def nextLimb (key : Seed) (s : Stream) : UInt64 × Stream :=
  -- rand 0.4.2 `Rng::next_u64` takes the high half first.
  let (hi, s) := nextWord key s
  let (lo, s) := nextWord key s
  ((hi.toUInt64 <<< 32) ||| lo.toUInt64, s)

private def drawFp (key : Seed) (s : Stream) : Option Fp × Stream :=
  let (w0, s) := nextLimb key s
  let (w1, s) := nextLimb key s
  let (w2, s) := nextLimb key s
  let (w3, s) := nextLimb key s
  let (w4, s) := nextLimb key s
  let (w5, s) := nextLimb key s
  -- pairing 0.14.2 samples the *stored Montgomery limbs*, low limb first.
  -- Converting this integer with `Fp.ofNat` would change the historical point.
  let limbs : EthLib.Cryptography.Montgomery.Limbs.T 12 :=
    ⟨w0, w1, w2, w3, w4, w5 &&& 0x1fffffffffffffff⟩
  (if h : EthLib.Cryptography.Montgomery.Limbs.val (n := 12) limbs < Fp.modulus then
    some ⟨limbs, h⟩ else none, s)

/-- The extension-field square root used by pairing 0.14.2 (`fq2.rs`, Algorithm 9
    of Adj and Rodríguez-Henríquez). The caller fixes the sign independently. -/
private def sqrt (a : Fp2) : Option Fp2 :=
  if a.isZero then some Fp2.zero else
    let a1 := Fp2.powNat a ((Fp.modulus - 3) / 4)
    let alpha := a1 * a1 * a
    let negOne : Fp2 := -Fp2.one
    if (alpha.conjugate * alpha).beq negOne then none else
      let root := a1 * a
      if alpha.beq negOne then some (root * Fp2.i)
      else some (root * Fp2.powNat (alpha + Fp2.one) ((Fp.modulus - 1) / 2))

-- Full twist cofactor from `G2Affine::scale_by_cofactor`, not RFC 9380's effective cofactor.
private def cofactor : Nat :=
  0x5d543a95414e7f1091d50792876a202cd91de4547085abaa68a205b2e5a7ddfa628f1cb4d9e82ef21537e293a6691ae1616ec6e786f0c70cf1c38e31c7238e5

private def seed (digest : ByteArray) : Seed := Vector.ofFn fun i => wordBE digest (4 * i.val)

private def initialStream : Stream := ⟨0, Vector.replicate 16 0, 16⟩

/-- Includes rejected field draws. Exhaustion is an operational refusal. -/
def fieldDrawLimit : Nat := 256

/-- Challenge diagnostic: does the first Montgomery-limb draw reject?
    This shares the seed, stream and field admission used by `hashToG2`. -/
def startsWithRejectedFieldDraw (digest : ByteArray) : Bool :=
  digest.size == 64 && (drawFp (seed digest) initialStream).1.isNone

private def draw (digest : ByteArray) : Option G2 := Id.run do
  if digest.size != 64 then return none
  let key := seed digest
  let mut stream := initialStream
  let mut pending : Option Fp := none
  -- Charge every field draw, including rejections. Each consumes 12 words,
  -- plus one sign word per pair of accepted coordinates: at most 200 blocks.
  for _ in [:fieldDrawLimit] do
    let (coordinate, next) := drawFp key stream
    stream := next
    let some coordinate := coordinate | continue
    if let some c0 := pending then
      pending := none
      let x : Fp2 := ⟨c0, coordinate⟩
      -- `Rand for bool` consumes a whole word even when x has no square root.
      let (sign, next) := nextWord key stream
      stream := next
      let greatest := (sign &&& 1) == 1
      let some root := sqrt (x * x * x + G2.bTwist) | continue
      let y := if Fp2.signBit root == greatest then root else -root
      let p := G1.mulNat (⟨x, y, Fp2.one⟩ : G2) cofactor
      if !p.isInfinity then return some p
    else
      pending := some coordinate
  return none

/-- Replay the historical challenge for a 64-byte transcript digest. Only its
    first 32 bytes seed ChaCha. `none` is an operational refusal: wrong digest
    length, exhausted draw budget, or failure of canonical point admission.
    In particular, draw exhaustion is not a negative ceremony verdict. -/
def hashToG2 (digest : ByteArray) : Option G2 :=
  match draw digest with
  | none => none
  | some candidate =>
    match KeyWire.readG2 (KeyWire.encodeG2 candidate) with
    | .ok p => if p.isInfinity then none else some p
    | .error _ => none

/-- A returned challenge is on the twist, in its prime-order subgroup and finite. -/
theorem hashToG2_sound {digest : ByteArray} {p : G2} (h : hashToG2 digest = some p) :
    G2.Valid p ∧ G2.inSubgroup p = true ∧ p.isInfinity = false := by
  cases hd : draw digest with
  | none => simp [hashToG2, hd] at h
  | some q =>
    cases hr : KeyWire.readG2 (KeyWire.encodeG2 q) with
    | error e => simp [hashToG2, hd, hr] at h
    | ok r =>
      cases hi : r.isInfinity with
      | true => simp [hashToG2, hd, hr, hi] at h
      | false =>
        have eq : r = p := by simpa [hashToG2, hd, hr, hi] using h
        subst p
        have hv := (KeyWire.readG2_iff.mp hr).1.valid
        exact ⟨hv.1, hv.2, hi⟩

end Zcash.Primitives.Groth16.SaplingCeremonyChallenge
