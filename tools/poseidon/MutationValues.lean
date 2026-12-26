import Zcash.Pools.Orchard.Nullifier
import Zcash.Runtime.LegacyIdentity.Sha256

/-! Qualification-only altered computations. These are not offered as protocol
profiles. The expected disagreements are produced by the independent reader. -/
open Lean Zcash.Types Zcash.Pools.Orchard Zcash.Pools.Orchard.Statement
open Zcash.Primitives Zcash.Primitives.Pallas
open Zcash.Circuits (Fp)
open Zcash.Circuits.Poseidon Zcash.Circuits.Poseidon.Permute

private def emit (x : BaseField) : Json :=
  toJson (Zcash.Runtime.LegacyIdentity.encodeHex (encodeBase x).toWireBytes)

private def alteredValues : List (String × Json) :=
  let input : Sponge.Rate2 Fp := ⟨1, 2⟩
  let rc := P128Pow5T3.roundConstants
  let shift := Hash.HashPaddedBlock.value (fun i => rc ((i + 1) % 64)) (2^65 : Nat) input
  let capacity := Hash.HashPaddedBlock.concreteValue 0 input
  let h := Zcash.Primitives.Poseidon.hash 1 2
  -- Derived from the independent ordinary-round reference at h(1,2).
  let atQ : BaseField := 0xaaa5a134bc36667fcf52b4f91867d14e700982d792932980fb754e56b421cb5
  let aboveQ : BaseField := 0xaaa5a134bc36667fcf52b4f91867d14e700982d792932980fb754e56b421cb6
  let wrongScalar := Fin.ofNat pallasR (h.val + atQ.val)
  let wrongBase := group.scale (Nullifier.scalar 1 2 aboveQ) spendBase
  let wrongSign := Nullifier.derive 1 2 aboveQ Generators.nullifierK
  [("constants-shifted", emit (ofField shift)), ("wrong-capacity", emit (ofField capacity)),
   ("scalar-modulus-first", emit (group.scale wrongScalar Generators.nullifierK).extract),
   ("wrong-fixed-base", emit wrongBase.extract), ("ignore-commitment-sign", emit wrongSign)]

def main : IO Unit := IO.println (Json.mkObj alteredValues).compress
