import Std

namespace Zcash.Header.Compact

private def u32Limit : Nat := 2 ^ 32
private def two256 : Nat := 2 ^ 256

/-- Pinned historical uint256 compact representation. A positive decoded
value still has to pass `canonicalBits` when the original encoding matters. -/
def compactExponent (bits : Nat) : Nat := bits / (2 ^ 24)
def compactMantissa (bits : Nat) : Nat := bits % (2 ^ 23)
def compactNegative (bits : Nat) : Bool := (bits / (2 ^ 23)) % 2 = 1

def decodeCompact (bits : Nat) : Option Nat :=
  if bits ≥ u32Limit || compactNegative bits then none
  else
    let exponent := compactExponent bits
    let mantissa := compactMantissa bits
    if mantissa = 0 || exponent > 32 then none
    else
      let target := if exponent ≤ 3 then mantissa / (256 ^ (3 - exponent))
        else mantissa * (256 ^ (exponent - 3))
      if target = 0 || target ≥ two256 then none else some target

def bitLengthAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, value => if value = 0 then 0 else bitLengthAux fuel (value / 2) + 1

def byteSize (value : Nat) : Nat := (bitLengthAux 256 value + 7) / 8

def encodeCompact (target : Nat) : Option Nat :=
  if target = 0 || target ≥ two256 then none
  else
    let size := byteSize target
    let first := if size ≤ 3 then target * (256 ^ (3 - size))
      else target / (256 ^ (size - 3))
    let (mantissa, exponent) := if first ≥ 0x00800000 then (first / 256, size + 1) else (first, size)
    if mantissa = 0 || mantissa ≥ 0x00800000 || exponent ≥ 256 then none
    else some (mantissa + exponent * (2 ^ 24))

def canonicalBits (bits : Nat) : Bool :=
  match decodeCompact bits with
  | none => false
  | some target => encodeCompact target = some bits

/-- `GetBlockProof`: `~target / (target + 1) + 1` without wraparound. -/
def workFor (bits : Nat) : Option Nat :=
  match decodeCompact bits with
  | none => none
  | some target => some ((two256 - target - 1) / (target + 1) + 1)

end Zcash.Header.Compact
