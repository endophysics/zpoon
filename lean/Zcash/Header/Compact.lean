module

public import Std

@[expose] public section

namespace Zcash.Header.Compact


/-- Pinned historical uint256 compact representation. A positive decoded
value still has to pass `canonicalBits` when the original encoding matters. -/
def compactExponent (bits : Nat) : Nat := bits / (2 ^ 24)
def compactMantissa (bits : Nat) : Nat := bits % (2 ^ 23)
def compactNegative (bits : Nat) : Bool := (bits / (2 ^ 23)) % 2 = 1

/-- The unsigned magnitude in the protocol's `ToTarget` conversion (protocol
lines 15144--15152), before its positive-U256 domain is imposed. -/
def compactTarget (bits : Nat) : Nat :=
  let exponent := compactExponent bits
  let mantissa := compactMantissa bits
  if exponent ≤ 3 then mantissa / (256 ^ (3 - exponent))
  else mantissa * (256 ^ (exponent - 3))

/-- Mathematical compact-target interpretation. This relation deliberately
does not depend on `decodeCompact`, canonical encoding, or any profile limit. -/
def SourceCompactTarget (bits target : Nat) : Prop :=
  bits < 2 ^ 32 ∧
    compactNegative bits = false ∧
      compactTarget bits = target ∧
        0 < target ∧ target < 2 ^ 256

/-- The source work formula from protocol lines 15164--15167. -/
def SourceCompactWork (bits work : Nat) : Prop :=
  ∃ target, SourceCompactTarget bits target ∧
    work = 2 ^ 256 / (target + 1)


def decodeCompact (bits : Nat) : Option Nat :=
  if bits ≥ 2 ^ 32 then none
  else if compactNegative bits then none
  else if compactExponent bits > 34 then none
  else
    let target := compactTarget bits
    if target = 0 || target ≥ 2 ^ 256 then none else some target


/-- The normalized compact exponent. Equivalently, this is the byte-size
encoding exponent after its signed-mantissa adjustment. -/
def canonicalExponent (target : Nat) : Nat := (target.log2 + 9) / 8

def canonicalMantissa (target : Nat) : Nat :=
  if canonicalExponent target ≤ 3 then target * (256 ^ (3 - canonicalExponent target))
  else target / (256 ^ (canonicalExponent target - 3))

def encodeCompact (target : Nat) : Option Nat :=
  if target = 0 || target ≥ 2 ^ 256 then none
  else
    let exponent := canonicalExponent target
    let mantissa := canonicalMantissa target
    if mantissa = 0 || mantissa ≥ 0x00800000 || exponent ≥ 256 then none
    else some (mantissa + exponent * (2 ^ 24))

def canonicalBits (bits : Nat) : Bool :=
  match decodeCompact bits with
  | none => false
  | some target => encodeCompact target = some bits

/-- Re-encode a valid target, preserving the distinction between invalid input
and a valid but noncanonical compact representation. -/
def canonicalizeCompact (bits : Nat) : Option Nat :=
  match decodeCompact bits with
  | none => none
  | some target => encodeCompact target


/-- `GetBlockProof`, expressed as the protocol quotient without wraparound. -/
def workFor (bits : Nat) : Option Nat :=
  match decodeCompact bits with
  | none => none
  | some target => some (2 ^ 256 / (target + 1))

end Zcash.Header.Compact
