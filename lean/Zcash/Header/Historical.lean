import Zcash.Header.Compact
import Zcash.Network.Historical

namespace Zcash.Header.Historical

open Zcash.Network.Historical

/-- The selected proof-of-work interval, in seconds. It drives both the
min-difficulty exception and the DigiShield target timespan. -/
structure Spacing where
  seconds : Nat
  deriving DecidableEq, BEq

@[inline] def spacingAt (pow : Pow) (blossom : Bool) : Spacing :=
  ⟨if blossom then pow.postBlossomSpacing else pow.preBlossomSpacing⟩

end Zcash.Header.Historical

namespace Zcash.Validation.Historical

open Zcash.Types Zcash.Network.Historical

structure HeaderRecord where
  hash : Hash32
  time : Nat
  nBits : Nat
  work : Nat
  deriving DecidableEq, BEq

private def insertNat (value : Nat) : List Nat → List Nat
  | [] => [value]
  | entry :: entries => if value ≤ entry then value :: entry :: entries else entry :: insertNat value entries

private def sortNat : List Nat → List Nat
  | [] => []
  | value :: values => insertNat value (sortNat values)

def median (values : List Nat) : Nat := (sortNat values).getD (values.length / 2) 0

def workFor (bits : Nat) : Option Nat := Zcash.Header.Compact.workFor bits

end Zcash.Validation.Historical
