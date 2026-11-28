import Zcash.Header.Compact
import Zcash.Network.Historical

namespace Zcash.Header.Historical

open Zcash.Network.Historical

/-- The selected proof-of-work interval, in seconds. It drives both the
min-difficulty exception and the DigiShield target timespan. -/
structure Spacing where
  seconds : Nat
  deriving DecidableEq, BEq

/-- ZIP 218 keeps eleven timestamps for each median calculation. -/
def medianTimeWindow : Nat := 11

/-- ZIP 218 fixes the NU7 target spacing at 25 seconds. -/
def postNu7TargetSpacing : Nat := 25

/-- ZIP 218 fixes the NU7 averaging window at 102 headers. -/
def postNu7AveragingWindow : Nat := 102

/-- The largest candidate-selected difficulty context: the post-NU7 averaging
window plus the independent older median window. This is retained at every
height so the pre-activation ancestry is still present at activation. -/
def historicalHeaderCapacity : Nat := postNu7AveragingWindow + medianTimeWindow

/-- Source applicability is deliberately a deployment fact, independent of
the executable selector. A scheduled height without supported parameters, or
parameters without a scheduled height, leaves the legacy policy unresolved. -/
def sourceNu7ActiveAt (consensus : Consensus) (height : Nat) : Bool :=
  match consensus.nu7, consensus.activations.nu7 with
  | some _, some start => start ≤ height
  | _, _ => false

/-- The legacy spacing selection used before a supported NU7 deployment. -/
@[inline] def spacingAt (pow : Pow) (blossom : Bool) : Spacing :=
  ⟨if blossom then pow.postBlossomSpacing else pow.preBlossomSpacing⟩

/-- Executable candidate-height spacing. `nu7ActiveAt` is the checked
deployment selector; source rules use `sourceNu7ActiveAt` above instead. -/
@[inline] def targetSpacingAt (consensus : Consensus) (height : Nat) : Spacing :=
  if nu7ActiveAt consensus height then ⟨postNu7TargetSpacing⟩
  else spacingAt consensus.pow (activeAt consensus.activations.blossom height)

/-- Executable candidate-height averaging-window selection. -/
@[inline] def averagingWindowAt (consensus : Consensus) (height : Nat) : Nat :=
  if nu7ActiveAt consensus height then postNu7AveragingWindow
  else consensus.pow.averagingWindow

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
