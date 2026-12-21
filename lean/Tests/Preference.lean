module

import Zcash.Chain.Historical.PreferenceProofs
import Zcash.Header.Historical

namespace Tests.Preference

open Zcash.Chain.Historical.Selection

/-- Component fixtures only: these compact targets are not asserted to form
contextually accepted histories. Invalid components reject the entire total. -/
private def total : List Nat → Option Nat
  | [] => some 0
  | bits :: rest => do
    let w ← Zcash.Header.Compact.workFor bits
    let tail ← total rest
    some (w + tail)

private structure Candidate where
  bits : List Nat
  reception : Nat
  deriving DecidableEq, Repr

private def score (c : Candidate) : Option (Candidate × Nat) := do
  let w ← total c.bits
  some (c, w)

private def select (cs : List Candidate) : Option (Option (Candidate × Nat)) := do
  let scored ← cs.mapM score
  some (choose Prod.snd (fun c => c.1.reception) scored)

private def light : Nat := 0x220000ff
private def medium : Nat := 0x22000001
private def heavy : Nat := 0x21000001
private def tinyTarget : Nat := 0x02000100

-- Literal independently calculated protocol quotients, including floor division.
example : Zcash.Header.Compact.workFor light = some 1 := by decide
example : Zcash.Header.Compact.workFor medium = some 255 := by decide
example : Zcash.Header.Compact.workFor heavy = some 65535 := by decide
example : Zcash.Header.Compact.workFor tinyTarget = some
    57896044618658097711785492504343953926634992332820282019728792003956564819968 := by decide
example : Zcash.Header.Compact.workFor 0x03000000 = none := by decide
example : total [light, 0x03000000, heavy] = none := by decide
example : select [⟨[heavy], 0⟩, ⟨[0x03000000], 1⟩] = none := by decide

-- One 255-work block outweighs three 1-work blocks; length is irrelevant.
example : select [⟨[light, light, light], 0⟩, ⟨[medium], 1⟩] =
    some (some (⟨[medium], 1⟩, 255)) := by decide
example : select [⟨[light, medium], 0⟩, ⟨[medium, medium], 1⟩] =
    some (some (⟨[medium, medium], 1⟩, 510)) := by decide

-- Different cuts: compare full totals, not 255 against the other's 1 + 1.
example : select [⟨[heavy, medium], 1⟩, ⟨[heavy, light, light], 0⟩] =
    some (some (⟨[heavy, medium], 1⟩, 65790)) := by decide
example : total [tinyTarget, tinyTarget, light] = some
    115792089237316195423570985008687907853269984665640564039457584007913129639937 := by decide
example : select [⟨[tinyTarget, tinyTarget, light], 1⟩, ⟨[tinyTarget, tinyTarget], 0⟩] =
    some (some (⟨[tinyTarget, tinyTarget, light], 1⟩,
      115792089237316195423570985008687907853269984665640564039457584007913129639937)) := by decide

-- Enumeration order does not replace the first-reception order.
example : select [⟨[medium], 8⟩, ⟨[medium], 2⟩] =
    some (some (⟨[medium], 2⟩, 255)) := by decide
example : select [⟨[medium], 2⟩, ⟨[medium], 8⟩] =
    some (some (⟨[medium], 2⟩, 255)) := by decide

end Tests.Preference
