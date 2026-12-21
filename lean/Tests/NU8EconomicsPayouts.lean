module

import Zcash.Experimental.NU8.Economics.Payouts
meta import Zcash.Experimental.NU8.Economics.Payouts

namespace Zcash.Tests.NU8EconomicsPayouts
open Zcash.Network.Historical Zcash.Validation.Historical
open Zcash.Experimental.NU8 Zcash.Experimental.NU8.Economics

private def scriptA : ByteArray := ⟨#[0x51]⟩
private def scriptB : ByteArray := ⟨#[0x52]⟩
private def outputA : Output := ⟨7, scriptA⟩
private def outputB : Output := ⟨7, scriptB⟩
private def requirement (id : Nat) (script : ByteArray) : CoinbaseOutputObligation :=
  .funding ⟨id, ⟨.transparent, "recipient", script⟩, 7⟩
private def a := requirement 2 scriptA
private def sameOutputDifferentSource := requirement 3 scriptA
private def b := requirement 3 scriptB

-- Component-level multiplicity, not a full-block schedule claim: the supplied
-- direct profile has only one active direct stream (ID 2) at NU8, alongside
-- the deferred ID 3; funded H3 redirects ID 2. Distinct source identities
-- survive removal even when recipient and value coincide.
#guard consume [outputA] [a, a] == [a]
#guard consume [outputA, outputA] [a, a] == []
#guard consume [outputA] [a, sameOutputDifferentSource] == [sameOutputDifferentSource]
#guard consume [outputA, outputA] [a, sameOutputDifferentSource] == []
#guard consume [outputA, outputA, outputB] [a, sameOutputDifferentSource] == []
#guard consume [outputA] [a, b] == [b]
#guard consume [outputB, outputA] [a, b] == []
#guard consume [outputA] [b] == [b]

-- The actual consumer selects ordinal zero, not an output from the ordinary
-- suffix. The arbitrary suffix includes even an identical eligible output.
example (cb ordinary : Coins.Resolved) (hcb : eligible cb = [])
    (hordinary : eligible ordinary = [outputA]) :
    eligible ordinary = [outputA] ∧ paid [a] [cb, ordinary] = false := by
  exact ⟨hordinary, by simp [paid, hcb, consume]⟩

example (cb ordinary : Coins.Resolved) :
    paid [a] [cb, ordinary] = paid [a] [cb] := by
  rfl

end Zcash.Tests.NU8EconomicsPayouts
