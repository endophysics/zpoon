module

import Zcash.Experimental.NU8.Policy.LimitsProofs
import Zcash.Transaction.V5.Exec
import Zcash.Transaction.V6.Exec
meta import Zcash.Experimental.NU8.Policy.LimitsProofs
meta import Zcash.Transaction.V5.Exec
meta import Zcash.Transaction.V6.Exec

namespace Tests.NU8PolicyLimits

open Zcash.Experimental.NU8.Policy
open Zcash.Transaction
open Zcash.Validation.Historical

private def fill (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
private def v5bytes : ByteArray :=
  ⟨#[5,0,0,0x80,0x0a,0x27,0xa7,0x26,0x92,0x30,0xe1,0x42,0,0,0,0,0,0,0,0,0,0,1]⟩ ++
  fill 96 ++ ⟨#[1]⟩ ++ fill 756 ++ fill 8 ++ fill 32 ++ fill 192 ++ fill 64 ++ fill 192 ++ fill 64 ++
  ⟨#[1]⟩ ++ fill 820 ++ ⟨#[0]⟩ ++ fill 8 ++ fill 32 ++ ⟨#[1,0]⟩ ++ fill 64 ++ fill 64
private def v6bytes : ByteArray :=
  ⟨#[6,0,0,0x80,0x98,0xb6,0x84,0xd8,0x92,0x30,0xe1,0x42,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

private def isOk : Except String Unit → Bool
  | .ok _ => true
  | .error _ => false

private def isError (code : String) : Except String Unit → Bool
  | .ok _ => false
  | .error e => e == code

/-- Source projections are deliberately enlarged after decoding; 65536 descriptions
cannot fit in a consensus-sized block. These controls are not wire-validity claims. -/
private def controls : Bool := Id.run do
  let .ok v5 := V5.decodeExact ⟨v5bytes,0,v5bytes.size⟩ | return false
  let .ok v6 := V6.decodeExact ⟨v6bytes,0,v6bytes.size⟩ | return false
  let some action := v5.orchard.actions.head? | return false
  let some spend := v5.sapling.spends.head? | return false
  let some output := v5.sapling.outputs.head? | return false
  let b := V5Projection.fields v5
  let make5 := fun o s p => Tx.old (.v5 {b with
    orchard := {b.orchard with actions := List.replicate o action},
    sapling := {b.sapling with spends := List.replicate s spend, outputs := List.replicate p output}})
  let make6 := fun n => Tx.old (.v6 ⟨{v6 with
    ironwood := {v6.ironwood with actions := List.replicate n action}}⟩)
  let orchard := make5 330 0 0
  let ironwood := make6 330
  let sapling := make5 0 150 150
  let mixed := [make5 80 50 50, make6 150]
  let timed := fun lock expiry seq => Tx.old (.v5 {b with
    lockTime := UInt32.ofNat lock, expiryHeight := UInt32.ofNat expiry,
    inputs := [⟨⟨0,0⟩, ⟨0,0⟩, UInt32.ofNat seq⟩]})
  return isOk (timing 100 500000010 (timed 99 100 0)) &&
    isError "nonfinal" (timing 100 500000010 (timed 100 100 0)) &&
    isOk (timing 100 500000010 (timed 100 100 0xffffffff)) &&
    isOk (timing 100 500000010 (timed 500000009 0 0)) &&
    isError "nonfinal" (timing 100 500000010 (timed 500000010 0 0)) &&
    isError "expiry" (timing 100 500000010 (timed 0 99 0)) &&
    isError "expiry" (timing 100 500000010 (timed 0 500000000 0)) &&
    isOk (checkLimits [orchard]) &&
    isError "orchardLimit" (checkLimits [make5 331 0 0]) &&
    isOk (checkLimits [ironwood]) &&
    isError "ironwoodLimit" (checkLimits [make6 331]) &&
    isOk (checkLimits [sapling]) &&
    isError "saplingLimit" (checkLimits [make5 0 151 150]) &&
    isOk (checkLimits mixed) &&
    isError "sharedLimit" (checkLimits [make5 81 50 50, make6 150]) &&
    decide (DescriptionBound (make5 65535 0 0)) &&
    !decide (DescriptionBound (make5 65536 0 0)) &&
    !decide (DescriptionBound (make5 0 65536 0)) &&
    !decide (DescriptionBound (make5 0 0 65536)) &&
    !decide (DescriptionBound (make6 65536)) &&
    isError "description" (checkLimits [make5 65536 0 0])

#guard controls

end Tests.NU8PolicyLimits
