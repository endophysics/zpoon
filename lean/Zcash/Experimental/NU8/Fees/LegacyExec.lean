module

public import Zcash.Experimental.NU8.Fees.LegacySpec
public import Zcash.Validation.Historical.V5ProjectionExec
public import Zcash.Validation.Historical.V6ProjectionExec

@[expose] public section

namespace Zcash.Experimental.NU8.Fees

open Zcash.Encoding.Fields (Cursor)
open Zcash.Network.Historical (Consensus)
open Zcash.Validation.Historical

def legacyBody (co : Consensus) (height : Nat) (b : LegacyBody)
    (previous : List Previous) : Except String Legacy :=
  if b.coinbase then
    if previous = [] ∧ b.noCoinbaseSpends = true then
      match legacyCoinbaseValue co b, legacyValueOut co b, legacyShieldedIn co b with
      | some _, some _, some _ => .ok ⟨b.version, true, 0, b.flows previous⟩
      | _, _, _ => .error "legacyAmounts"
    else .error "previous"
  else
    if PreviousMatches height b.inputs previous ∧ (b.inputs.map TxInput.point).Nodup then
      match sourceSumMoney co (previous.map Previous.value), legacyShieldedIn co b,
          legacyValueOut co b with
      | some ti, some si, some vo =>
        match sourceCheckedAdd co ti si with
        | some vi =>
          if vo ≤ vi ∧ 0 ≤ vi - vo ∧ vi - vo ≤ co.subsidy.maxMoney then
            .ok ⟨b.version, false, vi - vo, b.flows previous⟩
          else .error "legacyAmounts"
        | none => .error "legacyAmounts"
      | _, _, _ => .error "legacyAmounts"
    else .error "previous"

def legacy (co : Consensus) (height : Nat) (c : Cursor)
    (previous : List Previous) : Except String Legacy :=
  match V5Projection.decodeExact c with
  | .ok b => legacyBody co height (.v5 b) previous
  | .error _ =>
    match V6Projection.decodeExact c with
    | .ok b => legacyBody co height (.v6 b) previous
    | .error _ => .error "framing"

end Zcash.Experimental.NU8.Fees
