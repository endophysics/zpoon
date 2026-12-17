module

public import Zcash.Experimental.NU8.Fees.ModernSpec
public import Zcash.Transaction.V7.Shielded.Projection

@[expose] public section

namespace Zcash.Experimental.NU8.Fees
open Zcash.Encoding.Fields Zcash.Transaction.V7

def checkFee7 (m : Int) (v : Envelope.View) : Bool :=
  if isCB7 v then delta v 5 ≥ 0 && delta v 5 ≤ m
  else delta v 5 ≤ 0 && -delta v 5 ≤ m

def checkRemoval7 (m : Int) (v : Envelope.View) : Bool :=
  delta v 6 ≤ 0 && -delta v 6 ≤ m

def declare7 (m : Int) (c : Cursor) : Except String Envelope.View := do
  let (v, _) ← (Envelope.decodeExact c).mapError (fun _ => "framing")
  if Registry7 v then
    if checkFee7 m v then
      if checkRemoval7 m v then
        if Balance7 v then .ok v else .error "balance"
      else .error "removal"
    else .error "fee"
  else .error "registry"

instance (f : Zip219.Facts) : Decidable (Zip219.Permitted true f) := by
  unfold Zip219.Permitted; infer_instance

def checkBundleDirection7 (x : Option (Shielded.Owned Shielded.Protocol.View)) : Bool :=
  x.isNone || enabled Shielded.Protocol.enableSpends x || enabled Shielded.Protocol.enableOutputs x

def bind7 (m : Int) (c : Cursor) (v : Envelope.View) : Except String Shielded.Projection := do
  if Transparent7 v then
    let p ← (Shielded.decodeWithBudget ⟨Envelope.Budget.forCursor c,c.remaining⟩ c).mapError (fun _ => "shielded")
    if Linked7 v p then
      if Zip219.Permitted true (saplingFacts p) then
        if BundleRange7 m p then
          if Direction7 p ∧ (checkBundleDirection7 p.orchard && checkBundleDirection7 p.ironwood) = true
          then .ok p else .error "direction"
        else .error "bundleRange"
      else .error "zip219"
    else .error "shielded"
  else .error "transparent"

end Zcash.Experimental.NU8.Fees
