module

import Zcash.Experimental.NU8.Monetary.Accounting

namespace Zcash.Experimental.NU8.Monetary.Examples

open Zcash.Chain.Historical.Monetary (Note Spend Batch Inventory)
open Zcash.Types

private def legacy : Coins.Coin := ⟨⟨11,0⟩,.legacy ⟨11,ByteArray.empty⟩,80,true,5,none⟩
private def pq : Coins.Coin := ⟨⟨12,2⟩,.pq ⟨13,0,1,77⟩,82,false,7,none⟩
private def sapling : Note := ⟨⟨.sapling,7,0⟩,55,5⟩
private def first : Note := ⟨⟨.orchard,8,2⟩,56,7⟩
private def second : Note := ⟨⟨.orchard,8,3⟩,56,3⟩
private def received : Note := ⟨⟨.ironwood,10,1⟩,56,6⟩
private def cut := Inventory.initial [sapling,first,second]
private def selected : Batch := ⟨[⟨.orchard,90,7,some first.occurrence⟩],[received]⟩

private def before (s : Acceptance.State) : Acceptance.State :=
  { s with
    entries := [(legacy.point,legacy)]
    transparentValueBalance := 15
    sprout := { s.sprout with valueBalance := 2 }
    sapling := { s.sapling with valueBalance := 99 }
    orchard := { s.orchard with valueBalance := 20 }
    ironwood := { s.ironwood with valueBalance := 0 }
    deferredValueBalance := 8
    fdldf := 0
    nsmValueBalance := 31 }

private def after (s : Acceptance.State) : Acceptance.State :=
  { before s with
    entries := [(legacy.point,legacy),(pq.point,pq)]
    transparentValueBalance := 35
    orchard := { s.orchard with valueBalance := 13 }
    ironwood := { s.ironwood with valueBalance := 6 }
    deferredValueBalance := 9
    fdldf := 4
    nsmValueBalance := 29 }

-- A finite accounting control, not a purported accepted block. The two
-- same-word Orchard outputs differ in position and value. The PQ coin must
-- enter the total, while both lockboxes and the stored reserve remain separate.
example (s : Acceptance.State) :
    (cut.advance selected).outstanding = [sapling,second,received] ∧
    Agreement (before s) cut (after s) (cut.advance selected) 7 ∧
    assetValue (after s) (cut.advance selected) + 7 = assetValue (before s) cut + 22 ∧
    ledgerDeficit (after s) (cut.advance selected) = ledgerDeficit (before s) cut + 7 := by
  have agrees : Agreement (before s) cut (after s) (cut.advance selected) 7 :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨by decide,agrees,rfl,agrees.deficit⟩

end Zcash.Experimental.NU8.Monetary.Examples
