module

public import Zcash.Experimental.NU8.Coins.Types

@[expose] public section

namespace Zcash.Experimental.NU8.Coins

open Zcash.Transaction.Digest.V7

/-- The projections retain the exact stored payload and outpoint. The resolver
orders the vector legacy-first; neither projection accepts a second input. -/
def legacySpent (spent : List Coin) : List LegacySpentCoin :=
  spent.filterMap fun c => match c.payload with
    | .legacy o => some ⟨c.point, o⟩
    | .pq _ => none

def pqSpent (spent : List Coin) : List PQSpentCoin :=
  spent.filterMap fun c => match c.payload with
    | .legacy _ => none
    | .pq o => some ⟨c.point, o⟩

def signingCoins (r : Resolved) : Zcash.Transaction.Digest.V7.Coins :=
  ⟨r.frame.request.ordinal, legacySpent r.spent, pqSpent r.spent⟩

end Zcash.Experimental.NU8.Coins
