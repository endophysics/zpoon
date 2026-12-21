module

public import Zcash.Experimental.NU8.Coins.Exec
public import Zcash.Validation.Historical.Types

@[expose] public section

namespace Zcash.Experimental.NU8.Coins
open Zcash.Types Zcash.Validation.Historical

/-- The retained historical output is embedded without changing any source field.
`none` identifies a parent entry, not a fabricated candidate occurrence. -/
def embedLegacy (u : Utxo) : Coin :=
  ⟨u.point, .legacy ⟨u.output.value, u.output.scriptPubKey⟩,
    u.originHeight, u.coinbase, u.originVersion, none⟩

/-- Preserve the actual keys and all the stored fields, in canonical map order. -/
def legacyEntries (old : UtxoTable) : List (OutPoint × Coin) :=
  old.toList.map fun (k,u) => (k,embedLegacy u)

end Zcash.Experimental.NU8.Coins
