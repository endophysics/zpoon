module

public import Zcash.Pools.Actions

@[expose] public section

namespace Zcash.Pools.Ironwood

/-- Ironwood's configured NU7 projection also admits its cross-address flag. -/
def OfflineShape (bundle : Option Actions.Bundle) : Prop := Actions.Shape 7 bundle

instance (bundle : Option Actions.Bundle) : Decidable (OfflineShape bundle) :=
  inferInstanceAs (Decidable (Actions.Shape 7 bundle))

end Zcash.Pools.Ironwood
