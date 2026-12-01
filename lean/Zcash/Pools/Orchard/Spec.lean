import Zcash.Pools.Actions

namespace Zcash.Pools.Orchard

/-- Configured NU7 Orchard retains only the two Orchard flags. -/
def OfflineShape (bundle : Option Actions.Bundle) : Prop := Actions.Shape 3 bundle

instance (bundle : Option Actions.Bundle) : Decidable (OfflineShape bundle) :=
  inferInstanceAs (Decidable (Actions.Shape 3 bundle))

end Zcash.Pools.Orchard
