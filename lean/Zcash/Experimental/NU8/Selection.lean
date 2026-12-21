module

public import Zcash.Experimental.NU8.Selection.Managed

/-!
Opt-in selection over a locally observed set of checked historical and NU8
occurrences. `checked_publication` is conditional on the selected deployment,
actual native jobs and historical authorization of every eligible path and the
republished suffix. It does not assert network completeness, durability or
soundness of historical circuits. No stable worker imports this facade.
-/
