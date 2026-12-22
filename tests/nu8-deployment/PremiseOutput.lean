module
import Zcash.Experimental.NU8.Acceptance.Progress
open Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.ShieldedState

example {m q x plan build r} (source : Admitted m q x plan build r)
    (trees : TreesAt) (different : trees ≠ x.trees) : False :=
  different (source.outputAgreement trees)
