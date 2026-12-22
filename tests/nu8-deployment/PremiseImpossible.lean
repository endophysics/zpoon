module
import Zcash.Experimental.NU8.Acceptance.Progress

open Zcash.Experimental.NU8.Acceptance

-- This deliberately proves non-inhabitation only under the impossible mutant.
example {m q x plan build r} (source : Admitted m q x plan build r) : False :=
  source.impossible
