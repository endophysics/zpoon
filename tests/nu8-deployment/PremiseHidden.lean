module
import Zcash.Experimental.NU8.Acceptance.Progress
open Zcash.Experimental.NU8.Acceptance

example {m q x plan build r} (source : Admitted m q x plan build r) :
    ∃ b : Backend Id, ∃ t : Ready q, validateM b q = .ok t :=
  source.hidden
