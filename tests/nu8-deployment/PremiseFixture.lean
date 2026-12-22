module
import Zcash.Experimental.NU8.Acceptance.Progress
open Zcash.Experimental.NU8.Acceptance

example {m q x plan build r} (source : Admitted m q x plan build r)
    (otherHeight : q.before.height ≠ 600) : False :=
  otherHeight source.fixture
