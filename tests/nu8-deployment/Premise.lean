module
import Zcash.Experimental.NU8.Acceptance.Progress

open Zcash.Experimental.NU8.Acceptance

-- Freeze the constructor interface, independently of any successful validator.
example {m q x plan build r} (source : PreparedSource m q x)
    (construction : ConstructibleState m q x)
    (obligations : Obligations m q x plan build r) : Admitted m q x plan build r :=
  ⟨source, construction, obligations⟩
