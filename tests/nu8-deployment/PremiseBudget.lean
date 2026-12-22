module
import Zcash.Experimental.NU8.Acceptance.Progress
open Zcash.Experimental.NU8.Acceptance

example {m q x plan build r} (source : Admitted m q x plan build r)
    (positiveJob : 1 ≤ q.input.job) : False :=
  (Nat.not_lt_of_ge positiveJob) source.budget
