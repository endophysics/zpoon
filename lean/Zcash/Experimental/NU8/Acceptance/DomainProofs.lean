module

public import Zcash.Experimental.NU8.Acceptance.Domain
public import Zcash.Experimental.NU8.Acceptance.StateProofs

@[expose] public section

namespace Zcash.Experimental.NU8.Acceptance
open Zcash.Chain.Historical Zcash.Header.Historical

theorem Supported.no_reseed {q : Scope} (s : Supported q) :
    q.before.reserve = q.before.nsmValueBalance := reserve_after_seed _ s.1.1 s.2.2.1

theorem successor_cutoff (s : State) (g : Nat) (x : Branch.Input) (late : 639 ≤ s.height) :
    ¬ Supported (scope s g x) := by
  intro h
  have expired : s.height + 1 < 640 := h.2.2.2.1
  omega


end Zcash.Experimental.NU8.Acceptance
