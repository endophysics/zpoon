module

import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.History

namespace Tests.NU8SaplingLifecycle

open Zcash.Experimental.NU8.Acceptance.SaplingLifecycle (chronological)

/-- Model-only coupled mutation: treat the storage direction as ledger
direction. The mutated selector itself compiles and returns a different
occurrence; there is no attempt to find collisions in protocol Pedersen. -/
private def newestFirst (read : α → List β) (recent : List α) : List β := recent.flatMap read

private def commitments (e : Nat) : List Nat :=
  if e = 4 then [12,12] else if e = 5 then [] else [19]

example : (chronological commitments [6,5,4])[0]? = some 12 := by decide
example : (chronological commitments [6,5,4])[1]? = some 12 := by decide
example : (newestFirst commitments [6,5,4])[0]? = some 19 := by decide
example : (chronological commitments [6,5,4])[0]? ≠ (newestFirst commitments [6,5,4])[0]? := by decide

/-- Reusing the selected old cut as the current inventory loses a nullifier
from a later accepted edge. The exact ordered stream retains both it and
any keys from earlier candidate Spends. -/
private def keys (e : Nat) : List Nat := if e = 6 then [31] else if e = 5 then [29] else []

example : 29 ∉ [7] ++ chronological keys [4] := by decide
example : 29 ∈ [7] ++ chronological keys [6,5,4] := by decide
example : 31 ∈ ([7] ++ chronological keys [6,5,4]) ++ [32] := by decide
example : 32 ∈ ([7] ++ chronological keys [6,5,4]) ++ [32] := by decide

end Tests.NU8SaplingLifecycle
