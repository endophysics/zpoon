module

import Zcash.Validation.Historical.LocalTrees

namespace Zcash.Validation.Historical.LocalTrees

open Zcash.Pools.Orchard.NoteTree

private def merge (level : Fin 2) : Node → Node → Node :=
  mergeAction ⟨level.val, Nat.lt_trans level.isLt (by decide : 2 < depth)⟩

-- The third occurrence must carry the first two, in that order. The
-- supplied frontier stays typed; comparing only the count misses this.
example (a b c : Node) :
    Plan.eval merge (appendMany (fun _ => ()) (none : Frontier Node 2) [a, b, c]) =
      some (some (.right (merge 0 a b) (.left (.leaf c)))) := rfl

-- A swap changes the carried operand order, not the last leaf position.
example (a b c : Node) :
    Plan.eval merge (appendMany (fun _ => ()) (none : Frontier Node 2) [b, a, c]) =
      some (some (.right (merge 0 b a) (.left (.leaf c)))) := rfl

-- The inclusive capacity boundary and the first out-of-capacity append.
example (a b c d e : Node) :
    Plan.eval merge (appendMany (fun _ => ()) (none : Frontier Node 2) [a, b, c, d]) =
      some (some (.right (merge 0 a b) (.right c (.leaf d)))) ∧
    Plan.eval merge (appendMany (fun _ => ()) (none : Frontier Node 2) [a, b, c, d, e]) = none :=
  ⟨rfl, rfl⟩

end Zcash.Validation.Historical.LocalTrees
