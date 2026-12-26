import Zcash.Experimental.NU8.Acceptance.Lifecycle

open Zcash.Experimental.NU8.Acceptance Zcash.Experimental.NU8.Acceptance.Lifecycle
open Zcash.Experimental.NU8.Authorization.Shielded.Ironwood
open Zcash.Pools.Orchard.Statement Zcash.Pools.Orchard
open Zcash.Primitives Zcash.Primitives.Ironwood Zcash.Primitives.Ironwood.Deployment

/-- An external client can use the proof branch without providing any
compatibility axiom for the realized Action operations. -/
theorem concreteOriginal {m p plan es u} {use : AcceptedUse m p plan es u}
    {actIndex effect action row witness other}
    (site : RowAt use actIndex effect action row)
    (relation : ActionRelation Pallas.group (Nullifier.primitives other) .postNu63 row witness) :
    (nullifierSite u.ordinal actIndex effect).field.span.extract u.tx.cursor.bytes = (concreteKey witness).toWireBytes :=
  site.concreteBytes relation

/-- In particular, the handle remains stale even for the identical edge. -/
theorem oldHandleCannotReapply {before after : Zcash.Experimental.NU8.Selection.Book}
    (fresh : before.current.generation < after.current.generation) (edge : RetainedCore.Edge) :
    RetainedCore.applicable (handleController after) edge
      (RetainedCore.handle (handleController before) edge) = false := retiredHandle fresh

#check @select
#check @consume
#check @ScopeAt.excluded
#check @ScopeAt.installed_balance
#check @Creation.source
#check @exclude_same_note
#check @publishedParent
