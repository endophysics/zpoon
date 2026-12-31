import Zcash.Experimental.NU8.Acceptance.Lifecycle
import Zcash.Experimental.NU8.Acceptance.LocalActionCheckFormal
import Zcash.Meta.IronwoodAudit

open Zcash.Experimental.NU8.Acceptance.Lifecycle

run_cmd Zcash.Meta.IronwoodAudit.report #[
  ``direct, ``select, ``localSites, ``RowAt.concreteBytes, ``consume,
  ``ScopeAt.relation, ``ScopeAt.alternatives, ``ScopeAt.excluded, ``ScopeAt.installed_balance,
  ``OriginFailure, ``origin_or_failure, ``Creation.source, ``Creation.retained_source,
  ``historical_opening, ``historical_local_opening, ``CreationRow.modern_opening,
  ``InsertedAt.extend, ``exclude_repeat, ``exclude_same_note,
  ``AnchorCut.transport, ``currentTipHandle, ``retiredHandle, ``publishedParent,
  ``publishedInstalled, ``CreationRow.old_opening, ``ScopeAt.protocol_accounting,
  ``Prefix.ofRetained, ``selectTransition, ``ScopeAt.protocol_lifecycle,
  ``Zcash.Experimental.NU8.Acceptance.LocalActionCheck.Residual.formal,
  ``Zcash.Experimental.NU8.Acceptance.LocalActionCheck.Residual.consumedModern]
