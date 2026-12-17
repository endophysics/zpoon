module

import Tests.WireSproutNative
import Zcash.Validation.Historical.LegacyBlockProjectionExec
meta import Tests.WireSproutNative
meta import Zcash.Validation.Historical.LegacyBlockProjectionExec

namespace Tests.WireEffectiveV2Native

open Tests.WireSproutNative

private def legacyFormat : Format Zcash.Block.Legacy.View Zcash.Transaction.Legacy.View where
  decodeExact digests cursor :=
    (Zcash.Validation.Historical.LegacyBlockProjection.decodeExact digests cursor).mapError reprStr
  check digests cursor native :=
    (Zcash.Validation.Historical.LegacyBlockProjection.check digests cursor native).mapError fun
      | .nativeMismatch => .nativeMismatch
      | error => .parse (reprStr error)
  headerSpan view := view.header.span
  countSpan view := view.countSpan
  transactions view := view.transactions
  span := Zcash.Transaction.Legacy.View.span
  version := Zcash.Transaction.Legacy.View.version
  inputs := Zcash.Transaction.Legacy.View.inputs
  outputs := Zcash.Transaction.Legacy.View.outputs
  joinSplits
    | .v1 _ => none
    | .effectiveV2 view => some view.joinSplits
  authorization
    | .v1 _ => none
    | .effectiveV2 view => view.authorization

def run := WireSproutNative.run legacyFormat "historical_effective_v2_probe"

end Tests.WireEffectiveV2Native

public def main := Tests.WireEffectiveV2Native.run
