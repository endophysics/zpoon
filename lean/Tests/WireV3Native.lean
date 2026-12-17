module

import Tests.WireSproutNative
import Zcash.Validation.Historical.SupportedBlockProjectionExec
meta import Tests.WireSproutNative
meta import Zcash.Validation.Historical.SupportedBlockProjectionExec

namespace Tests.WireV3Native

open Tests.WireSproutNative

private def supportedFormat : Format Zcash.Block.Supported.View Zcash.Transaction.Supported.View where
  decodeExact digests cursor :=
    (Zcash.Validation.Historical.SupportedBlockProjection.decodeExact digests cursor).mapError reprStr
  check digests cursor native :=
    (Zcash.Validation.Historical.SupportedBlockProjection.check digests cursor native).mapError fun
      | .nativeMismatch => .nativeMismatch
      | error => .parse (reprStr error)
  headerSpan view := view.header.span
  countSpan view := view.countSpan
  transactions view := view.transactions
  span := Zcash.Transaction.Supported.View.span
  version := Zcash.Transaction.Supported.View.version
  inputs := Zcash.Transaction.Supported.View.inputs
  outputs := Zcash.Transaction.Supported.View.outputs
  joinSplits
    | .legacy (.v1 _) => none
    | .legacy (.effectiveV2 view) => some view.joinSplits
    | .v3 view => some view.joinSplits
    | .v4 _ => none
    | .v5 _ => none
    | .v6 _ => none
  authorization
    | .legacy (.v1 _) => none
    | .legacy (.effectiveV2 view) => view.authorization
    | .v3 view => view.authorization
    | .v4 _ => none
    | .v5 _ => none
    | .v6 _ => none
  overwinterFields
    | .legacy _ => none
    | .v3 view => some ⟨view.groupId, view.groupSpan, view.expiryHeight, view.expirySpan⟩
    | .v4 _ => none
    | .v5 _ => none
    | .v6 _ => none
  includeOverwinterSpans := true

def run := WireSproutNative.run supportedFormat "historical_v3_probe"

end Tests.WireV3Native

public def main := Tests.WireV3Native.run
