module

import Lean
import Zcash.Transaction.Digest.V7.Context
meta import Zcash.Transaction.Digest.V7.Context

open Lean Zcash.Transaction

namespace Tests.V7AuthorizationIndex

private def bytes (value : Option ByteArray) : Json :=
  toJson (value.map fun b => b.data.toList.map UInt8.toNat)

/-- Actual context encoders only. No claim about a transaction with this many items. -/
private def observe (index : Option Nat) : Json := Json.mkObj [
  ("index", toJson index),
  ("signatureContext", bytes (V7.Shielded.context (some 0) index)),
  ("digestIndex", bytes (index.bind Digest.V7.indexBytes))]

#eval IO.println (Json.compress (toJson ([none, some 0, some 65534, some 65535, some 65536].map observe)))

end Tests.V7AuthorizationIndex
