import Zcash.Experimental.NU8.Spec
import Zcash.Transaction.V7.Envelope.LocalityProofs
import Zcash.Transaction.V7.Envelope.PayloadProofs
import Zcash.Transaction.V7.Envelope.ReadbackProofs

/-!
Experimental ZIP 248 outer envelope only. Open `Zcash.Transaction.V7.Envelope`.
`decodePrefix` and `decodeExact` retain raw branch/expiry words. `decodeChecked`
also requires a nonzero branch and expiry ≤ 499999999; none selects an upgrade.
Use `View.join` for original occurrences, `runPayload` for exact bounded handoff,
and `encode` on `View.materialize` for checked reconstruction. No opaque payload
is interpreted as a known bundle or as a digest. Not a Mainnet acceptance API.
-/
