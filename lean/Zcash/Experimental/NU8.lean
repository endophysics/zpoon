import Zcash.Experimental.NU8.Spec
import Zcash.Transaction.V7.Envelope.LocalityProofs
import Zcash.Transaction.V7.Envelope.PayloadProofs
import Zcash.Transaction.V7.Envelope.ReadbackProofs
import Zcash.Transaction.V7.Shielded.LocalityProofs
import Zcash.Transaction.V7.Shielded.ReadbackProofs
import Zcash.Transaction.V7.Shielded.Reassemble
import Zcash.Transaction.V7.Shielded.SiteProofs
import Zcash.Experimental.NU8.Zip219.BatchProofs

/-!
Experimental ZIP 248 framing. Open `Zcash.Transaction.V7.Envelope`.
`decodePrefix` and `decodeExact` retain raw branch/expiry words. `decodeChecked`
also requires a nonzero branch and expiry ≤ 499999999; none selects an upgrade.
Use `View.join` for original occurrences, `runPayload` for exact bounded handoff,
and `encode` on `View.materialize` for checked outer reconstruction.

`Zcash.Transaction.V7.Shielded.project` additionally pairs all three understood
shielded variants, exposes source-backed signature sites and retains the opaque
remainder. Neither operation constructs a digest or decides Mainnet acceptance.

`Zcash.Experimental.NU8.Zip219.run` consumes a supplied deployment, parent cut,
Sapling balance and ordered cursor manifest. Its per-transaction component
decisions and checked public transition do not select a complete NU8 policy.
-/
