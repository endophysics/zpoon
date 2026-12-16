import Zcash.Experimental.NU8.Spec
import Zcash.Transaction.V7.Envelope.LocalityProofs
import Zcash.Transaction.V7.Envelope.PayloadProofs
import Zcash.Transaction.V7.Envelope.ReadbackProofs
import Zcash.Transaction.V7.Shielded.LocalityProofs
import Zcash.Transaction.V7.Shielded.ReadbackProofs
import Zcash.Transaction.V7.Shielded.Reassemble
import Zcash.Transaction.V7.Shielded.SiteProofs
import Zcash.Transaction.V7.Transparent.LocalityProofs
import Zcash.Transaction.V7.Transparent.ReadbackProofs
import Zcash.Transaction.V7.Transparent.Reassemble
import Zcash.Transaction.V7.Transparent.IndexProofs
import Zcash.Experimental.NU8.Zip219.BatchProofs
import Zcash.Experimental.NU8.Fees.CompositionProofs
import Zcash.Experimental.NU8.Coins.AccountingProofs
import Zcash.Experimental.NU8.Coins.LegacyProofs
import Zcash.Transaction.Digest.V7.Proofs

/-!
Experimental ZIP 248 framing. Open `Zcash.Transaction.V7.Envelope`.
`decodePrefix` and `decodeExact` retain raw branch/expiry words. `decodeChecked`
also requires a nonzero branch and expiry ≤ 499999999; none selects an upgrade.
Use `View.join` for original occurrences, `runPayload` for exact bounded handoff,
and `encode` on `View.materialize` for checked outer reconstruction.

`Zcash.Transaction.V7.Shielded.project` additionally pairs all three understood
shielded variants, exposes source-backed signature sites and retains the opaque
remainder. `Zcash.Transaction.V7.Transparent.project` gives the legacy and PQ
lists, optional authorization and lock time, and indexed original fields.
`localChecks` does not resolve coins or execute either kind of script.
`Zcash.Transaction.Digest.V7.concrete` constructs ZIP 248 roots and optional
variant-zero messages from the bounded cursor. Its spent coins are supplied;
no V7 operation here decides Mainnet acceptance.

`Zcash.Experimental.NU8.Zip219.run` consumes a supplied deployment, parent cut,
Sapling balance and ordered cursor manifest. Its per-transaction component
decisions and checked public transition do not select a complete NU8 policy.

`Fees.declare7` reads a declaration only. `Fees.submit` checks the ordered
accounting slice and returns the original parent alongside a conditional
proposal or an error. Neither function authorizes a transaction or a block.

`Coins.submit` takes the original ordered transactions and a retained typed
inventory. It derives both the signing and accounting inputs and returns a
conditional proposal. Local inventory validity does not prove ancestry.
-/
