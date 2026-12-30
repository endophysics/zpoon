module

public import Zcash.Experimental.NU8.Spec
public import Zcash.Transaction.V7.Envelope.LocalityProofs
public import Zcash.Transaction.V7.Envelope.PayloadProofs
public import Zcash.Transaction.V7.Envelope.ReadbackProofs
public import Zcash.Transaction.V7.Shielded.LocalityProofs
public import Zcash.Transaction.V7.Shielded.ReadbackProofs
public import Zcash.Transaction.V7.Shielded.Reassemble
public import Zcash.Transaction.V7.Shielded.SiteProofs
public import Zcash.Transaction.V7.Transparent.LocalityProofs
public import Zcash.Transaction.V7.Transparent.ReadbackProofs
public import Zcash.Transaction.V7.Transparent.Reassemble
public import Zcash.Transaction.V7.Transparent.IndexProofs
public import Zcash.Experimental.NU8.Zip219.BatchProofs
public import Zcash.Experimental.NU8.Fees.CompositionProofs
public import Zcash.Experimental.NU8.Coins.AccountingProofs
public import Zcash.Experimental.NU8.Economics
public import Zcash.Experimental.NU8.Acceptance.SaplingLifecycle.Local
public import Zcash.Experimental.NU8.Selection.BatchPublication
public import Zcash.Experimental.NU8.Coins.LegacyProofs
public import Zcash.Experimental.NU8.Authorization.Shielded.VerifiedInputs
public import Zcash.Experimental.NU8.Authorization.LegacyRejectionProofs
public import Zcash.Experimental.NU8.Authorization.PQ.Proofs
public import Zcash.Experimental.NU8.Authorization.PQ.ConcreteProofs
public import Zcash.Experimental.NU8.Block.Proofs
public import Zcash.Experimental.NU8.Policy.CoveredTimingProofs
public import Zcash.Experimental.NU8.ShieldedState.Proofs
public import Zcash.Transaction.Digest.V7.Proofs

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

`Authorization.Shielded.prepare` constructs all V7 shielded jobs on that
resolution. `finish` checks ordered verifier replies; it neither installs
the proposal nor decides anchor membership, Script or PQ authorization.

`Authorization.Legacy.check` additionally checks a scoped dynamic Script
transcript for every V7 legacy input. A Script refusal requires an exact
replayed prefix ending at the reported input; association and replay errors
are not refusals. Primitive truth is separate from replay. This component
neither executes PQ inputs nor installs a candidate.

`Authorization.PQ.check` consumes reached operations only, on the same
source/resolution. ZIP 274 verification is specified independently of
the conditional native implementation premise. PQ cost projections are
not a complete block sigop count, or admission of other input kinds.

`Block.decodeExact` computes both commitments from one original V1–V7
block. `Block.check` compares the original claims in a supplied retained
context. `Block.Resolver.submit` derives all V5–V7 occurrences in order.
`Policy.preflight` selects the configured successor from the supplied parent
and original header. `Policy.submit` and `Policy.staged` check the bound
transparent coverage and combined resources, never replacing the parent.
These operations do not enable NU8 or install the proposal.
-/
