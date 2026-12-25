# Concrete Pallas (opt-in)

Use this sibling of `lean/` for public verification data. It requires the same
Lean 4.37.1 installation and a separately pinned Mathlib. Nothing in `lean/`
requires this package. The historical verifier and consensus rules are unchanged.

```sh
cd pallas
lake build
(cd client && lake build pallas_client && .lake/build/bin/pallas_client)
```

`client/` is a separate package whose only direct dependency is `zpoonPallas`.
Exercise the linked binary: `lean --run` alone does not test native module
initializers. Both closed curve enumerations must remain proof-only.
Import `ZpoonPallas.Concrete` for arithmetic alone, or `ZpoonPallas` for the
original-block operations. For example, `[V, V]` with balance `1` leaves `V`:

```lean
import ZpoonPallas.Concrete
open ZpoonPallas Zcash.Pools.Orchard.Statement

example (xs : List Point) (b : Int) :
    toSW (bindingKey xs b) = (xs.map toSW).sum - b • toSW valueBase := by
  rw [bindingKey_eq, bindingKey_spec]
```

## Interpretations

- `pointEquiv`, `toSW`, `fromSW` identify the existing represented point with
  the full CompElliptic short-Weierstrass Pallas group. `affine_nonzero`
  justifies both affine restrictions. Identity projects to `(0,0)` but isn't
  an affine solution. `card_eq` checks the order using the upstream prime and
  fibre bound and a kernel-checked slope certificate for `[r](-1,2) = 0`.
- `decodeField` checks the base modulus (no reduction). `decode`, `decodeBytes`
  and `encode` use the original little-endian 32 bytes, not display hex.
  `decodeBytes_iff`, `decode_iff`, `decode_none_iff`, `faithful`, `refused`
  and `encode_eq` give totality, exact acceptance and canonical readback. A
  malformed width, non-square, out-of-range x or sign-only word gives `none`.
  Zero decodes to identity. The Action plan, not the decoder, excludes identity
  for the spend and ephemeral keys while allowing an identity commitment.
- `group`, `laws`, `toSW_scaleInt` and `toSW_scaleBits` distinguish signed
  integers, 255-bit representatives and the scalar field. `canonical_lift`
  preserves canonical base-field values. `addBytes`, `scaleBytes` and
  `bindingKeyBytes` refuse malformed arguments rather than skip them. Every
  commitment counts. `bindingKey_eq` removes the zero randomness term from
  the executable fold. `bindingKey_perm` does **not** permute source records.
  Money-range admission is separate. This isn't constant-time signing code.
- `FixedBaseAgreement` names exactly the encoded group hashes of `v` and `r`
  at `z.cash:Orchard-cv` and `G` at `z.cash:Orchard`. `protocolBases_iff`
  connects those three agreements to `Primitives.ProtocolBases`. The points
  are checked on-curve; there is no theorem implementing general hash-to-curve.
  `vendor/NOTICE` records the source port; no Vesta optimization is assumed.

## Checked historical route

Supply the **original complete block**, the owning deployment's `Era` and the
actual resolved verification `Job` (including ordered prevouts), not a newly
serialized transaction or a receipt. `ZpoonPallas.Historical.preflight` checks
the block identity, branch, transaction index, pool and optional transaction
span and calls the existing `buildPlan`. `bundleBindingKeyBytes` returns just
the key. `bundleBindingKey`, `bundleBindingKeyMath` and `sourceActionReadback`
relate it and the ordered verification rows to that original occurrence.

For live V5/V6 use run `lake env lean --run HistoricalWorker.lean` as the local
JSONL peer. In `historical_checked.py`, pass one-request/one-reply exchanges
for a configured `historical-canopy-reference --primitives` and that local
peer to `verify_action_occurrence(native, local, historical_request(raw, era,
job, transaction_span))`. The native worker must have completed its pinned
profile handshake. Preserve session ownership and serialize this exchange.
Projection precedes preflight; the **pre-execution** plan must match the receipt,
then Lean checks the receipt and SDK readback again. `checked` applies only to
this job. A contradictory report is `integration_error`, not a consensus
verdict. Native rejection and service failures are separate. No state is installed
by this driver.

`ExecutedAt.ofConfirmed` supplies the successful local execution premise.
`acceptedUse`, `actionAuthorization` and `actionInstalledDeltas` compose with
the original receipt owner and installed-pool result. The remaining premises
include reported SDK calls and their proof/signature meanings, execution and
receipt coverage, admitted context and parent, unrelated native receipts, and,
for conditional balance, fixed-base agreement and extraction/security. A JSON
observation is not a proof of these premises. No SDK soundness, hidden-note
ancestry or new public-chain acceptance is claimed.

## Scoped qualification

From `pallas/`, after `lake build`, use new output directories:

```sh
lake build +Zcash.Meta.CompilerLowering:olean
lake env lean -o .lake/build/lib/lean/HistoricalWorker.olean HistoricalWorker.lean
lake env python3 -B qualification/inventory.py "$OUT/audit"
python3 -B qualification/order_certificate.py | cmp - ZpoonPallas/Order/Trace.lean
lake env python3 -B qualification/arithmetic-controls.py --output "$OUT/arithmetic"
```

The Rust reference requires a provisioned rustc 1.91.0 and offline locked
crates. It shares the production Rust primitives; an independent integer and
original-byte reference in `tools/` also checks the mathematical results.
The mutation overlays are disposable and never production substitutions.
`inventory.py` checks the private bodies, runtime redirects, principal axioms
and module artifact groups separately from case comparisons. Rebuild before
running it; a recorded hash alone proves neither execution nor correctness.

For retained cases see `qualification/history_qualification.py --help` and
`qualification/sdk_trace.py --help`. The latter builds a separate read-only
instrumentation of the exact registry archive, never the active SDK. Set
`ZPOON_SDK_TRACE` to a new empty file for its paired replay. It checks ordered
signature inputs, proof bytes and the actual ten fields per instance, including
the zero extension of earlier nine-row logical inputs. Keep its stream and
binary identities distinct from the ordinary native run.
