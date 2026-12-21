# Changelog

## Experimental NU8 selection

- Choose among known checked histories on either side of activation. A
  locally future block can be retried without losing its reception rank.
- Recheck replacements from the retained common ancestor. Preserve the
  published branch, including PQ outputs and both funding balances, on
  failure. [Selection](docs/qualification.md#experimental-nu8-selection)
  is opt-in and does not change public-network support.

## Experimental shielded candidate effects

- Derive Sapling, Orchard and Ironwood effects from original V5–V7 block
  bytes and a supplied parent. Check anchors, ordered freshness, accounting
  and tree construction. [The component](docs/qualification.md#experimental-shielded-candidate-effects)
  keeps old-format authorization obligations explicit and does not enable NU8.
- Report capability, budget, supplied-input, rule, provider and checked
  authorization failures separately. A bad request no longer discards later
  JSONL results. Qualify same-parent recovery with nonempty authorizations.

## Experimental V7 PQ authorization

- Check format 0, scheme 1 PQ spends and report exact per-input costs over
  the original typed-coin request. The [opt-in gate](docs/qualification.md#experimental-v7-pq-authorization)
  exercises the ZIP-cited Bonsai verifier on genuine transaction signatures.
  This does not enable historical NU8 validation or install a proposed state.
- Recover the successful PQ instruction run and final stack for each original
  input. The opt-in probe now reports script refusal reasons and phases, with
  a position for instruction failures. Qualification compares rejected and
  accepted Bonsai inputs and retains a separately pinned observer binary.

## Experimental original block construction

- Frame V1–V7 blocks, compute transaction and authorization commitments,
  and compare header claims against a supplied retained parent.
- Derive the V5–V7 resolver manifest from the block. The stable decoder and
  full NU8 refusal are unchanged.
- Bind finished V7 shielded answers to original block positions. The block
  qualification distinguishes resolver transport, parent-cut mismatches
  and exact framing failures from computation refusals.
- Qualify V5/V6 resolver budgets in source order. Separate shielded
  preparation and evidence decoding failures from mismatched calls and
  correctly associated negative verifier observations.
- Distinguish interpreted Orchard and Ironwood completion from the
  correctness of a returned binding key. Check Sapling's computed key
  and decode evidence before admitting represented inputs.

## Integrity contract storage

- Reduce the size of `requirements/current-contract.json` without changing
  the selected semantic digest or requiring Git LFS. The verifier also reads
  previously issued expanded contracts.

## Experimental V7 shielded authorization

- Verify Sapling, Orchard and Ironwood proofs and individual signature
  messages against one resolved V7 proposal with `v7_authorization_probe`.
- Qualify original inputs, consumed matrices and failure handling with
  `v7-shielded-authorization`. This neither executes transparent inputs nor
  enables NU8 block acceptance.
- Review a paired clean source and evidence export with case-level records,
  nonzero pool balances, isolated proof-flag and activation controls. A timed
  out or oversized provider exchange returns no partial coverage.
- Distinguish RedPallas SpendAuth from Binding in verified Orchard and
  Ironwood obligations and in the assumptions for binding extraction.

## Experimental V7 legacy authorization

- Execute original V7 legacy inputs with the resolved signing and accounting
  coins. Check every nonempty signature operand, even when key search skips it.
- Inspect ordered Script records with `v7_legacy_probe`. This does not execute
  PQ inputs, verify shielded authorization, or publish a candidate.
- Distinguish invalid transcripts from checked Script rejections. Rejection
  identifies the failing input and preserves the parent for a fresh retry.
- Require freshly elaborated proofs and include the historical Script, signing,
  resolution and complete-validator boundary checks in the review delivery.

## Experimental typed coin resolution

- Resolve legacy and PQ inputs in one inventory, including outputs of earlier
  V5–V7 transactions. Use those coins for V7 signing and checked gross transfers.
- Inspect the conditional proposal with `typed_coin_probe` and qualify it with
  `typed-coins`. This does not install state or authorize a spend.
- Keep pre-Overwinter legacy outputs with raw creator version 7 usable,
  even when left unspent. Modern V7 and PQ origins still require activation.
  Report changed rejection stages separately from changed proposals.

## Experimental V7 transaction digests

- Construct ZIP 248 transaction IDs, authorizing-data commitments and
  variant-zero signing messages from a bounded transaction and typed
  supplied coins. Inspect all sites or select one by bundle, role and index.
- Add the opt-in `v7-digests` qualification and detached review. Neither
  digest construction nor a matching supplied outpoint authorizes a spend.
- Prove checked success for fallible hash providers. Distinguish unchanged
  challenges from rejected replies, require type-exact mutation evidence,
  and qualify both transparent context bounds.
- Keep non-hashing index probes out of reply rejection counts. Check
  supplied-coin wire errors in each operation's actual order and report
  malformed input batches separately from typed signing failures.

## Historical Script checks on the experimental branch

Require the same source-bound V5/V6 Script execution as the stable library in
both mixed-block finishers. Keep pre-V5 validation and the configured NU8
cutoff unchanged. The experimental payload readers do not authorize V7 spends.

## Experimental V7 transparent payloads

- Inspect the original legacy and PQ input, output and authorization records
  of transparent bundle `(0,0)`. Preserve shared output numbering, per-kind
  input indices, optional fields and unknown bytes through reconstruction.
- Add the opt-in `v7-transparent` qualification and include it in complete
  portable review. This does not enable NU8 or extend fee or spend validation.
- Require the audited V7 build for `fees-nsm`. Check fee refusal on valid
  transparent bodies and recovery on the next request, including in portable review.

## Personalized BLAKE2b-256

- Add a pure Lean implementation and prove that its raw digest agrees with
  the byte-level model for every personalization and message. The in-process
  provider now discharges the corresponding batch truthfulness premise.
  External hashing and transport retain their existing trust boundaries.
- Add `adversarial --domain blake2b256` to check the compiled pure provider,
  including offsets past byte 255, high counter words and shielded V5 identity.

## ZIP 229 V6 transaction digests

- Compute separate TxID, authorization, and checked signing digests from
  selected original V6 bytes. Ironwood remains independent of Orchard, and
  each present shielded anchor contributes only to authorization.
- Derive the selected historical record and signing context from the original
  occurrence and checked earlier records, including V6 predecessors. Keep
  Script and parent-history fidelity external.
- Add the `v6-zip229-digests` qualification gate. V5 digest semantics and the
  V1–V5 whole-block commitment boundary are unchanged.

## Overwinter V3 signature digests

- Compute ZIP 143 digests from exact V3 bytes and explicit signing context.
  Prove the selected preimages, original-field binding, and staged
  personalized BLAKE2b composition under truthful primitive replies.
- Bind historical transparent signing amounts to the selected spent output.
  Keep script execution, signature checking, and transaction admission
  separate. Compare the staged library with pinned vectors and zcashd.

## Sapling V4 byte semantics

- Read mixed V1, effective-V2, V3, and V4 blocks. Unflagged raw `4` still uses
  effective V2; flagged V4 requires group `0x892f2085`.
- Preserve the original signed Sapling balance, per-spend anchors, complete
  Sapling descriptions, Groth16 JoinSplits, and both independent authorization
  tails. Derive ordered historical Sapling fields and the entire original
  transaction-ID preimage from an indexed block occurrence.
- Check executed envelope dispatch and compare three original Sapling blocks
  and independent synthetic fixtures through the pinned native project path.
  V5/V6 bodies, signing, cryptographic verification, and admission remain separate.

## Overwinter V3 byte semantics

- Read lossless envelopes and exact mixed V1, effective-V2, and V3 payloads.
  Complete unsupported envelopes retain the original word and any group ID;
  a truncated group is reported separately.
- Derive historical V3 fields, indexed transaction sizes, and the original
  preimages for block fingerprints, header IDs, and transaction IDs. Raw
  expiry is retained independently of contextual admission.
- Compare both original Overwinter Mainnet vectors and independent structural
  fixtures with the pinned native parser. V4–V6 bodies, signature hashing,
  cryptographic verification, and ancestry remain separate.

## Effective-V2 and Sprout byte semantics

- Frame mixed legacy V1 and effective-V2 blocks from original bytes. Unflagged
  versions `2` through `0x7fffffff` keep their raw word and use the effective-V2
  body layout, including one authorization tail only when JoinSplits are present.
- Preserve complete 1,802-byte BCTV14 JoinSplits and distinguish unsigned wire
  amounts from native signed amounts. Check compressed-point lead bytes
  separately from parsing and from cryptographic validity.
- Derive complete historical records and indexed transaction extents. Compare
  original configured Sprout and Mainnet bytes, and independent synthetic
  controls, with pinned native observations without claiming consensus admission.

## Header and all-V1 block payloads

- Prove independent raw header and counted all-V1 block codecs, including
  original-byte reconstruction, ordered transaction extents and same-offset
  locality. Keep header version and Equihash admission separate.
- Derive the complete historical block record without supplied transaction
  offsets. Bind the block fingerprint, header ID and each transaction ID to
  their original byte ranges, and compare the whole typed native record.
- Require original Mainnet genesis and asymmetric multi-transaction checks
  against pinned pre-Canopy zcashd, including the native nonce and solution.
  These are representation checks, not consensus admission.


## Legacy V1 byte semantics

- Prove bounded unsigned and signed field codecs, canonical full-u64
  CompactSize, opaque slices and counted composition. Standalone monetary
  and message bounds remain separate from raw representation.
- Preserve every transaction version-word bit and select only unflagged raw
  `1` for the complete V1 body codec. V1 provides exact and prefix parsing,
  source spans, and exact byte and materialized-value round trips.
- Prove V1 prefix locality when surrounding bytes or view limits change at
  the same start. Restricting the limit to the consumed endpoint gives an
  exact parse; a proper suffix still fails exact framing.
- Derive the historical record from the bounded V1 bytes in Lean. Bind the
  supplied digest to the exact original slice and reject a mismatching native
  projection. Block framing and digest implementation remain external.
- Require fixed byte controls and an original Mainnet genesis comparison
  against pinned pre-Canopy zcashd. No additional consensus admission or
  history claim.

## Historical consensus rules and coverage

- Decode positive compact targets through the full unsigned 256-bit range,
  including fitting exponent-33/34 encodings. Keep canonical re-encoding,
  work calculation, and profile target admission distinct.
- Derive ZIP 207 funding periods from the first halving of the schedule,
  including late Blossom. Preserve signed periods and the NU7 partial-period
  stretch; a scheduled cutoff alone does not opt into NU7.
- Clarify that coinbase-spend shielding follows the deployment policy, not
  Canopy activation.
- Show the conditional branch-authorization operation in legacy as well as
  modern era queries without broadening what its proofs establish.
- Track the Mainnet/Testnet experimental transaction reservation as an open
  source/native authority difference, without adding an admission rule.

## Historical transaction versions

- Admit positive, representable unflagged versions before Overwinter without
  applying the relay version cap. Retain the raw version for identity and
  derive legacy V1/V2 layout separately.
- Require the Overwinter flag for V5/V6 authorization and V6 Ironwood.
  Cover the corrected version rule with independent source witnesses and
  regressions for both executable-only and coupled source/executable caps.

## Semantics library

- Specify historical difficulty over chronological ancestors, with independent
  median and signed-division semantics, bidirectional Lean refinement, and
  exact retained-cache content.
- Correct the historical selector boundary and expose scoped semantics,
  proof directions, native assumptions, and remaining dependencies from
  the ordinary requirements catalog.
- Prove full-history difficulty from retained-cache provenance, strengthen exact
  median and arithmetic probes, and distinguish scoped provision coverage from
  rule ownership and native/application assumptions.
- Keep the legacy difficulty calculator in test support and expose the shared
  Rust/C++ Script interpreter route in the native inventory.
- Classify the scoped NU7 budget and reserve equivalences in both directions,
  keep execution-history refinement conditional and one-way, and distinguish
  executable properties from source consequences.
- Require compiled controls that reject circular difficulty witnesses through
  the shared executable median and the calculator refinement.

## NU7

- Qualify historical NU7 in separate configured primary and live-funding
  histories, with source accounting and explicit native refinement premises.
- Retain accepted fee and reissuance transitions with their actual parents,
  discriminating public accounting vectors, and a reproducible source handoff.
- Cover every finalization rejection in the committed reserve preservation
  claim and audit the ordinary specification ownership boundary.
- Use one qualification and evidence handoff guide for all network upgrades.

## NU6.3

- Extend configured history through NU6.3 with V6 authorization, separate
  Ironwood state and native receipts, six-coordinate accounting, and History V3.
- Move the first unsupported historical upgrade to NU7 and extend public
  funding profile comparisons to that boundary.
- Add a genesis-continuous NU6.3 fixture, independent digest and history
  checks, and native circuit and pool-binding experiments.

## Initial commit
