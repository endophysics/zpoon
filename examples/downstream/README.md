# Downstream Lean examples

Run `lake build` from this directory to build the examples as a separate package against Zpoon's public library.

## Experimental shielded candidate effects

Run `lake build V7State`. [`V7State.lean`](V7State.lean) reads the candidate's
balances, exact maps, fresh keys and ordered commitments from `construct`.
`contextual_trees` requires represented parent trees and identifies the three
proposed frontiers, roots and counts. `authorized_sapling` and
`authorized_actions` use the same candidate and original occurrence to derive
the balance link and checked calls. Only the verified-statement conclusions
need adapter or verifier meaning. No example assumes block acceptance.

## Experimental V1–V7 blocks

Run `lake build V7Block`. [`V7Block.lean`](V7Block.lean) connects a V7 legacy
input to its actual execution, and a successful shielded `finish` to the
original ordinal, cursor, resolved row, signing plan and ordered answers.
Import `Zcash.Experimental.NU8` for `Block.finished_shielded` and its
conditional Sapling and Action consequences. See the [block and authorization
interface](../../docs/block-authorization/README.md) for what remains external.

## Experimental V7 transaction digests

Run `lake build V7Digests`. [The example](V7Digests.lean) checks a mixed
transaction and one with no transparent inputs through the local BLAKE2b
exchange. `signing_at` recovers the original bytes and the exact message at
any selected inventory position. `fallible_signing_at` needs only a
successful checked call and truth of returned primitive replies. The
example also refuses an unrelated empty batch and distinguishes a
required header failure. Its coins and signatures are synthetic;
see [scope and qualification](../../docs/qualification.md#experimental-v7-transaction-digests).

## Experimental ZIP 219

`lake build Zip219` checks [a supplied V5 withdrawal and V7 effecting-map
coinbase](Zip219.lean) immediately before and at a configured research
activation. Import `Zcash.Experimental.NU8`, not the historical validator.
The example consumes the checked prefix result. Its structural bytes are
not proof or signature vectors. See [component scope and the JSON
probe](../../docs/qualification.md#experimental-zip-219).

## Legacy V1 transaction bytes

[`LegacyV1.lean`](LegacyV1.lean) decodes a bounded slice, proves that re-encoding recovers the original bytes, and derives the historical transaction fields. Run `lake build LegacyV1` to check just this example.

- Import `Zcash.Transaction.V1.{Spec,Exec,Proofs}` for parsing and grammar proofs, and the sibling `SourceBytesProofs` and `ValueReadbackProofs` modules for the round trips.
- `decodeExact` requires one transaction to fill the slice. `decodePrefix` returns a cursor at the first unconsumed byte. Unsupported versions retain the original word and are not consensus rejections.
- Import `Zcash.Transaction.V1.LocalityProofs` to change surrounding bytes or the limit at a fixed start. The example uses `decodeExact_restrict_to_prefix` to obtain the same materialized transaction on an agreeing replacement buffer cut to the consumed endpoint.
- `Zcash.Validation.Historical.V1Projection{Spec,Exec,Proofs}` derives fields from the supplied slice. Block framing and the digest implementation remain caller responsibilities.

## Headers and all-V1 block payloads

[`LegacyV1Block.lean`](LegacyV1Block.lean) composes exact whole-block decoding
with the source transaction occurrence and historical V1 field derivation at
an index. Import `Zcash.Header.Wire.Proofs`, `Zcash.Block.V1.Proofs`, and
`Zcash.Validation.Historical.V1BlockProjectionProofs` for the public proofs.
The all-V1 decoder derives offsets from the payload; the caller supplies
digest functions, not a transaction-framing witness. Run `lake build LegacyV1Block`.

## Mixed V1 and effective-V2 block payloads

[`LegacySproutBlock.lean`](LegacySproutBlock.lean) derives the whole historical
record and the transaction at an original block index. Run `lake build
LegacySproutBlock`. The comparison takes digest functions and a typed native
record, not offsets, a transaction count, or a reconstructed payload. The
transaction codec retains raw unflagged versions above two; they use the
effective-V2 framing without normalizing the version word.

This is representation and record agreement, not proof verification,
consensus admission, or accepted history.

## Supported payloads through Overwinter V3

[`OverwinterBlock.lean`](OverwinterBlock.lean) starts with a whole original
payload and an index. It derives the V3 occurrence and complete transaction
record, including the parsed group and expiry, original byte size, and exact
transaction-ID preimage. Run `lake build OverwinterBlock`. The block can
contain V1, effective V2, or V3; framing does not determine height-specific
admission. Supply digest functions, not transaction boundaries.

## Sapling V4 payloads

[`SaplingBlock.lean`](SaplingBlock.lean) derives an indexed V4 occurrence from
successful exact whole-payload decoding. It retains the source discriminators,
signed Sapling balance, spend nullifiers and anchors, output commitments,
Groth16 Sprout fields, raw transaction-ID preimage, and exact size. Proof,
ciphertext, and signature bytes remain available by materializing the indexed
view from the original payload.

It also demonstrates the supported-byte identity path: a caller supplies one
single-SHA interpretation plus only raw-block and header callbacks, while Lean
derives ordered transaction IDs, the transaction Merkle root, pinned
tail-mutation status, duplicate-ID status, and comparison with the original
header root bytes. An indexed V4 transaction's historical DTO and Merkle leaf
are bound to the same identity from the original interval. For a round on
`n` leaves it sizes the parent-message list as `(n + 1) / 2`; full reduction
does not plan a round at a singleton root. This is a source/projection
boundary, not native acceptance or height-specific admission. Run
`lake build SaplingBlock`.

## ZIP 229 V6 original bytes

[`V6OriginalBytes.lean`](V6OriginalBytes.lean) starts with exact original block
bytes and a transaction index. It derives the restricted V6 source,
independently indexed Orchard and Ironwood authorization fields, and exact
byte reconstruction. Guarded record assembly derives the represented fields
from the selected occurrence. Even byte-identical transactions retain distinct
indices for the two external roles; the example does not compute V6
transaction IDs or authorization digests.
Run `lake build V6OriginalBytes`.

## ZIP 229 V6 transaction digests

[`Zip229.lean`](Zip229.lean) starts at an original block index and derives a
historical record with independently computed V6 identity and authorization
roles. Successful transparent and shielded signing wrappers prove the
independent V6 digest specification for the result, using the ordered
vector from preparation. The example attributes earlier V6 outputs and
retains separate Orchard and Ironwood action indices and 64-byte spans.

The example takes hash interpretations, a supplied parent and block DTO.
External Script-request fidelity is needed for provenance, not digest
correctness. The example neither verifies the signatures nor authenticates
the header or other unselected block suffix.
Run `lake build Zip229`.

## Personalized BLAKE2b-256

[`Blake2b256.lean`](Blake2b256.lean) supplies the pure Lean hash to the staged
V5 and V6 identity checks and to the separate history exchange. Their results
are interpreted against the byte model without a native-provider premise.
Run `lake build Blake2b256`.

For compiled execution, run `python3 tools/zpoon.py adversarial --domain
blake2b256 --case pure-provider` at the repository root. This builds
`blake2b256_smoke` in a fresh tree and checks fixed raw outputs, including
ZIP-244 vectors 2 and 0 (Sapling and Orchard). It records the toolchain,
binary SHA-256, inputs and per-case observations under a fresh `--run-dir`.
Omit `--case pure-provider` to run the three mutation controls too. Their
proof builds, selected-definition comparisons and digest mismatches are
separate evidence. Neither command runs a Rust provider or qualifies the V6
or history execution paths.

## V1–V6 block commitments

[`MixedBlockCommitments.lean`](MixedBlockCommitments.lean) starts at the
original block bytes and checked completion. It locates the full V6 DTO and
both digest leaves at the same index, with both tree relations and the actual
parent-selected header check. The caller supplies interpreted primitives and
retained context, not transaction roots. Run `lake build MixedBlockCommitments`.

## History MMR

[`HistoryMmr.lean`](HistoryMmr.lean) constructs and interprets a two-leaf
history, then composes a checked Canopy reset with the retained-parent header
rule. It supplies the primitive hash interpretation rather than an MMR
provider or a desired root. Run `lake build HistoryMmr`.

## Checked cross-pool accounting

[`CrossPoolComposition.lean`](CrossPoolComposition.lean) reads separate Orchard
and Ironwood contributions from supplied transaction fields. The independent
example releases seven units from Orchard and deposits six in Ironwood;
it makes no authorization claim. The accepted example starts at the exact
original block bytes and derives both pool effects, installed balances, and
the ledger delta from the real mixed completion. It requires accepted
ancestry and the existing hash interpretations and receipts, not an
assumption about the candidate's effect summary.
`exact_installed_action` selects the first original Action in either pool's
accepted bundle. It recovers its instance, spend signature, conditional
statement witness, pool-local net delta, and the same checked installation.
Extraction and commitment security are explicit premises.
Run `lake build CrossPoolComposition`.

## Ironwood coinbase recovery

`IronwoodRecovery.lean` uses the actual mixed observation and granular
primitive truth to read two original Actions and their completion records.
Distinct observed values imply distinct recovered notes. No whole-operation
recovery or hidden-balance premise is required. Run `lake build IronwoodRecovery`.

## Sapling coinbase recovery

`lake build SaplingRecovery` checks [the first-payment example](SaplingRecovery.lean).
It selects output zero from the original V6 coinbase and reads its recovered
recipient and unsigned value at the first funding decision. The decision can
leave the obligations unchanged: a permitted surplus is not a funding payment.
No SDK success, chosen plaintext or native recovery meaning is supplied.

## Sapling tree

`lake build SaplingTree` checks [the consumer](SaplingTree.lean).
`firstInstalled` uses exact raw-block acceptance, a represented parent
and an actual first original output. It gives that output's bytes and
position in the represented next sequence. `emptyBase` separately needs
the selected genesis root and frontier to agree with the interpreted empty
tree. Neither proves full anchor or nullifier history.

## Sapling inputs

`SaplingInputs.lean` starts from original V5 Spend and V6 Output indices.
It selects the corresponding proof and signature bytes, explicit verifier
rows and public contribution from the checked mixed result, without a
hidden-balance or verifier-soundness premise.

`SaplingBalance.lean` uses the stronger, conditional API to read both
witnesses at original V5 indices, a V6 Output-only net, and the complete
installed delta. `ModernSapling` excludes blocks containing V4 Sapling
bundles from the all-bundle conclusion. Run `lake build SaplingBalance`.

## Experimental V7 transparent projection

Run `lake build V7Transparent`. [`V7Transparent.lean`](V7Transparent.lean)
joins independent transparent and shielded projections to an original
coinbase occurrence on the same cursor. Its two-body example uses different
intervals of one buffer, not a block parser. These optional targets do not
extend the stable imports.

## Orchard and Ironwood note trees

[`NoteTrees.lean`](NoteTrees.lean) connects the original `cmx` occurrences
to the checked mixed completion for each owning pool. An append index
identifies an original commitment and its final leaf position. The
installed frontier, count and root represent the supplied parent
sequence extended by that pool's ordered stream. The history-leaf
handoff uses those same completion roots.

The example assumes the parent sequence representation and a Sinsemilla
interpretation. It does not derive past leaves from cache bytes, prove
Action validity, or authenticate accepted ancestry.
Run `lake build NoteTrees`.
