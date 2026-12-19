# Original block and authorization interface

Import `Zcash.Experimental.NU8`. The block component owns original-byte
framing, header comparison and derivation of the resolver manifest. The
separate PQ component owns revealed-body execution, Bonsai verification,
receipts and coverage. Neither component needs the other to compile or
qualify. Neither result alone authorizes a block.

## Shared values

- `Coins.Occurrence` selects an ordinal, a bounded cursor on the original
  byte buffer and a signing selection. `Block.Resolver.manifest` derives one
  `.all` occurrence per block row, in order. Never supply another list or
  replace a cursor with a transaction re-encoding.
- `Coins.Resolved` contains the frame and the actual typed spent coins in
  input order. `Coins.Proposal` contains the resolved rows, signing results
  and economics, not installed state.
- `Authorization.normalize` requests all signing sites. `Authorization.submit`
  fixes the draft epoch and registry and submits that normalized request;
  the original parent is retained. `Authorization.Bound` ties a modern row
  to that request, index, signing computation, resolved coins and economic
  readback. A digest match alone does not give this relation.

## Joining results

For the same original block and checked header context, use
`Block.Resolver.request` with the original input job and budget, the same
retained parent cut and the supplied funding. `Block.checked_resolution`
and `Block.Resolver.bound_index` expose the corresponding proposal and row.
The original buffer, absolute start and end, ordinal, computed roots,
resolved inputs and all-sites signing context must agree. Keep the
commitment mode, retained history, deployment choice and parent/funding
fidelity as explicit external obligations.

`Block.finished_shielded` derives the inventory from the decoder and uses
that request for `Authorization.Shielded.prepare`. Successful `finish` gives
`Covered` for the very same plan and answers. Each position in the flattened
job list has the same job at that answer position, including repeated values.
The selected modern row gives `Planned` at the original ordinal. Sapling
and Action call lists, representations and conditional verifier consequences
come from the existing shielded owners, not from equality of identifiers.
See [the public consumers](../../examples/downstream/V7Block.lean) and
[qualification](../qualification.md#experimental-v1v7-block-construction).

V1–V4 are outside this resolver. V5/V6 retain their own economic rows, not
V7 shielded or legacy-input execution. A future original-block to PQ test
must use the same request, proposal, resolved row and signing context on
merged sources. Independent component receipts are not that test. No
anchor membership, full NU8 acceptance or state installation follows.
