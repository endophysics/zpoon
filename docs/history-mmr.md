# Checked history commitments

`Zcash.Commitments.History` separates the ZIP 221 / ZIP 258 node message,
ordered perfect-subtree frontier, temporary left bag, final digest, and padded
historical cache. `makeLeaf`, `appendPlan`, and `rootPlan` construct the
messages. `Plan.eval` runs them under the caller's BLAKE2b-256 interpretation.
The empty frontier has no root. `importPlan` verifies local geometry,
canonical entries, the epoch range, and the claimed digest; it does not
establish accepted ancestry. Storage uses zero padding at native historical
widths; neither entry framing nor padding is hashed.

`Zcash.Validation.Historical.CheckedHistory.finalize` completes the actual
prepared block. It uses the retained history for the header check and the
same post-block pool outputs that acceptance installs. Only after a full
comparison with the constructed history can the native receipt participate in
installation. `finalizeRaw` additionally verifies the original header and
pool activity of every serialized transaction occurrence. It does not derive
all fields of the historical projection. The staged historical worker is
selected by the bounded runner with `ZPOON_HISTORY_BLAKE2B`. It checks the
exact replies for the old-epoch and candidate-epoch plans before publishing
state. Legacy worker callers without this selection retain the old finalizer.

A malformed native history receipt and a well-shaped receipt that disagrees
with the construction are distinct operational failures, not block verdicts.
An independently established bad header commitment is still a rejection.
Neither publishes state. In checked mode only missing receipt coverage retains
the preparation for retry; a failed primitive reply retires the stream before
the next preparation can use it. It cannot remove a block from accepted history.

`finalize_epoch_step` preserves the interpreted epoch segment given the
parent's ancestry; `executionHistory_sound` establishes it along this route
from genesis. Header hashing, post-block note roots, authorization, other
native verification, and BLAKE2b truth are separate interpretations.
`truthful_stages_finalize` connects checked traces to pure execution; an
exact echo of a wrong 32-byte digest is not a truthful primitive response.

The selected Rust `zcash_history` 0.6.0 operation agrees on nonoverflowing
work. Its `U256 +` panics at `(2^256−1)+1`; Lean follows ZIP 221's permitted
modular result. The SDK comparison is a component observation, not admission
of an overflow history. Native cache capacity and stage budgets are separate
from the mathematical MMR.

The bounded gate distinguishes typed numeric and raw structural cases from
original-block admission. It compares exact case observations against
independent expectations, including original V5/V6 pool activity, and
rejects omitted cases even when Lean exits successfully. Original blocks also
exercise native receipt failure and checked-worker recovery through a newly
started primitive process.

## Integration with ZIP 229 digests

- The shared BLAKE2b transport keeps history carry, bag, and root roles
  separate from digest roles. ZIP 229 one-shot requests preserve the version
  tag and signing-request ordinal; `--history-lines` refuses either field.
- The total `appendCompactSize64` now lives beside `appendLE` so the source
  specification does not import checked decoding. Its name and bytes are
  unchanged; the existing executable import still exposes it.
- Both downstream examples and both qualification gates run independently.
  The checked history adapter does not replace transaction signing or
  combined-commitment construction.
- Reconcile the authored requirements before regenerating the selected
  contract and coverage. Results are bound to their source and executable
  identities; qualifying either branch alone does not qualify the merge.
