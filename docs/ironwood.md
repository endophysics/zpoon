# Single-bundle Ironwood verification

Use the [ordinary Git dependency](public-api.md) on `zcashLean`, subdirectory
`lean`, with Lean 4.37.1. The [example](../examples/public/IronwoodClient.lean)
uses these imports from a file **without** a `module` header. The attributed
[upstream port](../lean/vendor/NOTICE) still uses Lean's older module format.
The normal `lake build` includes the public entries; `import Zcash` remains
usable from module-system files and does not import the heavy certificates.

```lean
import Zcash.Primitives.Pallas
import Zcash.Primitives.Ironwood
import Zcash.Validation.Historical.Ironwood
import Zcash.Chain.Historical.Ironwood
import Zcash.Experimental.NU8.Acceptance.Ironwood
```

## What the entries establish

- `Zcash.Primitives.Ironwood.Invocation` is parametric. `Input.check_iff`
  relates the typed decision to the upstream single-bundle predicate in both
  directions. `Supported` requires a post-NU6.3 input, a positive Action count
  below 65536, the source length `2720 + 2272 * count` and the circuit domain.
  Rows are ordered ten-cell columns. Pallas is the application group; its base
  field is the Vesta scalar field. Vesta is the verifier group. The public
  primitive entry adds wire readback, key transport and `postNu63`. The proof
  reader must consume the entire byte span. A captured key description, URS
  and transcript are not proof of the identity of production parameters.
- `Zcash.Validation.Historical.Ironwood.Replay` compares original Action
  bytes and an independently observed boundary. `runInput_sound` and
  `run_sound` preserve `Boundary.Transcript`, the description, input and
  formal acceptance. `SelectedUse.inputAt_eq` derives the same typed input
  from the parsed block, ordinal, pool, revision and source rows. `publish`
  requires the original observation including signatures. `formalOfMixedStep`
  applies that equation; no caller-supplied equality of verifier rows is needed.
- `Zcash.Pools.Orchard.Statement.Ironwood` relates the independent Action
  relation to the circuit. `Zcash.Primitives.Ironwood.Deployment.Knowledge`
  requires a matching represented producer, selected basis, parsed proof,
  coins and transcript, and primitive compatibility. `Matches.alternatives`
  retains the failure branch. Do not infer recovered witnesses from a verifier
  result. `Zcash.Chain.Historical.Ironwood.contribution` applies the installed
  history result to the original transaction and the negative pool delta.
  It retains accepted history, provider and adapter meaning, event exclusions,
  fixed-base agreement, binding-signature extraction, transcript association
  and opening non-equivocation. It is not a native refinement, outer-batch
  theorem, security bound or replacement for ordinary consensus dispatch.

- On the experimental branch, `Zcash.Experimental.NU8.Acceptance.Ironwood.consume`
  selects the accepted V7 occurrence through coverage, the resolved frame and
  the pool. Its typed verifier reads the proof in that transaction. Indexed
  Action and binding sites retain their own messages. The fee result names the
  original envelope and depends on the corresponding group, signature meaning
  and binding conditions. It is not a new unconditional ancestry claim.

## Build and check

Follow [development setup](development.md). Start with an empty project build,
unset `LEAN_PATH`, `LEAN_SRC_PATH` and `LEAN_SYSROOT`, and use the committed
Mathlib lock. Only caches for the exact upstream selection may be reused.
The [source selection](../tools/ironwood/locks/sources.json) and the original
[upstream manifest](../tools/ironwood/locks/ironwood.json) serve different
purposes. The only active Lake lock is `lean/lake-manifest.json`.

From the repository root, set `OUT` to an absolute, writable scratch directory:

```sh
python3 -B tools/ironwood/check.py build Zcash +Zcash.Meta.IronwoodAudit ironwood_compare \
  +Ironwood.Snark.Fixtures.SingleAction.Honest.ProofBytes \
  +Ironwood.Snark.Fixtures.MultiAction.Honest.ProofBytes
python3 -B tools/ironwood/audit.py --all-public "$OUT/public"
python3 -B tools/ironwood/controls.py
python3 -B tools/zpoon.py check
```

Check mode compares selected locks, never updates them. For a deliberate
change, use `audit.py --all-public DIR --candidate`, inspect the statements,
owners, native certificate ranges, original bodies, substitutions, their
proofs and targets, and review `tools/zpoon.py contract ironwood-axioms`
separately. Select only individually justified locks before updating the
repository contract with `python3 -B tools/zpoon.py contract update --apply`.
`native_decide` trust is endpoint-specific. In particular the upstream order
and keygen certificates are not the shared Pallas order proof. Constructor
indices have a separate compiler-shape check. The observed h424 witness is a
privileged qualification client, not a public axiom or a consensus premise.

## Bounded runs and portable review

`NATIVE_ARCHIVE` names the sealed native `.tar.xz`. `NATIVE` is its extracted
directory. With the pinned build above, use a fresh output directory:

```sh
python3 -B tools/ironwood/qualify.py "$NATIVE_ARCHIVE" "$OUT/comparisons"
cp "$OUT/comparisons/h424.json" lean/.lake/h424.json
python3 -B tools/ironwood/audit.py Recorded "$OUT/recorded"
```

The `ironwood_compare` executable reads one or more JSON job files. The wire
schema `zcash.ironwood.comparison.v1` distinguishes `unsupported`,
`inputMismatch`, `keyMismatch`, `formalReject` and `formalAccept`. A missing
or stopped checker, timeout or malformed job is operational, not a proof
rejection. A matched report requires a canonical `checkerSha256`; its syntax
is not authentication. Accepted work records are structural counts, not
cryptographic cost or throughput. The signature-only negative can pass proof
verification without yielding an accepted transaction.

On macOS, set `JOB` to the supplied positive `proofs/client/nu8-job.json`.
Use the full commit ID of the selected source. This checks the focused client
first, then builds and runs a separate, linked, one-dependency client:

```sh
python3 -B tools/public_consumer.py --git-url "file://$PWD" --revision "$(git rev-parse HEAD)" \
  --target focused_client --target ironwood_client --ironwood-job "$JOB" --report "$OUT/client.json"
```

For **recorded-only** review, independently verify capsule hashes, extract
under `source`, `native`, `proofs`, then run with Python 3.11 or later:

```sh
python3 -B source/nu8/tools/ironwood/review.py source native proofs
python3 -B source/nu8/tools/ironwood/reader_controls.py native proofs
```

The reader checks associations and inventories, not a new verification or
build. Add `--checker PATH` to the controls for live typed JSON decoding.
Use the original immutable native observations only at their reported pins;
`tools/ironwood/native/replay.sh NATIVE BUILD NEW_RUN` needs the identified
workers and a fresh output path. An enclosing acceptance or chain replay
is not performed by that command.
