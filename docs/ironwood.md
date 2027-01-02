# Ironwood verification and historical acceptance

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
```

## What the entries establish

Ironwood V3 recovery is not earlier Orchard V2 recovery. Even with the
fixed Action proof revision, the V5 recovery rule applies only before
NU6.3. See [eligibility and installed plaintexts](historical-validation.md#earlier-orchard-and-ironwood-are-distinct).

- `Zcash.Primitives.Ironwood.Invocation` is parametric. `Input.check_iff`
  relates the typed decision to the upstream single-bundle predicate in both
  directions. `Supported` requires a post-NU6.3 input, a positive Action count
  below 65536, the source length `2720 + 2272 * count` and the circuit domain.
  Rows are ordered ten-cell columns. Pallas is the application group; its base
  field is the Vesta scalar field. Vesta is the verifier group. The public
  primitive entry adds wire readback, key transport and `postNu63`. The proof
  reader must consume the entire byte span.
- `Zcash.Validation.Historical.Ironwood.Local` is the opt-in proof gate.
  `Local.check` needs only the typed `Input`, not a native verdict, key or
  observation. `Local.check_iff` equates its `.accepted` verdict with both
  `Supported b` and `b.Accepted postNu63`. Unsupported revision, count or
  circuit domain produces `.unsupported`; a wrong-length or otherwise
  invalid proof on an in-domain statement produces `.invalid`. A process
  error or exhausted runtime budget is not one of these verdicts.
- `Zcash.Validation.Historical.Ironwood.Replay` is the separate comparison
  adapter. `runInput_iff_local` requires exact original proof bytes, count,
  canonical columns, description and transcript in addition to the local
  accept result. The legacy JSON protocol still reports a noncanonical
  proof length as `unsupported` and retains its comparison mismatch codes.
  `SelectedUse.inputAt_eq` associates the same typed input with the parsed
  block, ordinal, pool, revision and source rows. The comparison-specific
  `publish` still requires the original observation including signatures.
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
  theorem or security bound.
- `Zcash.Chain.Historical.Ironwood.LocalAcceptance` is the opt-in installed
  path, separate from the single-bundle comparison. The historical and
  retained workers distinguish proof-only and full-local routes.
  `--local-ironwood` checks post-NU6.3 proofs locally and requires
  a signature-only native receipt. `--local-action-authorization` also runs
  the concrete RedPallas checks on the returned occurrence and requires no
  proof or signature authorization receipt for it.
  See [worker choices and commands](historical-validation.md#local-action-authorization-on-historical-and-retained-paths).
  `validateWithLocalIronwoodM_source` identifies the result and local proof
  inventory **returned by** the pure (`Id`) staged branch checker. `Site.original` and
  `Site.formal` bind its original bytes and rows to the pinned verifier's
  acceptance. In proof-only mode signature truth still needs the corresponding
  authenticated receipt and its representation law. Local equations do not
  imply knowledge, binding, signature security or an opening.
- `publishLocalIronwood` connects pure retained publication to the selected
  authenticated cut, newly checked replacements and greatest work over
  eligible retained contenders. `LocalOpened.retainedOriginAtCut` reads an
  older leaf from this same checked path. Its local suffix carries both
  tree checks, Script, recovery and JoinSplit completion without a second
  native proof receipt. The inherited common cut remains a separate trust
  boundary. `localCreatorProof` distinguishes that cut from a newly checked
  creator. `Finished.Source.ledgerDelta` accounts for
  the actual installed transition. `LocalInstalled.openFinishedBundle` uses
  the same proof at its returned slot for conditional opening, balance and
  lifecycle conclusions. It keeps matching producer, extraction, binding
  and opening laws explicit; nothing at runtime recovers private data or
  proves those laws.

The compile-only consumers distinguish pure checking from worker IO:

```sh
python3 -B tools/public_consumer.py --target IronwoodLocalAcceptanceClient --target IronwoodLocalPublication --target OrchardHistoricalAuthorization
```

The second client uses the legacy import `Zcash.Runtime.Historical.LocalPublication`.
`historicalLocalIronwood_installed` starts at the local-only `redjubjub_history`
IO return. Under original-frame preparation, the parent invariant and the
primitive exchange laws, the staged result itself supplies `Finished.Completed`,
the installed transition and the ledger delta. The public consumer extends the
prior history and applies `openFinishedBundle` at that result’s scheduled slot.
The pure replay comparison alone would not establish this identity.
`attemptWithLocalIronwood_completed` uses the actual configured worker’s IO
return and per-call provider exchanges. Successful completion records the
residual shapes. Where signatures remain external, their truth additionally
requires authenticated replies for that attempt or replayed edge and the
per-site representation law. A malformed reply in a refused attempt is not a premise
of the next successful attempt. `publishLocalIronwoodM` checks the fresh suffix
of the returned publication, retaining the ticket, rewind and greatest-work
comparison. A nonpublishing return does not install private progress.
`publishLocalIronwoodM_healthyAfterFailure` uses the returned book in the same
IO sequence, not a fresh start or a promise that a retry must succeed.

## Pinned deployment material

The full-local historical gate uses `Zcash.Primitives.Ironwood.Selected`.
The revision is selected again for each original occurrence on replay:

| Validated deployment | Logical instance | Proof span | Opening argument |
|---|---|---|---|
| Orchard NU5 through NU6.1 | 9 cells | Read the verifier prefix inside the declared proof bytes; do not require exhaustion | No extraction from this circuit. Require a separate creator relation or a certified cut. |
| Orchard NU6.2 | 9 cells | Exact | Requires the fixed revision's own extraction and binding premises. |
| Orchard NU6.3 onward and deployed Ironwood | 10 cells | Exact | Requires the matching post-NU6.3 premises. |

Each reader consumes `2720 + 2272 * actionCount` bytes. A truncated prefix
is invalid. The original reader's treatment of a suffix does not shorten
the original wire span, alter the signing message, or relax transaction
framing. A zero padding cell is not a tenth logical input to an older
statement. `--local-ironwood`, `--compare-ironwood`, and the standalone
post-NU6.3 comparison keep their original, narrower domain. The full-local
gate does not fall back to those routes.

`tools/ironwood/native/deployment.py` compares the pinned descriptions,
parameters, commitments and absorbed scalars for all three revisions with
Lean. The historical adapter selects the revision
from the validated era and pool: Orchard uses its original key before NU6.2,
the fixed key at NU6.2, and the post-NU6.3 key at NU6.3 and supported NU7;
Ironwood is present only in V6 at those latter eras. Orchard V5 and V6
therefore use the same key at the same era, while the two pools remain
distinct occurrences. A new era needs an explicit policy selection.

The source of the selection is `verify_action_bundle` and
`PreparedActionVerification::verify` in the historical native worker. At the
[Zebra pin](../toolchains.lock.toml) `534549fe6b4c851b4785515fd03380cbea9e1a23`,
`zebra-consensus/src/primitives/halo2.rs` defines
`VERIFYING_KEY_NU6_3_ONWARD` as Orchard
`VerifyingKey::build(OrchardCircuitVersion::PostNu6_3)`. The historical worker
requires the parsed bundle's pool/version and branch to match the bound
upgrade before choosing that static key. The pinned Orchard 0.16.0
`src/circuit.rs` builds Vesta `Params::new(11)`, synthesizes an empty
`PostNu6_3` circuit, and passes both to Halo2 0.4.1 `keygen_vk`. The Orchard
`orchard_v3` and `ironwood_v3` SDK bundle versions select that circuit; the
`orchard_v2` bundle does not. No proof, Action count or instance data
participates in the key generation.

The [deployment capture tool](../tools/ironwood/native/deployment.py) checks
the production lock and authenticates both crate archives. Read-only exports
from their key generator run without supplying any proof. The Lean readback
compares the exact compact key description, its structural interpretation,
the verifier's blinding factors, permutation geometry and delta, every
monomial generator, `w`, `u`, and the ten Lagrange generators actually
reached by instance commitment. It checks the full native `Params::write`
fingerprint against the [native selection record](../tools/ironwood/native/reuse.json).
The selected description's SHA-256 is
`834bf3d625bfafcf0490d53c3f4ee5cdde577b958ce548111e69181fae5d3c5a`;
the native parameter serialization is 131140 bytes, SHA-256
`1eab6f93a080ce41b908d935c04bd2e3ed1ac23f277c15d11c499d56d28fa0f7`.
The native key's absorbed scalar and Lean's computed scalar both encode as
`99b4fa5429bf1f72bbba9c1620e201206287d2cc6373012d5bb99fedb7f72205`.

`Deployment.key` independently relates the captured structural key to the
formal Action circuit and basis for arbitrary Action counts.
`Deployment.commit` relates the captured commitment function to that
circuit's Lagrange commitments on all columns of width at most ten.
Those proofs and the finite byte comparisons serve different purposes:
the comparisons bind the artifacts to the pinned Rust source selection; they
are not a universal refinement of Rust/Halo2 or authentication of an
arbitrary production binary. Applying the identification elsewhere requires
the same material and source selection.

The post-NU6.3 verifier uses the original ordered column per Action:
anchor, `cv.x`, `cv.y`, `nf`, `rk.x`, `rk.y`, `cmx`, spend-enabled,
output-enabled, cross-address-disabled. Source decoders enforce canonical
point and field encodings and nonidentity `rk` and ephemeral key; the
ephemeral key itself is not a column cell. The checker recomputes instance
commitments, checks the structural key description, parses the entire proof
with the upstream canonical Vesta point/scalar reader, and assembles the
Vesta MSM equation. It uses `Halo2-Verify-Key` for the description digest and
`Halo2-Transcript` for the tagged BLAKE2b-512 transcript with `Challenge255`
scalar reduction. The MSM uses the upstream compiler substitution proved
equal to its modeled operation. There is no native proof callback, hash
provider, key file or observed transcript in the local proof gate. Source
association, residual signatures, and installation remain separate
obligations; the primitive equivalence is not whole-worker completeness.

## Build and check

Follow [development setup](development.md). Start with an empty project build,
unset `LEAN_PATH`, `LEAN_SRC_PATH` and `LEAN_SYSROOT`, and use the committed
Mathlib lock. Only caches for the exact upstream selection may be reused.
The [source selection](../tools/ironwood/locks/sources.json) and the original
[upstream manifest](../tools/ironwood/locks/ironwood.json) serve different
purposes. The only active Lake lock is `lean/lake-manifest.json`.

To reproduce the proof-independent material comparison, use the two crate
archives in the native selection record, the pinned Rust 1.100.0 toolchain
and populated Cargo cache, and a fresh scratch directory:

```sh
LEAN_NUM_THREADS=2 RAYON_NUM_THREADS=2 \
  python3 -B tools/ironwood/native/deployment.py "$ORCHARD_CRATE" "$HALO2_CRATE" "$OUT/deployment"
```

To repeat the historical default and comparison runs after moving the
evidence, copy `action-modes/inputs` into a fresh packet and pass
`--bins` to `tools/ironwood_comparison_controls.py --packet PACKET run
--host HOST --prior PRIOR --bins BIN`. Use absolute paths; `PRIOR` is the
host's `local-action` directory. `BIN` supplies `redjubjub_history`,
`historical-canopy-reference`, `sha256-batch` and `blake2b256-batch`.
Their hashes must match the prior capture. The profile comes from the
current checkout; the residual gate is staged in the new packet.
For a fresh fixture, run `--miner` once on either host instead of copying
the inputs. Pin that build with `--miner-sha256 HEX` before `run` or
`check` on both hosts. Reuse the same mined inputs on the second host.
The detached delivery reader always uses the original fixture miner pin.
For JoinSplit replay, pass the local paths to `--branch`, `--native`,
`--sha` and `--blake`. Neither reader needs the producer checkout.

For the focused local proof check, use separately retained original
comparison jobs containing a nonempty Ironwood and multi-Action Orchard
source. Only their `source` objects are read; the test also checks an earlier
revision, wrong-length proof, same-length noncanonical point and reordered
Action rows:

```sh
cd lean
LEAN_NUM_THREADS=2 lake --offline --no-ansi --fail-fast build +Zcash.Runtime.Ironwood.Transport
LEAN_NUM_THREADS=2 lake env lean --run ../tools/ironwood/clients/LocalProof.lean "$ORCHARD_JOB" "$IRONWOOD_JOB"
```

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
The Pasta order and Action keygen proofs use only ordinary Lean axioms.
The four static fixture checks on the adaptive knowledge-error bound are
a separate native dependency. Constructor indices have a separate
compiler-shape check. The observed h424 witness is a privileged qualification
client, not a public axiom or a consensus premise.

`Ironwood.Snark.Keygen.Certificate` checks the compiler's ordered fixed
assignments and copy schedule, the inverse scalar transforms and the
commitments to the captured monomial basis. It checks all ten captured
Lagrange generators, 29 fixed columns and 15 permutation columns. The
verification-key bridge retains the bundle's own Action count. None of
this identifies the deployed key without the deployment premise.

The witness inputs and generators are untrusted. To reproduce them from
the repository root, use a fresh `OUT` directory:

```sh
(cd lean && lake --offline env lean --run ../tools/ironwood/ActionCertificateInputs.lean "$OUT")
python3 -B tools/ironwood/generate_action_certificate.py "$OUT/coefficients"
python3 -B tools/ironwood/generate_fixed_rows.py "$OUT/rows" --constants "$OUT/constants"
python3 -B tools/ironwood/generate_region_writes.py "$OUT/regions"
python3 -B tools/ironwood/generate_permutation_rows.py "$OUT/rows" --copies "$OUT/copies"
(cd lean && lake --offline build +Ironwood.Snark.Keygen.Certificate:olean +Ironwood.Snark.Keygen.CertificateMsmControls:olean)
```

Use an absolute `OUT` path. The generators overwrite the corresponding
witness files, not the selected locks. The opt-in proof build caches each
column separately. On Apple silicon, individual dense arithmetic leaves
took 62–80 seconds and their aggregate took 12 seconds. These are proof
elaboration times, not verification costs per transaction.

## Bounded runs and portable review

`NATIVE_ARCHIVE` names the sealed native `.tar.xz`. `NATIVE` is its extracted
directory. With the pinned build above, use a fresh output directory:

```sh
python3 -B tools/ironwood/qualify.py "$NATIVE_ARCHIVE" "$OUT/comparisons"
cp "$OUT/comparisons/h424.json" lean/.lake/h424.json
python3 -B tools/ironwood/audit.py Recorded "$OUT/recorded" --candidate
```

`locks/Recorded.json` is historical only. It binds the H424 input, an older
package configuration and a retired Vesta native certificate. Use the
reader shipped with those source and proof capsules to review them. Current
qualification refuses that ledger; it does not strip the old root or credit
an old run to the new toolchain. The command above requires the exact pinned
input and produces a **candidate**, not a passing check. To reselect it,
review the complete new statements, sources, runtime and certificate
closures, then run `audit.py Recorded` without `--candidate` against the
new selection. This privileged client is never part of `--all-public`.

The `ironwood_compare` executable reads one or more JSON job files. The wire
schema `zcash.ironwood.comparison.v1` distinguishes `unsupported`,
`inputMismatch`, `keyMismatch`, `formalReject` and `formalAccept`. A missing
or stopped checker, timeout or malformed job is operational, not a proof
rejection. A matched report requires a canonical `checkerSha256`; its syntax
is not authentication. Accepted work records are structural counts, not
cryptographic cost or throughput. The signature-only negative can pass proof
verification without yielding an accepted transaction.

On Darwin or Linux, set `JOB` to the supplied positive `proofs/client/main-job.json`.
Use the full commit ID of the selected source. This checks the focused client
first, then builds and runs a separate, linked, one-dependency client:

```sh
python3 -B tools/public_consumer.py --git-url "file://$PWD" --revision "$(git rev-parse HEAD)" \
  --target focused_client --target ironwood_client --ironwood-job "$JOB" --report "$OUT/client.json"
```

Add `--ironwood-local` to check the selected post-NU6.3 deployment without
consulting the job's native `boundary`. The client applies `Local.check_iff`
to the same typed input it verified and reports `localAccept`, not the
comparison route's `formalAccept`. This standalone check does not install a
block. The legacy `IronwoodLocalAcceptanceClient` target separately
elaborates the public same-occurrence and retained-acceptance theorems.

For **recorded-only** review, independently verify capsule hashes, extract
under `source`, `native`, `proofs`, then run with Python 3.11 or later:

```sh
python3 -B source/main/tools/ironwood/review.py source native proofs
python3 -B source/main/tools/ironwood/reader_controls.py native proofs
```

The reader checks associations and inventories, not a new verification or
build. Add `--checker PATH` to the controls for live typed JSON decoding.
Use the original immutable native observations only at their reported pins;
`tools/ironwood/native/replay.sh NATIVE BUILD NEW_RUN` needs the identified
workers and a fresh output path. An enclosing acceptance or chain replay
is not performed by that command.
