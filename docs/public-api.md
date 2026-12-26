# Using the pure Lean library

The Lake package is `zcashLean` under `lean/`. Pin the dependency and use
`leanprover/lean4:v4.37.1` in the client's `lean-toolchain`. For example,
start with [PublicClient.lean](../examples/public/PublicClient.lean) and
this `lakefile.toml`. Replace the URL with a repository containing the commit;
a local `file:///` remote works without any hosting service. Replace the
revision below with the full commit ID from that checkout (`git rev-parse HEAD`).

```toml
name = "zpoonPublicClient"
defaultTargets = ["public_client"]

[[require]]
name = "zcashLean"
git = "file:///absolute/path/to/zpoon"
rev = "<full commit ID>"
subDir = "lean"

[[lean_exe]]
name = "public_client"
root = "PublicClient"
```

For local development replace **all three** Git fields with
`path = "/absolute/path/to/zpoon/lean"`. Run `lake update` to provision,
then `lake build public_client`, `lake env lean --run PublicClient.lean`
and `.lake/build/bin/public_client`. Commit the resolved client manifest.
No ZPOON runtime, tests, native provider, Zebra or parameters are needed.
The package pins Mathlib and its complete Lake closure, even for a client
that imports no algebra modules. Lake may clone the whole repository;
that is not permission to import its verification harness.

From the ZPOON root, `python3 -B tools/zpoon.py consumer` runs both forms
against the working copy. For a fresh, isolated installation on macOS with
`sandbox-exec`, use `python3 -B tools/public_consumer.py --visibility` or
`python3 -B tools/public_consumer.py --git-url "file://$PWD" --revision "$(git rev-parse HEAD)"`.
The latter checks Lake's resolved revision and subdirectory. Both check imports
and deny network and original checkout reads after provisioning. The portable
quick command does not claim sandbox isolation. The separate
[downstream suite](../examples/downstream) includes integration examples with
runtime backends and external vectors; these are not pure install prerequisites.

## Reusable hashes

Import
`Zcash.Primitives.Blake2b.Digest` for
[standalone BLAKE2b](../examples/public/Blake2bClient.lean), or use
[the BLAKE2s leaf](../examples/public/Blake2sClient.lean). Neither leaf imports
validation or runtime code. `Zcash.Primitives.Blake2b.Proofs` provides the
whole-message refinements `hash256_eq_spec` and `hash512_eq_spec`.
See [source attribution](../README.md#license) for the original CC0 terms.
For the typed Zcash interfaces, import
`Zcash.Primitives.Blake2b256.Proofs`, `Zcash.Primitives.Blake2b512.Proofs` or
`Zcash.Primitives.Blake2s256.Proofs`. Use `hash` with exactly 16, 16 or 8 binary
personalization bytes respectively, or `unpersonalized` for all zeros. Results are
32, 64 or 32 raw bytes. These are separate unkeyed sequential modes, not prefixes
of each other. Each `hash_eq_model` applies to every message; the counters are
nonwrapping below 2^128 bytes for BLAKE2b and 2^64 bytes for BLAKE2s.

For SHA-256 and SHA256d, import `Zcash.Primitives.Sha256.Proofs`. `hash`
and `double` consume bytes, not hex strings. The [SHA client](../examples/public/Sha256Client.lean)
also uses `Transaction.Identity.PreV5.Concrete` to bind a V1 identity to an
interval inside a larger buffer. See [SHA refinement and limits](concrete-sha.md).
The pinned Git example above selects the stable shared library. For NU8 use
this branch's local package or pin its own revision.

## Concrete Pallas

Import `Zcash.Primitives.Pallas`. `decodeBytes_iff` equates success with
the original 32 little-endian bytes. `decodeBytes` rejects noncanonical
inputs; zero denotes the identity. `addBytes`, `scaleBytes` and
`bindingKeyBytes` propagate refusal. `bindingKeyBytes_encode` and
`bindingKey_spec` account for every commitment and subtract the signed
balance multiple of the value base. Algebraic permutation invariance
does not allow reordering Action occurrences.

Import `Zcash.Validation.Historical.Pallas` to use `realization`, `preflight`,
`acceptedUse` and `actionInstalledDeltas`. They retain the original block,
era, resolved job, occurrence, native meanings, receipts and state premises.
An inconsistent provider response fails correspondence, not consensus.
`protocolBases_iff` isolates `FixedBaseAgreement` at three sites; it does not
verify hash-to-curve, native cryptography or security. The selected
[Mathlib revision](../toolchains.lock.toml) and [curve port](../lean/vendor/NOTICE)
supply proof dependencies. The axiom and executable-substitution audits
are separate from dependency admission.

```sh
cd examples/public
lake build focused_client pallas_client
lake env lean --run PallasClient.lean
.lake/build/bin/pallas_client
(cd ../downstream && lake build PallasComposition NU8PallasComposition)
cd ../../lean
lake build +Zcash.Runtime.Historical.Pallas.Main +Zcash.Runtime.Pallas.Arithmetic
lake env python3 -B ../tools/pallas/inventory.py "$OUT/main-audit"
```

Set `OUT` to an absolute scratch directory. `pallas_historical` is the
explicit original-input worker. `pallas_arithmetic` is a qualification
target, not a verifier. Neither is imported by the public library.

## Deterministic RedPallas

`Zcash.Spec` exports the wire admission, role selection and challenge model.
The focused entry adds the curve equation and its refinement.

Import `Zcash.Primitives.RedPallas`. `verify role key message signature`
takes the 32-byte key, arbitrary message and 64-byte signature. Use `.spendAuth`
or `.binding`. `verify_iff` covers both outcomes against `Valid` for the
named points. `verify_iff_protocolValid` requires `RoleBaseAgreement` for
just that role. The raw algorithm allows identity points and zero S; the
Action rules separately prohibit identity `rk`. See the [executable
client](../examples/public/RedPallasClient.lean).

Import `Zcash.Validation.Historical.RedPallas` for `verifyBundle` (original
block, era and resolved job) or the opt-in `validateExact` and `validateExactM`.
Pass the SDK `Attachments` in receipt order, with `none` on unrelated jobs.
`Installed.localAuthorization` and `Authorized.signatures` recover the
original SpendAuth and Binding equations at each present V5/V6 bundle.
`Authorized.acceptedUse` additionally requires `AggregateMeaning` on the
same proof inputs. The installed-balance theorem still requires fixed bases,
extraction for a supported revision and commitment security. In particular,
compatibility with the pre-NU6.2 circuit does not establish its soundness.

```sh
python3 -B tools/public_consumer.py --target redpallas_client
cd lean
lake build redpallas_history redpallas_vectors +Zcash.Validation.Historical.RedPallas
lake env python3 -B ../tools/pallas/inventory.py --redpallas "$OUT/redpallas-audit"
.lake/build/bin/redpallas_history "$SHA_BATCH" "$BLAKE_BATCH" --redpallas-history "$INITIALIZE" --note-tree "$NATIVE"
```

The history actor takes the existing checked-history frames with a full
`actionAuthorization` on each Action receipt. It still requires the native
Item. Local failure against an affirmative Item is `disagreement`; local
success against a negative Item cannot distinguish a bad proof from a native
signature failure. No refusal publishes a new parent. The default actor
and the randomized pilot have no new publication authority.

## Ironwood formal route

Use the [Ironwood client](../examples/public/IronwoodClient.lean) with the
same `zcashLean` dependency and an ordinary, **non-`module`** Lean file.
The selected upstream verifier still uses the pre-module format. The
[public entries](ironwood.md) are explicit targets of the normal library
build, separate from `import Zcash`. A parser or hash client need not load
the verifier. `Zcash.Experimental.NU8.Acceptance.Ironwood.consume` also
requires the accepted resolved frame and the separately indexed signature
sites. No formal check replaces native acceptance or signature checks.

## Source and build identity

The quick command and the isolated clients read Lean module headers from the
installed package. They follow ordinary and meta imports transitively, check
`lean --deps` for each source and record resolved module artifacts. They reject
`Tests`, `Zcash.Runtime` and `Zcash.Meta` dependencies. A phase modifier on a
pure import is allowed. The external command prints a
`public-consumer-observation` JSON line with all edges, including implicit
`Init` phases, hashes of resolved artifacts and the available companion files.
This describes resolution, not which regions the kernel loaded or a private-body
audit. `zpoon.py check` separately checks that audit and ordinary visibility.

Building `examples/public` or `examples/downstream` before or after qualification
is fine. The two example `lake-manifest.json` files are generated, not first-party
source. The local client must still resolve to this checkout's `lean/` package.
An unexpected dependency is an error: inspect the manifest and run `lake update`
in that example directory to regenerate it. The tracked `lean/lake-manifest.json`,
Lake configurations, toolchain and Cargo locks, implementation, tests, readers,
case data and actual Zebra bytes are still bound. The source walk skips build
and replay trees, AppleDouble entries and `.DS_Store`, not arbitrary ignored or
untracked sources. Export includes tracked files beyond this qualification set
and refuses to drop an unregistered qualification input. Provision the pinned
Zebra tree separately for source-bound readback; the pure client needs none.

For `observations.source_closure`, new records use
`zpoon.qualification-source.v2` (canonical hash of `policy` and sorted `files`).
Use `observations.check_source(root, expected, policy=observations.SOURCE_POLICY,
vendor=vendor)` in a separately trusted checkout. Select the expected digest,
policy and vendor independently of the payload. Original sealed records use
`LEGACY_SOURCE_POLICY` (`zpoon.qualification-source.v1`, canonical hash of the
original sorted rows, including any example manifests or sidecars present when
issued). Use the original producer snapshot and independently trusted readers.
For the original five-lane Linux delivery, follow [the retained Linux
workflow](qualification.md#reviewing-the-retained-linux-selection); it checks
v1 throughout, including its pre-discovery Sapling evidence. Standalone Sapling
verification requires v2. Other old records still need their original readers.
Never retry a failed v2 check as v1. A source comparison is not a
fresh execution, contract check or verification of absent binaries.

## Imports and promises

`Zcash` combines `Zcash.Spec`, `Zcash.Exec`, `Zcash.Proofs` and the
primitive and historical Pallas and RedPallas entries described above. Import only
what you need. Use ordinary imports; `meta import` additionally loads code for
interpretation. Do not rely on `import all`, implementation bodies hidden by
the module system, equation lemmas, private constructors or the shape of
compiler-generated names. The supported surface is the named interfaces below
at the pinned revision, not every public helper or a cross-version ABI.

| Task | Import (under `Zcash.`) | Result and boundary |
| --- | --- | --- |
| Decode original transactions | `Transaction.Supported.Proofs`, `Transaction.V1.SourceBytesProofs` | Pass a `Cursor` with backing bytes, position and exclusive limit. `decodePrefix` returns a view and next cursor; `decodeExact` requires exhaustion (`decodeExact_view_iff`, `decodeExact_rejects_trailing`). Retain the backing buffer and extract spans from it. `V1.encode_original_of_decodePrefix` reconstructs the original slice, not trailing bytes. Historical dispatch covers V1, effective V2, V3–V6; wire success is not activation or resource admission. |
| Project blocks and commitments | `Validation.Historical.MixedBlockValidationProofs` | `validateExact` takes a bounded cursor, state, receipt time, interpretations and prepared receipts. `validateExact_success_source` binds ordered original occurrences, selected policy and header; `validateExact_success_admission` retains header time. Separate transaction, authorization and block identities. See [the block client](../examples/downstream/MixedBlockCommitments.lean). |
| Sign reached Script trials | `Validation.Historical.ScriptDigestProofs`, `Chain.Historical.ScriptExecutionProofs` | Supply version, input index, branch context, resolved prior outputs in order and the actual trial. `message_iff`, `check_sound` and `check_complete` relate the plan, consumed signing replies and digest. An original alias version word, redeem program, hash-type suffix and reached site matter. A digest is not a signature verdict. |
| Concrete hash and staged calls | `Primitives.Blake2b256.Exec`, `Primitives.Blake2b256.Batch.Proofs`, `Validation.Historical.HistoryStaged` | `hash` takes a 16-byte personalization. `Batch.check_iff` proves checked association, not `Truthful`. A provider answers each request with the same coordinates and result. `HistoryStaged.run` distinguishes a bad echo from a useful reply; do not retry an old job as the current one. |
| Account and retain history | `Accounting.ArithmeticProofs`, `Chain.Historical.Spec` | `checkedAdd_iff` includes operand and result ranges and the sum. A rejected `checkedSub` cannot supply a balance. Use `SourceRawBlockTransition` for a single transition and `SourceAcceptedHistory` for history; a supplied parent is not a derivation from genesis. See [the historical client](../examples/downstream/HistoricalSpec.lean). |

The executable client checks exact V1 readback and a trailing byte, a fixed
personalized BLAKE2b-256 vector, checked addition and underflow, and a real
staged continuation with correct and misassociated replies. The synthetic
history message tests the provider boundary, not validity of a history node.
Rust packages, private JSON protocols and corpus runners are verification or
integration tools, not a supported Rust validation API. A missing provider,
malformed reply or transport error is not evidence that a transaction is invalid.
Lean 4.37.1 rejects repeated JSON object keys, including escaped duplicates,
before dispatch, also in nested profiles and probes. A rejected frame installs
no state. This stricter transport rule does not change consensus byte decoding.

## Experimental imports

Import `Zcash.Experimental.NU8.Acceptance.Pallas` separately. Apply
`resolvedBindingFold_at` at the original job and reply index, and
`validateConcrete_sound` to `withConcrete native`. Parent fidelity,
per-site messages, native verdicts, provider evidence, trees and the
publication barrier remain required. This is not a mainline deployment.
The opt-in transition target is `pallas_nu8_transition`; `pallas_nu8_qualify`
is a case runner. Launch these from the repository root so they can find
`tools/nu8_transport_exchange.py`. From `lean/`, run the audit again
with `--nu8` and a different output directory.

`nu8_acceptance` and `nu8_selection` use the shared SHA-256 adapter for
modern block preparation. `Acceptance.validateM_concreteSha_sound` fixes
the send function for this channel and derives the source result for
`Meaning.concreteSha`. It still requires parent fidelity, header, collected
authorization and recovery evidence, and tree assumptions. It does not
replace the historical prefix provider or SHA inside modern Script or PQ
providers. The [historical SHA mode](concrete-sha.md#opt-in-backend) is a
separate opt-in, not a change to the default worker.

The configured acceptance and retained selection workers accept a leading
`--local-bonsai` before their normal arguments. This runs the Lean verifier at
each reached PQ site before continuing the VM. The native SHA provider is
still needed. The local session identifies both executables and cannot reuse
native verifier replies. Without the flag the verifier is native.
`Acceptance.validateM_local_sound` derives verifier refinement, not receipt
authenticity, SHA correctness, signature security or public ancestry.

Use the separate [NU8 consumer target](nu8-consumers.md), not the stable
umbrella. `Acceptance.Deployment.Admissible p a` requires the ZIP 219
deployment, representable parameters, scheduled NU7 after height 1 with
parameters and strictly before NU8, `a < 500000000`, enough averaging and
median-time history, and Equihash (48,5) or (200,9). An optional representable
successor must be later than `a`; selection stops before that successor or the
height ceiling. `Deployment.select` distinguishes historical, modern and
unsupported. This is not arbitrary-network support or an H600–639 rule.

`Admitted.successor` composes prior fidelity, initial root agreements and
eligible header time with a realizing backend and the source child.
`scoped_complete` is scoped to the prescribed construction and its provider
laws. Issuing a validation ticket is not publication. `Selection.source_greatest`
compares known eligible checked histories only, under its explicit authority,
refinement and residual assumptions. Time deferral permits recheck; refusal,
rejection, stale ownership and a blocked provider are not interchangeable.
Neither the configured checkpoint cut (H0–105) nor finite production state
queries from H106 onward authenticate a public chain or prove all possible reads.
