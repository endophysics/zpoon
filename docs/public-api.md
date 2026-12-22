# Using the pure Lean library

The Lake package is `zcashLean` under `lean/`. Pin the dependency and use
`leanprover/lean4:v4.37.1` in the client's `lean-toolchain`. For example,
start with [PublicClient.lean](../examples/public/PublicClient.lean) and
this `lakefile.toml`. Replace the URL with a repository containing the commit;
a local `file:///` remote works without any hosting service.

```toml
name = "zpoonPublicClient"
defaultTargets = ["public_client"]

[[require]]
name = "zcashLean"
git = "file:///absolute/path/to/zpoon"
rev = "1bc9592f889bff20c2dc9d6b8df86bf0ada8318c"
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
The project dependency closure is pure. Lake may clone the whole repository;
that is not permission to import its verification harness.

From the ZPOON root, `python3 -B tools/zpoon.py consumer` runs both forms
against the working copy. For a fresh, isolated installation on macOS with
`sandbox-exec`, use `python3 -B tools/public_consumer.py --visibility` or
`python3 -B tools/public_consumer.py --git-url "file://$PWD" --revision 1bc9592f889bff20c2dc9d6b8df86bf0ada8318c`.
The latter checks Lake's resolved revision and subdirectory. Both check imports
and deny network and original checkout reads after provisioning. The portable
quick command does not claim sandbox isolation. The separate
[downstream suite](../examples/downstream) includes integration examples with
runtime backends and external vectors; these are not pure install prerequisites.

## Imports and promises

`Zcash` combines `Zcash.Spec`, `Zcash.Exec` and `Zcash.Proofs`. Import only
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
