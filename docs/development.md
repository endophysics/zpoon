# Development setup

Run these commands from the repository root. For the Lean library and its
checks, install Git, Python 3.11 or later, and [Elan](https://github.com/leanprover/elan).
You don't need native providers, proving parameters, or a block corpus.

## Prepare a Git checkout

Initialize the pinned Zebra sources used by the verification tools and install
the Lean version selected by [`lean/lean-toolchain`](../lean/lean-toolchain):

```sh
git submodule update --init --recursive
elan toolchain install "$(cat lean/lean-toolchain)"
(cd lean && lake exe cache get $(python3 -B ../tools/module_audits.py --mathlib-cache))
```

The cache command fetches artifacts for the locked mathematical imports.
An uncached build can instead compile those modules locally. Do not update
the lock to obtain a cache hit. Keep the worktree's `.lake` state between
edits; build the modules you need rather than the package defaults.

For Rust and native provider work, use the toolchain in
[`rust-toolchain.toml`](../rust-toolchain.toml) and follow the
[native setup guide](native-checks.md) for build dependencies and inputs.

## Pre-commit secret scanning

Install [Betterleaks v2](https://github.com/betterleaks/betterleaks) in `PATH`.
If you already have a pre-commit hook, call `.githooks/pre-commit` from it
instead of replacing it. Otherwise, for a clone using Git's default hooks
directory, run this once and repeat when the hook changes:

```sh
hooks="$(git rev-parse --git-common-dir)/hooks"
mkdir -p "$hooks"
install -m 755 .githooks/pre-commit "$hooks/pre-commit"
```

The installed copy covers all linked worktrees. It scans staged text additions
locally, redacts findings, and blocks commits on findings or scan errors.
Seven public vendor checksums trigger the generic API key rule because their
filenames contain `Key` or `Auth`. The hook ignores only those exact values,
not paths or rules. Before replacing a fingerprint, verify the checksum in
`tools/ironwood/locks/sources.json` and `requirements/current-contract.json`
against the file in `lean/vendor/`. Run `printf %s "$checksum" | betterleaks
fingerprint` with the lowercase hexadecimal checksum and reinstall the hook.

## Edit loop

Build the changed Lean modules and their dependencies, run the affected public
client, and select the behavioral test for the edited rule. For example, for
SHA-256 and its V1 transaction identity consumer:

```sh
(cd lean && lake --offline --no-ansi build +Zcash.Primitives.Sha256.Proofs)
python3 -B tools/zpoon.py consumer --target sha256_client
python3 -B tests/test_concrete_sha_vectors.py EvidenceControls.test_coupled_wrong_digest_is_not_accepted
```

Repeat `--target` to select more ordinary executables from
[`examples/public/lakefile.toml`](../examples/public/lakefile.toml).
The driver still checks the pinned package and resolved imports and runs each
selected example both interpreted and compiled. With no `--target` it checks
the entire ordinary client inventory. For a proof-only client, select its
Lake target after provisioning the [downstream package](public-api.md), e.g.
`(cd examples/downstream && lake --offline build SproutJoinSplit)`. Use
`python3 -B tools/public_consumer.py --target SproutJoinSplit` for the
network-isolated installation check on macOS with `sandbox-exec`. These are
different checks: a local build does not claim installation isolation.

## Integration checkpoint

At a coherent change, build the affected public proof and executable consumers
and run the applicable theorem/private dependency audit once. The existing
SHA-256 audit runs when Lake elaborates this test module, for example:

```sh
(cd lean && lake --offline --no-ansi build +Tests.ConcreteShaDependencies)
```

Audit the named claims, their actual private dependencies and any executable
substitutions; compilation alone is not an axiom check. Keep compiler
diagnostics visible and do not accept new `sorry` or unapproved axioms in the
claimed closure. For runtime changes, run a small source-matched positive,
a relevant refusal and healthy continuation through the real caller. Keep the
original inputs, expected-result provenance, actor identity and responses
together. An infrastructure failure or zero executed cases is not a
successful refusal.

Choose reruns by dependency impact. A proof-only change can require a new
audit without rerunning an unchanged executable. A reader-only change can
require reconsumption without new producer execution. Share pinned parameters,
histories and compiled dependencies rather than rebuilding them for each caller.
When a selected contract changes, use the existing
[changed-closure export](qualification.md#2-select-the-contract) with an
authenticated base where available. It distinguishes audit and link changes
and does not rerun qualification. `contract diff` reports changes; it is not a
passing contract gate. Check the affected coverage view with
`python3 -B tools/zpoon.py docs --check`.

## Extended assurance

Use the full commands deliberately, for the claims they check:

| Command (`python3 -B tools/zpoon.py …`) | Scope |
| --- | --- |
| `consumer` | All ordinary interpreted and compiled public examples. |
| `check` | Full selected integrity contract, downstream clients, endpoint audits, and registered pure controls. |
| `adversarial --tier fast` | Registered fast cases and semantic mutants; still required by consensus CI. |
| `verify --suite integration --profile PROFILE` | Full registered lane for one provisioned profile, including its pure preflight; not the short feature checkpoint. |
| `verify --suite bounded` | Complete bounded qualification, with its registered native profiles and mandatory controls. |
| `adversarial --tier extended` / `replay` | Broader manually selected cases or bounded-resource historical replay with the required provisioned inputs. |

A complete uncached environment export or detached pair read is also explicit.
Public CI still runs the complete ordinary public clients, pure verification,
generated docs check and fast adversarial gate; a focused developer result
does not replace them. Use [qualification](qualification.md) and
[native setup](native-checks.md) for the registered runs. Report what actually
ran and which earlier observations were reused or reconsumed, with their
original bindings. Name deferred or blocked work without a full-pass label.
