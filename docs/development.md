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
edits and build only the targets you need. See [Pallas](public-api.md#concrete-pallas)
and [Ironwood](ironwood.md) for external clients, audits and native boundaries.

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

Build the changed Lean module and its dependencies, check the affected public
client, and select the behavioral test for the edited rule. For example, for
quantified SpendAuth batching:

```sh
(cd lean && lake --offline --no-ansi build +Zcash.Experimental.NU8.Parallel.SpendBatch.Quantified)
(cd lean && lake --offline env lean ../examples/downstream/NU8QuantifiedBatch.lean)
(cd lean && lake --offline --no-ansi build +Tests.NU8QuantifiedBatch)
```

The downstream example uses the worktree's built imports; this is a local
type check, not an isolated installation test. The last target checks the
toy draw model and separating behaviors such as cross-chunk duplicate refusal.
For a worker edit, run the relevant worker regression instead, for example
`cargo test --locked --manifest-path tools/nu8_spend_batch/Cargo.toml a_draw_cannot_be_reused_in_a_later_chunk`.
None of these commands requires `NU8Consumer` or whole-repository qualification.

## Integration checkpoint

At a coherent change, check the affected public client and run its
theorem/private-dependency audit once. For quantified SpendAuth batching:

```sh
(cd lean && lake --offline --no-ansi build +Tests.NU8BatchDependencies)
```

Check the actual claim dependencies; compilation of the public client alone
is not an axiom check. Keep compiler diagnostics visible and do not accept new
`sorry` or unapproved axioms in the claimed closure. On macOS with
`sandbox-exec`, use `python3 -B tools/public_consumer.py --target NU8QuantifiedBatch`
when checking independent installation.

For runtime changes, use a small source-matched positive case, a relevant
refusal, and healthy continuation through the real caller. Retain the original
inputs, expected outcomes, actor identity and responses. A proof-only change
can require a new audit without replaying an unchanged worker. A reader-only
change can require reconsumption without new producer execution. Build the
[`NU8Consumer` aggregate](nu8-consumers.md) at the checkpoint if the shared
NU8 client surface is affected. Use `python3 -B tools/zpoon.py docs --check`
to check generated coverage documentation when it is affected.

## Extended assurance

Use the full commands deliberately, for the claims they check:

| Command | Scope |
| --- | --- |
| `python3 -B tools/zpoon.py consumer` | All ordinary interpreted and compiled public examples. |
| `lake build NU8Consumer` from `examples/downstream` | The opt-in NU8 client aggregate. |
| `python3 -B tools/zpoon.py check` | Full selected integrity contract, downstream clients, and registered pure checks. |
| `python3 -B tools/zpoon.py verify --suite integration` / `--suite bounded` | Registered native profile lanes or complete bounded qualification with mandatory controls. |

See [network upgrade qualification](qualification.md) for required inputs,
the fast and extended adversarial gates, and review evidence. Full historical
replay and detached review are explicit runs, not edit-loop prerequisites.
A focused result does not replace registered CI or qualification gates. Report
what actually ran, what was reused or reconsumed under its original bindings,
and what remains deferred or blocked.
