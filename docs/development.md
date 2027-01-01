# Development setup

Run these commands from the repository root. For the Lean library and its
checks, install Git, Python 3.11 or later, and [Elan](https://github.com/leanprover/elan).
You don't need native providers, proving parameters, or a block corpus.

## Prepare a Git checkout

Install the Lean version selected by [`lean/lean-toolchain`](../lean/lean-toolchain):

```sh
elan toolchain install "$(cat lean/lean-toolchain)"
```

Use `dev --fetch-mathlib` below to fetch artifacts for selected locked imports.
For a planned broad qualification run, you can instead prefetch all registered
Mathlib imports with
`(cd lean && lake exe cache get $(python3 -B ../tools/module_audits.py --mathlib-cache))`.
Do not update the lock to obtain a cache hit. For checks that use pinned
Zebra sources, run `git submodule update --init --recursive`. See
[Pallas](public-api.md#concrete-pallas) and [Ironwood](ironwood.md) for
external clients, audits and native boundaries.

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

From the repository root, run the same focused checker used by ordinary CI:

```sh
python3 -B tools/zpoon.py dev --plan
python3 -B tools/zpoon.py dev
```

The default comparison is with the merge base of the track's remote branch
(`origin/main` or `origin/experimental/nu8`). It includes staged, unstaged
and unignored new files. Fetch the remote branch if it is missing, or use
`--base REV` to compare directly with a local revision (e.g. `--base HEAD`
for uncommitted changes only). A repeatable `--path PATH` explicitly restricts
the changed inputs for a targeted rerun. CI does not use this restriction.
Pull requests compare the checked-out merge result with the target revision.
Feature pushes compare cumulatively from the track's merge base, so a newer
push still checks earlier changes. Integration-branch pushes compare with the
previous revision and are not superseded by later pushes.

The plan lists changed inputs, affected Lean modules and public clients, and
selected regressions. It includes both sides of a rename, checks surviving
callers of removals, and fails if it cannot classify an input or read a
needed import graph. Documentation-only changes and fixture-local Python
tests do not start Lake. Transport tests that use compiled workers build those
specific binaries first. Fixture-driven campaigns needing a separate packet or
output directory stay explicit. When a generator changes, inspect its selected output
check; regenerate and include the actual outputs if they changed.

The first run that needs Lean can use `dev --fetch-mathlib` to fetch missing
locked Mathlib artifacts for the selected imports. Keep the worktree's
`.lake` caches between runs; Lake still checks the selected dependency graph,
including the public client builds. Native Rust inputs select locked Cargo
checks for affected crates. An SDK-dependent C/C++ change selects the
available caller and contract checks; use [native setup](native-checks.md)
for the actual SDK build/link and integration case. Local Lean client
compilation is not native execution or an isolated installation test.

For a native SpendAuth worker edit, the targeted Rust regression is
`cargo test --locked --manifest-path tools/nu8_spend_batch/Cargo.toml a_draw_cannot_be_reused_in_a_later_chunk`.
The focused checker does not automatically build the `NU8Consumer` aggregate.

## Integration checkpoint

At a coherent change, check the affected public client and run its
theorem/private-dependency audit once. Add `--dependency-audits` to `dev`
to include affected lifecycle, Action, selection and NU8 dependency checks
in that pass. For a direct quantified SpendAuth batch audit:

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

Dispatch **Consensus verification** in GitHub Actions to select its broad
Linux `qualification` job; the separate Darwin workflow is also manual.
Use the automatic `focused` status for ordinary branch protection, not the
old `check` context. See [network upgrade qualification](qualification.md) for
required inputs, the explicit adversarial lanes, and review evidence. Full
historical replay and detached review are not edit-loop prerequisites.
A focused result does not replace release qualification. Report
what actually ran, what was reused or reconsumed under its original bindings,
and what remains deferred or blocked.
