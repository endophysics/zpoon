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
Zebra sources, run `git submodule update --init --recursive`.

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

For an interpreted and compiled smoke test, select an executable explicitly:
`python3 -B tools/zpoon.py consumer --target sha256_client`. For an isolated
installation check on macOS with `sandbox-exec`, use
`python3 -B tools/public_consumer.py --target SproutJoinSplit`.

## Integration checkpoint

At a coherent change, build the affected public proof and executable consumers
and run the applicable theorem/private dependency audit once. Add
`--dependency-audits` to `dev` to include affected lifecycle, Action and
selection dependency checks in that pass. Select other audits directly.
The existing SHA-256 audit runs when Lake elaborates this test module:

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
| `adversarial --tier fast` | Registered fast cases and semantic mutants; selected manually, not run by the focused job. |
| `verify --suite integration --profile PROFILE` | Full registered lane for one provisioned profile, including its pure preflight; not the short feature checkpoint. |
| `verify --suite bounded` | Complete bounded qualification, with its registered native profiles and mandatory controls. |
| `adversarial --tier extended` / `replay` | Broader manually selected cases or bounded-resource historical replay with the required provisioned inputs. |

A complete uncached environment export or detached pair read is also explicit.
Dispatch **Consensus verification** in GitHub Actions to select its broad
Linux `qualification` job; the separate Darwin workflow is also manual.
Use the automatic `focused` status for ordinary branch protection, not the
old `check` context. A focused result does not replace release qualification.
Use [qualification](qualification.md) and
[native setup](native-checks.md) for the registered runs. Report what actually
ran and which earlier observations were reused or reconsumed, with their
original bindings. Name deferred or blocked work without a full-pass label.
