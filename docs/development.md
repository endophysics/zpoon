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
(cd lean && lake exe cache get $(grep -hrE '^(public )?import Mathlib\.' vendor | awk '{print $NF}' | sort -u))
(cd lean && lake build)
```

The cache command fetches artifacts for the locked mathematical imports.
An uncached build can instead compile those modules locally. Do not update
the lock to obtain a cache hit. `lake build` includes the Pallas public
entries, not their JSON workers. See [concrete checks](public-api.md#concrete-pallas)
for the external client, audit and native boundaries.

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

## Check the setup

```sh
python3 tools/zpoon.py check
python3 tools/zpoon.py docs --check
```

The first command builds and checks the Lean library and examples. The second
checks that the generated coverage documentation is current. See the
[command reference](../README.md#commands) for targeted checks and the
[contributor workflow](architecture.md#adding-a-rule-or-revision) for consensus changes.
