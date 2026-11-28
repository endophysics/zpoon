# Qualification and release inputs

ZPOON is a consensus library and verification harness. The current historical
path validates the retained NU6.3 prefix and two explicit configured NU7
opt-ins. A profile that schedules NU7 without its parameter object still
refuses the successor before native verification. Public parameter checks and
configured histories do not establish public-chain ancestry. Native parsing,
cryptography, and other primitive meanings remain explicit premises of the
Lean soundness results.

See the [NU6.3 proof boundary](nu63-proof-boundary.md) for retained statements,
the [NU7 proof boundary](nu7-proof-boundary.md) for the current opt-in scope,
and the [NU7 review handoff](nu7-review-handoff.md) for source and evidence
selectors and the corresponding replay commands.

## Retained NU6.2 qualification

The retained Linux run used source closure `4ada32bce9585c6b3d56e3a86033c42abf724cf7183826b660212a163401a8d6`, contract `8baa775f8605d8f31b7ecb9dbd54b0f7556779b79264619101a0e9fa44bc6473`, and Zebra `534549fe6b4c851b4785515fd03380cbea9e1a23`. This is a summary of that source-bound run, **not** a new native qualification of the public snapshot. Raw receipts contain machine-specific paths and are not release assets.

| Gate | Retained result |
|---|---|
| Bounded Linux suite | 19 passing lanes, 14,944 reported executions |
| Configured NU6.2 | 521 historical executions, including 420 original blocks from genesis through H419 |
| Fast adversarial | 185 component cases, 7 behavioral distinctions, 2 proof distinctions |
| Mandatory adversarial | 265 component cases, 97 mutations, 19 evidence controls, 4 pinned Zebra V4 comparisons |

The configured NU6.2 tip was `001a6a8bb20b81b235589de8ddeefaefcda2feaf68c769c607bda40b9a0da7f5`. The run verified a fixed Orchard proof at H412 and spent a pre-restriction note after reactivation. Both H420 raw controls returned unsupported with no verification jobs and no state change, including one that claimed H419. Independently, source admission excludes the scheduled boundary and the unsupported era. Mainnet profile tests compared funding through H3,428,142 and rejected malformed supported-period profiles before primitive capabilities were advertised. Those profile tests and the public Testnet parameter probes did not replay public chain history; the bounded Mainnet corpus is genesis only.

## Reproduce on a provisioned Linux host

Start with the [native check setup](native-checks.md) for toolchains and the input layout.
The Gitless release archive includes pinned Zebra sources for the pure gates and builds.
Run the full bounded suite from a **Git checkout with the pinned Zebra submodule
initialized**; the context and seeded lanes inspect its Git revision.

The separate `zpoon-bounded-corpora.tar.gz` asset contains only the bounded
predecessor inputs beneath `corpora/`. Generate the NU6.3 corpus using the checked
H0–419 prefix and the [fixture producer](native-checks.md). Unpack older corpora
into the inputs root as real directories.
Provision the adapter binaries and their SDKs, proving and verifying
parameters, and pinned upstream source archives separately. The
[historical verification path](../tools/execution.py) checks the exact archive
and parameter hashes from the chosen profile.

```sh
export ZPOON_EXPECTED_CONTRACT_SHA256='replace-with-the-selected-contract-digest'
python3 -B tools/zpoon.py config check
python3 -B tools/zpoon.py docs --check
python3 -B tools/zpoon.py check
python3 -B tools/zpoon.py adversarial --tier fast
python3 -B tools/zpoon.py verify --suite bounded --inputs "$INPUTS"
```

Public CI runs the pure checks and fast cases on hosted runners. Run bounded verification on a separately provisioned host; keep its full observations private, and publish only summaries and artifact checksums. No long Mainnet replay is part of the bounded suite.
