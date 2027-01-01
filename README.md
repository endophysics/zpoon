# ZPOON: Lean Zcash consensus core

## Overview

ZPOON is an executable Lean specification and library for Zcash consensus,
not a production node. It starts with original block and transaction bytes,
resolves the selected deployment and parent context, checks authorization,
constructs state effects, and publishes only a checked result. A failed
check does not publish its candidate state.

This branch adds opt-in NU8/V7 acceptance and retained selection under a
configured deployment. Local options check original Sapling signatures,
Sapling and Action tree roots, and Equihash for the original post-activation
header. The default still uses a bound external Equihash result.
[Local Script hashes and ECDSA](docs/nu8-consumers.md#local-legacy-script)
are available in mixed V5/V6/V7 acceptance and retained selection. Historical
workers separately support V1–V6 Script and local Sapling V2 and Ironwood V3
coinbase recovery. The [conditional Sapling lifecycle](docs/public-api.md#conditional-sapling-lifecycle)
connects selected V7 Spends to verified historical and modern Outputs.
Historical workers also support [local JoinSplit signatures](docs/public-api.md#historical-joinsplit-signatures)
and a [conditional Sprout lifecycle](docs/public-api.md#conditional-sprout-lifecycle).
This does not extend the format to V7 or imply PHGR knowledge soundness.
The [conditional SpendAuth mode](docs/public-api.md#quantified-ironwood-spendauth-batching)
can publish a checked candidate without individual checks for a positive
eligible Ironwood V7 group. The default remains individual. Strict audit
also checks every member. [Local Sapling](docs/nu8-consumers.md#local-sapling-authorization)
checks original V7 proofs and per-site signatures as well as V5/V6 bundles.
The same choice reaches historical replay and retained rechecks. It does not
replace native V7 Ironwood proofs or waive Binding signatures.
[Complete local Action authorization](docs/nu8-consumers.md#local-action-authorization)
checks the original proofs and Binding locally, using the selected SpendAuth
policy. Both options can be used together.
The [route assurance table](docs/public-api.md#route-assurance)
distinguishes the mathematical model, its Lean realization, the workers
that actually use it, and the remaining native and security premises.
See the [worker combinations](docs/historical-validation.md#local-sapling-on-retained-branches)
for local-only verification, comparison and publication.
The goal is to make future specification changes sound to test and
comparable; faster Lean execution is not evidence of network throughput.

## Try the public library

First [prepare the checkout](docs/development.md#prepare-a-git-checkout),
including Lean 4.37.1 and the pinned Lake dependencies. For NU8 work, the
[edit loop](docs/development.md#edit-loop) checks the changed Lean module,
the affected downstream client, and a focused behavioral example.

To run all [ordinary public examples](docs/public-api.md) interpreted and
compiled, use `python3 -B tools/zpoon.py consumer` from the repository root.
It needs no native providers, proving parameters, database or block corpus.
For your own Lake package, use the [consumer guide](docs/public-api.md):

```lean
module

import Zcash.Spec    -- predicates, data, and primitive contracts
import Zcash.Exec    -- pure executable checks
import Zcash.Proofs  -- kernel-checked claims
```

Use focused imports for parsers and hashes. The [Ironwood formal bridge](docs/ironwood.md)
has explicit legacy-format imports outside the ordinary umbrella. In historical
workers `--local-action-authorization` checks proofs and signatures locally,
selecting the original, NU6.2 or NU6.3 Orchard revision by deployment. It also
covers deployed Ironwood. The narrower `--local-ironwood` and
`--compare-ironwood` modes cover only post-NU6.3 proofs and leave Action
signatures native. These modes compose with `--local-sapling`. Verifying an
original Orchard proof does not establish knowledge of its witness.
[Offline Sapling certification](docs/historical-validation.md#historical-sapling-setup-association)
checks the selected public parameters separately from transaction validation;
it does not establish ceremony honesty or recover private assignments.
The focused [public consumer checkpoint](docs/public-api.md) targets Darwin arm64
and Linux x86_64. This is not qualification of every worker or flag combination.
See [NU8 clients](docs/nu8-consumers.md), [development setup](docs/development.md),
[test obligations](docs/test-obligations.md), [historical validation](docs/historical-validation.md)
and [native check setup](docs/native-checks.md) for deeper checks.

## Development and verification

Run `python3 -B tools/zpoon.py dev` for the same cached, affected-module,
client and regression checks as ordinary CI. Use `dev --plan` to preview
the selection. At an [integration checkpoint](docs/development.md#integration-checkpoint),
audit the affected proof dependencies and exercise the changed caller.
`NU8Consumer`, full qualification, and broad campaigns remain available
through [explicit assurance runs](docs/development.md#extended-assurance).

## License

ZPOON's first-party code, Lean proofs, and documentation are available under
either the [MIT License](LICENSE-MIT) or the [Apache License, Version 2.0](LICENSE-APACHE),
at your option.

Third-party material retains its upstream terms. The [BLAKE2b implementation and
proofs](lean/Zcash/Primitives/Blake2b) derive from `endophysics/EthLib`
revision `9ced3fcf25487425bc74e0e9d62fa59829b3f5a1`. The frozen reference model
and BLAKE2s compression code adapt the earlier `ethereum/EthLib` revision
`c91b04a0b688c48d4f01601b1bf62c2bc9a9f896`. Both retain the original
[CC0-1.0 notice](lean/Zcash/Primitives/Blake2b256/Compression/LICENSE-CC0).
Script's RIPEMD-160 and secp256k1 closure adapt `endophysics/EthLib`
at `f021f6b15d5730de7215e78652f6000f2efa8d66` and retain its
[CC0-1.0 notice](lean/Zcash/Primitives/EthLib/LICENSE-CC0).
The SHA-256 implementation, model and proofs include an extraction from
`pure-algebra/lean4-hash` at `ab7eda433f0390fde7aa240189761540c9744c79`
([MIT, The Fold Lab](lean/Zcash/Primitives/Sha256/Fips/LICENSE-MIT);
[provenance and changes](docs/concrete-sha.md#reuse-decision)).

The [selected dependency port](lean/vendor/NOTICE) includes
[Ironwood](lean/vendor/Ironwood/COPYING.md), [Clean](lean/vendor/Clean/LICENSE)
and the shared [CompElliptic](lean/vendor/LICENSE-APACHE) and
[CompPoly](lean/vendor/CompPoly/LICENSE) sources under their original terms.

See also [Zebra](vendor/zebra),
the [copied fixture provenance](fixtures/upstream/manifest.toml) and its
[upstream notice](fixtures/upstream/LICENSE-MIT), and the
[pinned ZIP source license](atlas/source/zcash-zips-source/COPYING.rst) and
file-specific notices.
