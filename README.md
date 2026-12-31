# ZPOON: Lean Zcash consensus core

## Overview

ZPOON is an executable Lean specification and library for Zcash consensus,
not a production node. It starts with original block and transaction bytes,
resolves the selected era and parent context, checks authorization, constructs
state effects, and publishes only a checked result. A failed check does not
publish its candidate state.

Main covers active and historically required rules within its documented
scope. Historical workers can check Script hashes and ECDSA, Sapling trees,
Sprout global and transaction-local trees, and deterministic Sapling V2 and
Ironwood V3 coinbase recovery locally. The opt-in [local Sapling route](docs/public-api.md#individual-sapling-proofs)
checks original V4–V6 Groth16 proofs and RedJubjub signatures without a
native Sapling authorization receipt. The default and explicit comparison
routes still use that receipt. The [Sapling lifecycle API](docs/public-api.md#conditional-sapling-lifecycle)
relates V4–V6 Spends to verified earlier Outputs under explicit witness
and security assumptions. [Local JoinSplit signature verification](docs/public-api.md#historical-joinsplit-signatures)
uses the selected historical sodium or ZIP 215 equation on original bytes.
The [conditional Sprout lifecycle](docs/public-api.md#conditional-sprout-lifecycle)
distinguishes installed outputs from the leaves of a transaction-local anchor.
PHGR compatibility does not imply knowledge soundness. The validator does
not recover private witnesses.
Configured NU8/V7 acceptance is opt-in on the experimental branch. The
[route assurance table](docs/public-api.md#route-assurance)
distinguishes the mathematical model, its Lean realization, the workers
that actually use it, and the remaining native and security premises.
See the [worker combinations](docs/historical-validation.md#local-sapling-on-retained-branches)
for local-only verification, comparison and publication.
The goal is to make future specification changes sound to test and
comparable; faster Lean execution is not evidence of network throughput.

## Try the public library

First [prepare the checkout](docs/development.md#prepare-a-git-checkout),
including Lean 4.37.1 and the pinned Lake dependencies. Then run
`python3 -B tools/zpoon.py consumer --target sha256_client` from the repository
root. It checks SHA-256, SHA256d and a V1 transaction identity in an interpreted
and a compiled [public client](docs/public-api.md), without native providers,
proving parameters, a database or a block corpus.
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
See [development setup](docs/development.md), [test obligations](docs/test-obligations.md),
[historical validation](docs/historical-validation.md) and
[native check setup](docs/native-checks.md) for deeper checks.

## Development and verification

Build the changed Lean modules, run the affected client, and run the test for
the edited rule. At an [integration checkpoint](docs/development.md#integration-checkpoint),
audit the changed proof and private dependency closure and exercise the real
affected route. Full contract and downstream checks, broad adversarial runs,
historical replay, and detached review are [explicit assurance runs](docs/development.md#extended-assurance),
not part of the edit loop. The mandatory CI and bounded qualification gates
keep their existing scope.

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
The [SHA-512 implementation and whole-message refinement](lean/Zcash/Primitives/Sha512)
adapt `ethereum/EthLib` at `9b9654b59f3711584dca6b5e6d3b6605726b364b`
under its [CC0-1.0 notice](lean/Zcash/Primitives/EthLib/LICENSE-CC0).
The SHA-256 implementation, model and proofs include an extraction from
`pure-algebra/lean4-hash` at `ab7eda433f0390fde7aa240189761540c9744c79`
([MIT, The Fold Lab](lean/Zcash/Primitives/Sha256/Fips/LICENSE-MIT);
[provenance and changes](docs/concrete-sha.md#reuse-decision)).
The [Equihash source relation and reconstruction proofs](lean/Zcash/Primitives/Equihash)
adapt `craftsoldier/equihash-lean` at `03511f58af476c15964e00328f849cc1f5dccdb1`
under its [MIT](lean/Zcash/Primitives/Equihash/LICENSE-MIT) or
[Apache-2.0](lean/Zcash/Primitives/Equihash/LICENSE-APACHE) license.

The [selected dependency port](lean/vendor/NOTICE) includes
[Ironwood](lean/vendor/Ironwood/COPYING.md), [Clean](lean/vendor/Clean/LICENSE)
and the shared [CompElliptic](lean/vendor/LICENSE-APACHE) and
[CompPoly](lean/vendor/CompPoly/LICENSE) sources under their original terms.

See also [Zebra](vendor/zebra),
the [copied fixture provenance](fixtures/upstream/manifest.toml) and its
[upstream notice](fixtures/upstream/LICENSE-MIT), and the
[pinned ZIP source license](atlas/source/zcash-zips-source/COPYING.rst) and
file-specific notices.
