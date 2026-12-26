# ZPOON: Lean Zcash consensus core

ZPOON is an executable formal library of Zcash consensus rules in Lean.

## Try the public library

First [prepare the checkout](docs/development.md#prepare-a-git-checkout),
including Lean 4.37.1 and the pinned Lake dependencies. Then run
`python3 -B tools/zpoon.py consumer` from the repository root.
It runs the [public client](examples/public/PublicClient.lean)
interpreted and compiled, without native providers, proving parameters,
a database or a block corpus.
For your own Lake package, use the [consumer guide](docs/public-api.md):

```lean
module

import Zcash.Spec    -- predicates, data, and primitive contracts
import Zcash.Exec    -- pure executable checks
import Zcash.Proofs  -- kernel-checked claims
```

`zcashLean` also provides `Zcash.Primitives.Pallas` for canonical point
encoding and the binding-key fold. `Zcash.Validation.Historical.Pallas`
checks the original Action inputs against the selected native calls. This
is an explicit route, not a change to the default verifier. The package
pins Mathlib; a focused hash import need not elaborate curve code.

`Zcash.Primitives.Sinsemilla` provides bounded Pallas hash and commitment
calls. `Zcash.Chain.Historical.SinsemillaConsumer` connects an original
Action index to the installed Orchard or Ironwood anchor. The opt-in
`redpallas_history --sinsemilla-history` mode computes both trees locally;
native proof checks and redundant tree comparisons still gate acceptance.
See the [indexed client](examples/public/SinsemillaClient.lean).

The same package includes the [Ironwood formal checker](docs/ironwood.md).
Use `Zcash.Primitives.Ironwood` for typed verification or
`Zcash.Chain.Historical.Ironwood` for the conditional installed contribution.
Neither replaces native consensus dispatch or signature checks.

See [development setup](docs/development.md), [test obligations](docs/test-obligations.md),
[historical validation](docs/historical-validation.md) and
[native check setup](docs/native-checks.md) for deeper checks.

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
