# ZPOON: Lean Zcash consensus core

ZPOON is an executable formal library of Zcash consensus rules in Lean.
It includes proofs and qualified execution adapters, not a production node
or an unconditional security certification.

## Overview

Start with the [public client](examples/public/PublicClient.lean). It parses
a transaction from its original bytes, checks that the encoding reproduces
the selected interval and rejects trailing data. The accompanying proof
applies `V1.encode_original_of_decodePrefix` to a successful parse. Parsing
alone doesn't establish that a transaction is valid in a particular block.
The client also checks arithmetic, hashes a message and detects a reply
associated with the wrong job.

The [specification](lean/Zcash/Spec.lean) describes the rules and their
assumptions. Pure algorithms execute them; theorems connect the results
to the specification. Runtime adapters supply external operations.
[Qualification](docs/qualification.md) records which implementations,
inputs and outcomes were checked. A matching request and reply do not
prove that the provider computed the right answer.

This branch adds **opt-in NU8 research** to the active and historical rules.
A proposal or test profile doesn't activate an upgrade. Import
`Zcash.Experimental.NU8.Acceptance` for scheduled V5–V7 blocks with mixed
authorization, or `Zcash.Experimental.NU8.Selection` for replacement across
activation. The [deployment conditions](docs/public-api.md#experimental-imports)
define the scope, not a standalone V7 check or the
[finite checkpoint-based comparison](docs/qualification.md#experimental-nu8-full-transitions).

Lean computes personalized BLAKE2b-256, BLAKE2b-512 and BLAKE2s-256.
The [concrete historical route](docs/concrete-sha.md) hashes original bytes,
builds transaction trees and computes early signing messages before signature
verification. Reached Script SHA256 and HASH256 run locally, as does the
SHA-256 half of HASH160. `nu8_acceptance` and `nu8_selection` use the same
SHA implementation for modern block preparation. This doesn't replace their
historical prefix providers or prove native Script, RIPEMD-160, SHA-1 or
signature operations. Generic checks can still take interpretations.

These boundaries let researchers compare proposed rules by their effects,
proof obligations and [resource needs](docs/nu8-resources.md). Results
depend on the selected source, starting state and cryptographic assumptions.
A measured run doesn't establish network throughput, propagation time,
prover feasibility or public-chain ancestry.

## Try the public library

With Lean 4.37.1 installed, run `python3 -B tools/zpoon.py consumer` from
the repository root. It runs the public client interpreted and compiled,
without native providers, proving parameters, a database or a block corpus.
For your own Lake package, use the [consumer guide](docs/public-api.md):

```lean
module

import Zcash.Spec    -- predicates, data, and primitive contracts
import Zcash.Exec    -- pure executable checks
import Zcash.Proofs  -- kernel-checked claims
```

See [NU8 clients](docs/nu8-consumers.md), [development setup](docs/development.md),
[test obligations](docs/test-obligations.md), [historical validation](docs/historical-validation.md)
and [native check setup](docs/native-checks.md) for deeper checks.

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

See also [Zebra](vendor/zebra),
the [copied fixture provenance](fixtures/upstream/manifest.toml) and its
[upstream notice](fixtures/upstream/LICENSE-MIT), and the
[pinned ZIP source license](atlas/source/zcash-zips-source/COPYING.rst) and
file-specific notices.
