# ZPOON: Lean Zcash consensus core

ZPOON is a consensus-rule library and verification harness.
The pure Lean library does not require native binaries, proving parameters,
databases, or downloaded block corpora.

```lean
module

import Zcash.Spec    -- predicates, data, and primitive contracts
import Zcash.Exec    -- pure executable checks
import Zcash.Proofs  -- kernel-checked claims
```

Narrower imports include `Zcash.Transaction.Spec`, `Zcash.Pools.Transparent.Proofs`,
and `Zcash.Upgrades.Historical`. The [downstream examples](examples/downstream/README.md)
use the public library from a separate Lake package, including original-byte
and tip properties of historical transitions using only `import Zcash.Spec`.
`lake env lean --run Tests/PureExample.lean` from `lean/` checks one accepted and one rejected
projected block. The [native offline example](examples/native) exercises genuine
providers and a distinct Zebra full-Commit path.

See the [consumer guide](docs/public-api.md) for a pinned Git or local dependency.
Run `python3 -B tools/zpoon.py consumer` for the four interpreted and compiled
workflows without native provisioning. [Test obligations](docs/test-obligations.md)
distinguish this smoke test from integrity and native qualification.

## Lean module boundaries

Use the pinned Lean 4.37.1 toolchain. `Zcash`, `Zcash.Spec`, `Zcash.Exec` and
`Zcash.Proofs` re-export their respective public interfaces. Ordinary clients
need neither `import all` nor a Lake access exception. Use `public import`
when your own module re-exports an interface. Mathematical owners expose
definitions for reduction; a definition built on private implementation
details can instead expose its signature and public correctness theorems.
Runtime modules keep their implementation bodies internal. The pure facades
do not import actors or audit commands.

`#guard` and interpreted `lean --run` programs may need `meta import` in
addition to a normal import of executable code. Compiled programs still
use the ordinary runtime definitions. `import all` is for proofs that need
a specific hidden body and for privileged dependency checks, not a way to
export those bodies. After changing the imports of a checked proof, run
`python3 -B tools/module_audits.py --write` to update the private audit
imports. `python3 -B tools/zpoon.py check` checks them, the actual dependency
paths (including private and meta edges), and the public API separately.

Keep `.olean`, `.olean.server`, `.olean.private`, `.ir` and `.ir.sig` from the
same build together. A public interface alone cannot substantiate a proof
or implementation audit. Rebuild from source on a new platform; detached
verification of a receipt is not a new execution.

## Architecture

- [`lean/Zcash/`](lean/Zcash) separates consensus specifications, executable
  rules, and proofs from the worker runtime.
- [`crates/`](crates) implements native parsing and cryptographic providers
  and integrates Zebra and zcashd reference implementations.
- [`profiles/`](profiles) defines network schedules and test inputs;
  [`atlas/`](atlas) pins the full conditional protocol source and ZIPs.
- [`tools/zpoon.py`](tools/zpoon.py) runs checks and maps requirements to rules,
  proofs, and verification evidence.

On the experimental NU8 branch, `import Zcash.Experimental.NU8` also exposes
[V7 transaction digests and variant-zero signing](docs/qualification.md#experimental-v7-transaction-digests).
The raw digest API takes supplied spent outputs. For
[typed coin resolution](docs/qualification.md#experimental-typed-coin-resolution),
start with a retained inventory and ordered original V5–V7 transactions instead.
Neither operation verifies signatures. The separate
[V7 legacy authorization component](docs/qualification.md#experimental-v7-legacy-authorization)
executes each legacy input against its resolved output. It does not enable NU8 consensus.
The [original block component](docs/qualification.md#experimental-v1v7-block-construction)
derives both trees and the ordered resolver input directly from one block buffer.
Its [authorization interface](docs/block-authorization/README.md) binds
finished V7 shielded answers to the original occurrences.
[Shielded candidate effects](docs/qualification.md#experimental-shielded-candidate-effects)
check the owning parent maps and propose balances, trees and inventories
for V5–V7 blocks. Only V7-only blocks can obtain the additional shielded
authorization result. Neither result publishes state.
[NU8 economics](docs/qualification.md#experimental-nu8-economics)
derives the payment schedule from the retained parent, checks V5–V7
coinbase claims and Ironwood recovery, and returns a proposed ledger.
It requires no caller-supplied funding map.

The separate [scheduled NU8 acceptance route](docs/qualification.md#experimental-nu8-acceptance)
checks original V5/V6/V7 blocks, including mixed authorization, and atomically
publishes the complete child or restores the retained branch. Import
`Zcash.Experimental.NU8.Acceptance` explicitly. The stable worker's NU8
cutoff and public-network support are unchanged.

For [mixed historical and NU8 fork choice](docs/qualification.md#experimental-nu8-selection),
import `Zcash.Experimental.NU8.Selection` explicitly. `nu8_selection` compares
eligible checked histories by exact work, breaks ties by first reception,
and revalidates the replacement before changing the published branch. A
failed replacement does not publish an intermediate ancestor. The
[deployment predicate and scoped completeness](docs/public-api.md#experimental-imports)
apply to configured schedules and known eligible histories only. The production
comparison uses H0–105 checkpoint verification and full commits from H106,
with a finite query domain and shared dependencies; it is not public ancestry.

## Commands

See [development setup](docs/development.md) for toolchains, pre-commit
secret scanning, and initial checks.

| Command | Gate |
|---|---|
| `python3 tools/zpoon.py check` | Pure build, elaborated integrity, source-inventory controls, downstream and pure examples |
| `python3 tools/zpoon.py verify --suite bounded --inputs DIR` | Required historical and offline profiles, exact mixed V1–V6 block commitments and completion, and mandatory control gates |
| `python3 tools/zpoon.py verify --suite integration --profile NAME --inputs DIR` | One profile with its required check families; unsupported or missing work is not a pass |
| `python3 tools/zpoon.py adversarial --tier fast` | PR/push gate: required curated cases, proofs, evidence controls, and the declared small semantic mutation set; no native corpus |
| `python3 tools/zpoon.py adversarial --domain funding` | Fast provision-derived historical cases for one domain |
| `python3 tools/zpoon.py adversarial --domain blake2b256 --case pure-provider` | Fresh compiled Lean hash, compression, in-process batch and staged V5 known answers |
| `python3 tools/zpoon.py adversarial --domain blake2b256` | Same pure-provider check plus isolated offset-alias and high-counter mutations |
| `python3 tools/zpoon.py adversarial --case transparent-same-block-dependency` | One neutral case, with exact decoded-input and expected-result identities |
| `python3 tools/zpoon.py adversarial --mutant coinbase-sapling-reverse` | Recompile and run one isolated production mutation |
| `python3 tools/zpoon.py adversarial --tier extended` | Larger deterministic component campaign; does not substitute for bounded qualification |
| `python3 tools/zpoon.py query --missing` | Unresolved, unimplemented, and partially covered requirements |
| `python3 tools/zpoon.py query --upgrade Canopy` | Applicable rules and semantic dependencies |
| `python3 tools/zpoon.py query --semantics --domain header` | Scoped source definitions, proof directions, native premises, and remaining gaps |
| `python3 tools/zpoon.py query --source source:zip:zip-0213-rst` | Pinned atomic provisions and their rule, proof, and scenario owners |
| `python3 tools/zpoon.py contract diff` | Propose and inspect structured drift without replacing expectations |
| `python3 tools/zpoon.py contract update --apply` | Deliberately replace the selected current contract |
| `python3 tools/zpoon.py docs --check` | Check the deterministic coverage view |
| `python3 tools/zpoon.py config check` | Check all generated deployment/exchange files and source-bound upgrade identities without a toolchain |
| `python3 tools/zpoon.py config generate` | Regenerate the fixed offline deployment and exchange; add `--refresh-upgrades` after editing the Lean identity source |
| `python3 tools/zpoon.py replay --help` | Separate supervised historical workload, never part of routine qualification |

See [native check setup](docs/native-checks.md) for toolchains, inputs, and corpus generation.
The historical validation guide covers [branch rollback and replacement](docs/historical-validation.md#historical-branch-controller)
and [adversarial checks](docs/historical-validation.md#historical-adversarial-checks).

## Scope

- Historical replay starts from genesis. The NU6.3 profile covers H420–479;
  its scheduled NU7 successor without explicit parameters is refused before
  jobs. Separate NU7 opt-in profiles exercise activation, reserve and
  reissuance, and live funding. Pinned Zebra `534549fe6b4c` is the reference
  from Canopy on compatible deployments; pinned zcashd adapters cover
  earlier history. Zebra's checkpoint bootstrap does not semantically
  validate the pre-Canopy prefix. Neither configured acceptance nor public
  parameter probes qualify public ancestry.
- Seeded transparent and configured NU7 offline modes assume supplied
  parent provenance. Neither a trusted seed nor Testnet address encoding
  establishes public Testnet validation.
- Native results have different meanings on different routes:

  | Route | What is checked | What remains assumed |
  | --- | --- | --- |
  | Checked V1–V6 Script and signing | Original bytes, reached trials, version-specific messages, exact replies and resolved inputs shared with accounting | Truth of interpreted hash and signature operations, not a native Script verdict |
  | Older native projections | The selected interface and receipt association | Native parsing, Script or pool updates not rederived by that consumer |
  | Concrete personalized BLAKE2b-256 | Local executable and its proved correspondence | No discharge of SHA, signatures, proof systems or external calls |
  | Staged history, pool trees and authorization | Checked transitions, request ownership and accepted replies under the stated laws | Primitive truth, historical circuit limits, parent provenance and process implementation; monadic soundness is not availability |
- The released specification resolved [ZIP #1456](https://github.com/zcash/zips/issues/1456)
  consistently with the existing separate Ironwood subtraction. That does
  not qualify public Ironwood accounting or discharge supplied-context premises.
  The [coverage view](docs/consensus-coverage.md) lists remaining gaps.

See the [architecture and contribution workflow](docs/architecture.md),
[generated requirements view](docs/consensus-coverage.md),
[fixed offline configuration](docs/offline-configuration.md), and
[qualification guide](docs/qualification.md).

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
See also [Zebra](vendor/zebra),
the [copied fixture provenance](fixtures/upstream/manifest.toml) and its
[upstream notice](fixtures/upstream/LICENSE-MIT), and the
[pinned ZIP source license](atlas/source/zcash-zips-source/COPYING.rst) and
file-specific notices.
