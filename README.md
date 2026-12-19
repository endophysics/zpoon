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

## Lean module boundaries

Use the pinned Lean 4.35.0 toolchain. `Zcash`, `Zcash.Spec`, `Zcash.Exec` and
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

## Commands

Install the toolchains in `lean/lean-toolchain` and `rust-toolchain.toml`;
the command front end needs Python 3.11 or later.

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

### Historical adversarial checks

Every PR and push runs `adversarial --tier fast`: all declared curated cases,
the existing proof targets, inventory perturbations, and a small named mutation
set. The case IDs, owners, evidence levels, and roles are part of the selected
requirements contract and visible in `query --graph`. Use `--domain`, `--case`,
or `--mutant` for partial results.

Funding fixtures construct a synthetic Blossom height from the requested
first-halving phase and post-Blossom interval, then report the effective
schedule and subsidy from that consensus. Canopy and NU6 applicability come
from the loaded profile. Contradictory requests return `unsupported-input`
before invoking the tested component.
The synthetic claim, funding-match, and installation probes supply rewards,
single-height funding streams, or a Canopy installation context respectively.
They report those inputs without claiming to validate the original chain.

`verify --suite bounded` also requires the full mutation set, each generated
domain budget, and fresh pinned-source and original-byte evidence from the
configured NU6, NU6.2, and NU6.3 profiles. Native experiments replay the exact
retained Sapling and Orchard authorizations, try the old key on post-NU6.3
V5 Orchard, and try an Orchard-only anchor on Ironwood. The stale funding
cap mutant uses actual Mainnet profile-initialization inputs.
The source-only cutoff mutant makes the independent Lean statement false;
the runtime dispatch mutant only changes a worker response. Standalone
`--tier mandatory` does not replace the bounded gate. `--reference` adds the
paired Zebra pool probe.

The historical nullifier probe checks Sprout and Sapling separately from
Sapling activation; NU5 adds Orchard's namespace, including disabled-spend
actions. On provisioned Linux, build `historical-canopy-reference` using the
pinned source and run the Canopy V4 witness or the coupled regression mutant:

```sh
cargo build --locked --offline --release --manifest-path crates/offline-native/Cargo.toml \
  --bin historical-canopy-reference
reference="${CARGO_TARGET_DIR:-crates/offline-native/target}/release/historical-canopy-reference"
python3 -B tools/zpoon.py adversarial --case nullifier-canopy-cross-pool-same-value-separated \
  --nullifier-reference "$reference" --run-dir "$RUN/nullifier-canopy"
python3 -B tools/zpoon.py adversarial --mutant nullifier-merge-sprout-sapling-before-nu5 \
  --nullifier-reference "$reference" --run-dir "$RUN/nullifier-mutant"
```

The same synthetic V4 nullifiers reach Lean and Zebra's `spend_conflicts`.
This does not establish proof, signature, or whole-transaction validity.

`--tier extended` increases the seed-17717 budget from 16 to 256 cases per
domain. Its generated cases exercise signed pool prefixes, reduced funding
multisets, contextual upgrades, linked transparent spends, and receipt schedules.
For a generated discrepancy the signed-prefix and funding shrinkers try at
most eight smaller inputs, preserving the distinguishing stages. An unshrunk
case is still a failure and retains its exact input and generator identity.

To reproduce the native V4 Sapling previous-branch mutation on provisioned
Linux, run a fresh configured NU6 integration followed by the named operator:

```sh
python3 tools/zpoon.py verify --suite integration --profile configured-regtest-nu6 \
  --inputs "$INPUTS" --run-dir /path/to/new-nu6-run
python3 tools/zpoon.py adversarial --mutant native-v4-authorization-previous-branch \
  --nu6-observation /path/to/new-nu6-run/observations.json
```

The operator requires the exact current stage, corpus, job, and reference;
it builds only the edited candidate in a separate Cargo tree. It cannot use
the original one-off experiment as evidence.

After a fresh NU6.3 integration, run the pool-binding experiment on its original
mixed-pool transaction:

```sh
python3 tools/zpoon.py adversarial --mutant native-nu63-ironwood-uses-orchard-anchor \
  --nu63-observation "$RUN/nu63/observations.json"
```

`adversarial.json` separates compiled mutations, proof failures, observed
component verdicts, and genuine evidence controls. Compare levels before
interpreting a result: the Lean worker projections supply native receipts,
the accounting probes pair independently constructed property witnesses, and
only the configured original-byte lane and its bound native mutant execute
genuine native work. V4 component cases check absent projection fields, not
signature authorization. Linked transparent and nullifier sequences use
supplied state and explicitly identify any supplied cryptographic inputs.
The Linux limits sample the child process tree; other platforms report the
wall-clock limits without claiming a resident-memory measurement.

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
- Native parsing, scripts, proofs, signatures, non-history pool-tree updates,
  and hash correctness retain their explicit premises. Checked history is
  constructed under interpreted hashes and retained parent ancestry.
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

Third-party material retains its upstream terms. The BLAKE2b compression
code, model and proof are adapted from [EthLib](https://github.com/ethereum/EthLib/tree/c91b04a0b688c48d4f01601b1bf62c2bc9a9f896/EthLib/Cryptography)
under [CC0-1.0](lean/Zcash/Primitives/Blake2b256/Compression/LICENSE-CC0).
See also [Zebra](vendor/zebra),
the [copied fixture provenance](fixtures/upstream/manifest.toml) and its
[upstream notice](fixtures/upstream/LICENSE-MIT), and the
[pinned ZIP source license](atlas/source/zcash-zips-source/COPYING.rst) and
file-specific notices.
