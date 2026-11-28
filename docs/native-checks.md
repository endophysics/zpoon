# Provision native checks

Run these commands from the repository root. For release evidence and the
bounded verification command, see [qualification and release inputs](qualification.md).

For a source export without Git metadata and with `vendor/zebra` absent or
empty, run `python3 tools/zpoon.py vendor zebra`. It stages the exact pinned
revision, verifies its bytes, and installs it atomically. Nonempty mismatched
trees and symbolic-link destinations are refused. Use `--repository /path/to/zebra`
for an offline export from an existing Git copy.

Use Linux x86-64 with the C/C++ and Rust toolchain from [Dockerfile](../Dockerfile).
Initialize Zebra in Git checkouts; the complete release source archive already
contains the pinned Zebra tree.
Use a Git checkout for the full bounded suite: the context and seeded lanes
verify the Zebra submodule's Git revision in addition to the source pin.
Populate the locked Cargo cache once:

```sh
if [ -e .git ]; then git submodule update --init --recursive; fi
export CARGO_TARGET_DIR="$PWD/target"
cargo fetch --locked
for crate in context-oracle seeded-provider offline-native; do
  cargo fetch --locked --manifest-path "crates/$crate/Cargo.toml"
done
rustup toolchain install nightly-2026-10-06 --profile minimal
cargo +1.91.0 install cargo-fuzz --version 0.13.1 --locked
cargo fetch --locked --manifest-path fuzz/Cargo.toml
```

Native mutation checks copy dependencies from the just-built reference
provider's Cargo target into a separate target. They remove the copied
`offline-native` artifacts and require Cargo to recompile the mutated provider.
This keeps the bundled RocksDB build out of each experiment without sharing
mutable build outputs or reusing the executable under test.

Historical inputs contain `bin/{historical-era-legacy,historical-era-modern}`,
`parameters/`, `corpora/{fast,canopy,nu5,nu5-sprout,nu6,nu61,nu62,mainnet}/`, and `sources/`. The two zcashd
adapters require their original configured SDKs and runtime libraries.
`scripts/build-historical-eras-adapters.sh` builds them from provisioned SDKs.
`verify` builds the current Zebra Canopy adapter, Lean workers, and native
Rust providers offline. Pass `--source-archives DIR` if the original tarballs
live separately. The original 104-block Sprout regression ships in the checkout.

The optional `zpoon-bounded-corpora.tar.gz` release asset supplies the bounded
`corpora/` tree. It does not contain adapter binaries, SDKs, source tarballs,
or parameter files. The selected historical profiles list the exact source
revisions, archive hashes, and parameter names, sizes, and hashes.

Reuse provisioned corpora bound to the selected profiles. Generate them
only when no matching corpus is available. To generate from the checkout,
set `INPUTS` to the prepared directory and leave `corpora/{fast,canopy}` absent:

```sh
for lane in fast canopy; do
  case "$lane" in
    fast) profile=profiles/zcash-historical-eras-regtest-v3.json; height=126 ;;
    canopy) profile=profiles/zcash-historical-canopy-pow-regtest-v4.json; height=31 ;;
  esac
  for adapter in legacy modern; do
    "$INPUTS/bin/historical-era-$adapter" generate --profile "$profile" \
      --params "$INPUTS/parameters" --output "$INPUTS/corpora/$lane" \
      --height "$height" --seed 17717 || exit
  done
done
```

The legacy generator writes the pre-Sapling prefix; the modern generator
extends it. Do not overwrite prior run inputs or regenerate Mainnet bytes.
When only a later oracle pin or unsupported-upgrade cutoff changes, reuse
originals in a new input root only after checking that all effective consensus
parameters through the endpoint, every index digest, and every indexed raw
hash are unchanged. Keep the previous manifests and record both sets of
identities. Such a rebind is not a new validation result.

Build and provision the bounded NU5 continuation on native Linux:

```sh
export ZPOON_NU5_INPUTS="$INPUTS"
cargo build --locked --release --manifest-path crates/offline-native/Cargo.toml \
  --features fixture-factory --bin historical-nu5-fixture
"${CARGO_TARGET_DIR:-crates/offline-native/target}/release/historical-nu5-fixture" \
  --profile profiles/configured-regtest-nu5.json \
  --canopy-profile profiles/zcash-historical-canopy-pow-regtest-v4.json \
  --canopy-corpus "$ZPOON_NU5_INPUTS/corpora/canopy" \
  --output "$ZPOON_NU5_INPUTS/corpora/nu5" \
  --state-dir "$ZPOON_NU5_INPUTS/nu5-fixture-state"
python3 tools/zpoon.py verify --suite integration --profile configured-regtest-nu5 \
  --inputs "$ZPOON_NU5_INPUTS"
```

The fixture producer checks the supplied Canopy bytes and uses genuine
Equihash and historical Orchard proofs. Normal qualification starts from
genesis and does not import the producer's writable state.

Generate the separate funded-Sprout profile from its own effective schedule.
Do not rebind the short corpus to this profile:

```sh
profile=profiles/configured-regtest-nu5-sprout.json
prefix=$(mktemp -d)/prefix
"$INPUTS/bin/historical-era-legacy" generate --profile "$profile" \
  --params "$INPUTS/parameters" --output "$prefix" --height 3 --seed 17717
"$INPUTS/bin/historical-era-modern" generate --profile "$profile" \
  --params "$INPUTS/parameters" --output "$prefix" --height 107 --seed 17717 \
  --funded-sprout-height 101
"${CARGO_TARGET_DIR:-crates/offline-native/target}/release/historical-nu5-fixture" \
  --profile "$profile" --canopy-profile "$profile" --canopy-corpus "$prefix" \
  --output "$INPUTS/corpora/nu5-sprout" --state-dir "$INPUTS/nu5-sprout-fixture-state"
python3 tools/zpoon.py verify --suite integration --profile configured-regtest-nu5-sprout \
  --inputs "$INPUTS"
```

This profile uses 100-block coinbase maturity, closes Sprout deposits at
Canopy (106), activates NU5 at 108, and ends at 111, before its NU6 activation.
Qualification verifies the mature deposit at 101 and positive V4 withdrawal
at 109 from original bytes and compared state, never producer state.

For NU6 use the same profile for both generators. This keeps the mature Sprout
note unspent until height 281. First compare the compiled policy observers at
278–297. The Zebra observer uses only the real pre-Canopy checkpoint index of
the funded NU5 corpus for parameter construction; the NU6 generators produce
their own prefix and do not import that state.

```sh
profile=profiles/configured-regtest-nu6.json
prefix=$(mktemp -d)/prefix
target="${CARGO_TARGET_DIR:-crates/offline-native/target}/release"
cargo build --locked --release --manifest-path crates/offline-native/Cargo.toml \
  --features fixture-factory --bin historical-canopy-reference --bin historical-nu5-fixture
(cd lean && lake build historical_policy_observer)
heights=$(seq -s, 278 297)
lean/.lake/build/bin/historical_policy_observer "$profile" --heights "$heights"
"$target/historical-canopy-reference" --observe-policy "$profile" \
  --prefix-index "$INPUTS/corpora/nu5-sprout/prefix.index.jsonl" --heights "$heights"
"$INPUTS/bin/historical-era-legacy" generate --profile "$profile" \
  --params "$INPUTS/parameters" --output "$prefix" --height 3 --seed 17717
"$INPUTS/bin/historical-era-modern" generate --profile "$profile" \
  --params "$INPUTS/parameters" --output "$prefix" --height 107 --seed 17717 \
  --funded-sprout-height 101
"$target/historical-nu5-fixture" --profile "$profile" --canopy-profile "$profile" \
  --canopy-corpus "$prefix" --output "$INPUTS/corpora/nu6" \
  --state-dir "$INPUTS/nu6-fixture-state"
python3 -B tools/zpoon.py --expected-contract-digest "$ZPOON_EXPECTED_CONTRACT_SHA256" \
  verify --suite integration --profile configured-regtest-nu6 --inputs "$INPUTS"
```

The configured history underclaims by one zatoshi at 279, activates NU6 at
280, halves subsidy at 282, changes recipient at 288, and ends funding at 292.
The NU6 lane compares full state through H295 and retains the H296
false-height control. It does not treat NU6.1 as unsupported.

Build the NU6.1 history from the same verified, source-generated `$prefix`
through H107. The producer checks the retained NU6 prefix identities and
effective pre-activation parameters, then generates a new continuation.

```sh
"$target/historical-nu5-fixture" --profile profiles/configured-regtest-nu61.json \
  --canopy-profile "$profile" --canopy-corpus "$prefix" \
  --output "$INPUTS/corpora/nu61" --state-dir "$INPUTS/nu61-fixture-state"
python3 -B tools/zpoon.py --expected-contract-digest "$ZPOON_EXPECTED_CONTRACT_SHA256" \
  verify --suite integration --profile configured-regtest-nu61 --inputs "$INPUTS"
```

The NU6.1 lane compares genesis-derived state through H411. It exercises
ten activation payouts at H296, recipient rotation at H300, payout
maturity at H395/H396, and the Orchard restriction starting at H408.
The late restriction control covers H411; H412 is the first supported
NU6.2 block, covered by its own lane. Public parameter checks are separate.

Extend the regenerated NU6.1 corpus through the NU6.2 interval:

```sh
"$target/historical-nu5-fixture" --profile profiles/configured-regtest-nu62.json \
  --canopy-profile profiles/configured-regtest-nu61.json --canopy-corpus "$INPUTS/corpora/nu61" \
  --output "$INPUTS/corpora/nu62" --state-dir "$INPUTS/nu62-fixture-state"
python3 -B tools/zpoon.py --expected-contract-digest "$ZPOON_EXPECTED_CONTRACT_SHA256" \
  verify --suite integration --profile configured-regtest-nu62 --inputs "$INPUTS"
```

The producer checks the original H0–411 prefix under the extended profile
and generates the H412 fixed-circuit Orchard coinbase and H413 spend against
the retained H407 anchor. The current NU6.2 lane ends at H419; the previous
H420 capability refusals belong to the original NU6.2-only source. The
producer requires fresh output and state directories; its writable state
is not a replay input.

`historical-nu5-fixture` was originally the NU5 fixture producer. It now
selects the continuation from `--profile`. Here, `--canopy-corpus` supplies
the retained NU6.2 prefix (H0–419), and the producer adds NU6.3 blocks
H420–479 without generating new NU5 blocks:

```sh
"$target/historical-nu5-fixture" --profile profiles/configured-regtest-nu63.json \
  --canopy-profile profiles/configured-regtest-nu62.json --canopy-corpus "$INPUTS/corpora/nu62" \
  --output "$INPUTS/corpora/nu63" --state-dir "$INPUTS/nu63-fixture-state"
python3 -B tools/zpoon.py --expected-contract-digest "$ZPOON_EXPECTED_CONTRACT_SHA256" \
  verify --suite integration --profile configured-regtest-nu63 --inputs "$INPUTS"
```

The NU6.3 lane replays from genesis and compares through H479. It checks
the Ironwood coinbase and later spends, a V5 Orchard spend with the new key,
a V6 mixed transfer with nonzero fees, and History V3 transaction counts
distinct from action counts. At H480 it requires both NU7 raw refusals,
with zero jobs and unchanged state even for a false coinbase height.

### NU7 opt-in boundary

The historical NU7 profiles are explicit opt-ins; the `configured-regtest-nu7`
selector is a fixture name, not an assertion that its selected network is
Regtest or that it proves public ancestry. The profile's network, activation
parameters, and prefix are observed independently. First compare the source
policy observer with pinned Zebra at selected NU7 landmarks; this profile's
activation and reissuance heights are 480 and 600:

```sh
profile=profiles/configured-regtest-nu7.json
prefix="$INPUTS/corpora/nu63/prefix.index.jsonl"
lean/.lake/build/bin/historical_policy_observer "$profile" --heights 480
"$target/historical-canopy-reference" --observe-policy "$profile" --heights 480 --prefix-index "$prefix"
lean/.lake/build/bin/historical_policy_observer "$profile" --heights 599,600,601,749,750 --stored-nsm-reserve 10000000000
"$target/historical-canopy-reference" --observe-policy "$profile" --heights 599,600,601,749,750 \
  --prefix-index "$prefix" --stored-nsm-reserve 10000000000
```

The H480 query interprets the activation seed from a stored zero. The H600
payout with a supplied reserve of \(10^{10}\) exposes the configured
coefficient directly. The NU7 observers also retain exact, one-under, and
one-over claims for fees 0–19. These are supplied-context component probes:
they do not prove that a public predecessor has any supplied balance.

Generate each corpus from its own checked predecessor with a fresh state
directory. The primary retains H0–479; the live-funding lane retains H0–411
and generates different ancestry from H412.

```sh
"$target/historical-nu5-fixture" --profile "$profile" \
  --canopy-profile profiles/configured-regtest-nu63.json --canopy-corpus "$INPUTS/corpora/nu63" \
  --output "$INPUTS/corpora/nu7" --state-dir "$INPUTS/nu7-fixture-state"
"$target/historical-nu5-fixture" --profile profiles/configured-regtest-nu7-funding.json \
  --canopy-profile profiles/configured-regtest-nu61.json --canopy-corpus "$INPUTS/corpora/nu61" \
  --output "$INPUTS/corpora/nu7-funding" --state-dir "$INPUTS/nu7-funding-fixture-state"
```

Both named integration profiles perform cold replay, rejection/repair and
full-state comparison. Do not substitute one lane's prefix or state
directory for the other.

The native boundary additionally has direct tests
`public_nu7_parameters_match_zebra_and_independent_integer_crossovers`,
`mainnet_nu7_funding_rotation_uses_actual_direct_p2pkh_recipients`, and
`configured_nu7_is_testnet_not_regtest_and_rejects_invalid_nsm_inputs`.
They establish parameter and recipient arithmetic only under their explicit
premises; none authenticates public history.

H425 remains V6 Sapling output-only. H426 extends that note's accepted tree,
and H429 spends the H425 note with genuine Sapling authorization (one spend
proof and two padded output proofs). The known-anchor control reuses that
spend proof at the accepted H425 anchor without changing the V6 TXID. It
prepares, then fails kind 6. At H424, the distinct mixed-proof control keeps
Orchard valid and the Ironwood proof length canonical; kind 11 succeeds and
kind 15 fails. Both controls leave the compared parent unchanged, followed
by acceptance of the healthy raw original. The whole-bundle native mutant
reuses the identical H424 negative request, accepts the wrongly selected
Orchard bundle at kind 15, and retains the original Ironwood receipt counts.
The V5 inflow and coinbase controls are supplied projections against H421,
not raw-block or cryptographic negatives.

The review capsule is a derived, path-independent export from passing
configured and mandatory observations. It contains the exact selected raw
blocks and native/worker exchanges, prefix and control indexes, full-state
comparison digests, and the isolated mutation's patch and responses. With
the matching source checkout (including pinned Zebra), verify it using the
separately delivered manifest digest:

```sh
python3 -B tools/historical_review_capsule.py verify "$CAPSULE" \
  --expected-manifest-sha256 "$CAPSULE_MANIFEST_SHA256"
```

The verifier requires one candidate and one Canopy reference snapshot per
comparison. The two must agree on the ordered component digests and counts,
canonical state and completion digests, and the identity fields shared with
the captured scalar state. The verifier checks consistency of the captured
evidence; it does not recompute omitted full state or cryptography.

To repeat the frozen native request, add `--provider` and/or
`--mutant-provider` with the exact recorded executable. To replay each parent
from genesis, use `verify --suite integration --profile configured-regtest-nu63`
with the sealed corpus under `$INPUTS/corpora/nu63` and the digest shown in
the capsule. The capsule intentionally contains neither a complete corpus
nor an entire runtime directory.

NU7 has a distinct export and verification format. It includes the accepted
primary fee case and its related negative controls, the actual activation and
first-reissuance parents, the separate funding repair, and native
authorization mutation frames. The mutation does not report a worker commit.
See the [source review handoff](nu7-review-handoff.md) for the complete package.

```sh
python3 -B tools/historical_review_capsule.py export-nu7 "$RUN/observations.json" "$NU7_CAPSULE"
python3 -B tools/historical_review_capsule.py verify-nu7 "$NU7_CAPSULE" \
  --expected-manifest-sha256 "$NU7_CAPSULE_MANIFEST_SHA256"
```

The production Mainnet initializer compares funding below H3,543,405,
including recipient rotations at H3,461,400, H3,496,400, and H3,531,400.
Changes solely beyond the supported interval remain distinct from
malformed in-interval profiles. Public deployment and funding checks do
not replay public ancestry.

For native iteration use `verify --suite integration --profile configured-regtest-nu7`
or `configured-regtest-nu7-funding`; `configured-offline-nu7` remains a
separate supplied-parent mode. The full bounded suite includes genuine proofs
and PoW, but
never runs the long Mainnet replay. Observations use a fresh directory beneath
`artifacts/verification/` by default; use `--run-dir` to choose another location.
Catalog queries, `config check`, and `docs --check` also work from a complete
source-only extraction; the vendored Zebra byte inventory must match its pin.
Query `NU6.3` or `NU7` for the supported interval and the capability boundary.
