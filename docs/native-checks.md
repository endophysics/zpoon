# Provision native checks

Run these commands from the repository root. For the common workflow and
evidence handoff, see [network upgrade qualification](qualification.md).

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

On a host with enough CPU and memory for two private builds, set
`ZPOON_QUALIFICATION_JOBS=2` when running bounded verification or the adversarial
campaign. This overlaps isolated Lean mutation jobs and, in bounded
verification, the two Orchard omission builds. The default is `1` (serial).
Baseline setup, native protocol sessions, and receipt checks stay serial;
the same cases and evidence are required with either setting.

Historical inputs contain `bin/{historical-era-legacy,historical-era-modern}`,
`parameters/`, `corpora/{fast,canopy,nu5,nu5-sprout,nu6,nu61,nu62,mainnet}/`, and `sources/`. The two zcashd
adapters require their original configured SDKs and runtime libraries.
`scripts/build-historical-eras-adapters.sh` builds them from provisioned SDKs.
`verify` builds the current Zebra Canopy adapter, Lean workers, and native
Rust providers offline. Pass `--source-archives DIR` if the original tarballs
live separately. The original 104-block Sprout regression ships in the checkout.

For a detached Sprout signature comparison, launch either full adapter with
`compare-signatures --profile FILE --params DIR` instead of `primitives`.
Send the same schema-v2 JSONL requests. A typed kind-2 `joinsplit_signature`
failure includes the same `sproutSignature` observation as a success: the
selected format, branch and revision, and the exact public key, signature
and sighash bytes supplied to the verifier. This does not change the
verdict, binding checks, or stop-at-first-failure receipt prefix. Operational
errors do not include an observation. Keep using `primitives` for checked
installation; its output is unchanged. The legacy adapter still does not
verify Groth16, and the modern adapter does not verify PHGR.

Rebuild `historical-era-legacy` from the current checkout for the mandatory
block byte components. The all-V1 lane uses `projectHeader: true` to observe
the original nonce and solution. The `effective-v2-sprout-component` and
`v3-overwinter-sprout-component` use `projectSproutRaw: true` to observe
complete BCTV14 JoinSplit transactions. V3 adds native group and expiry words
and their serialized bytes; the V2 response is unchanged. The V3 gate uses
original Mainnet blocks 347,500 and 347,501 from pinned Zebra vectors, and
separately labeled synthetic controls. The `v4-sapling-component` uses
`projectSaplingRaw: true` for the original Mainnet blocks 419,200–419,202
and independent fixtures. It observes signed balance, each Sapling
description, Groth16 JoinSplits, and both authorization tails from
decoded native values and their serialization. These pre-V5 byte lanes use the
normal pinned parameters and `project` only. Observing Groth16 or Sapling
proof bytes does not enable proof verification in the PHGR adapter.

The `v5-nu5-component` instead calls pinned Zebra's production transaction
reader and writer, including the locked `zcash_primitives` V5 reader. It
needs neither the historical adapters nor proving parameters. Native success
is compared at the actual bounded endpoint and against the original bytes;
typed refusals do not narrow the raw ZIP 225 grammar. See the
[V5 qualification command](qualification.md#nu5-v5-original-bytes).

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

### Covered Action proof isolation
 
For configured NU6.3 and NU7 Action bundles, `--local-ironwood` replaces each
covered aggregate proof job with a signature-only native job. Kind 18
checks Orchard signatures and kind 19 checks Ironwood signatures. They use
the original transaction occurrence and ordered previous outputs, including
the coinbase signing context. Every Action signature is checked regardless
of the spends-enabled flag; the Binding signature uses the bundle's
derived binding key. These replies contain no proof observation and report
zero proofs. Earlier Orchard jobs still use the applicable native circuit.
 
`historical-canopy-reference --primitives --profile PROFILE --prefix-index
INDEX --fail-covered-action-proof` refuses any submitted kind 11 or 15 at
the covered heights with an operational error before processing the
schedule. Header, script, history, tree and recovery operations, and kinds
18 and 19, remain available. Combine with `--without-sapling-batch` for the
joint local mode. Guarded frames also report `coveredProofCalls`, the
cumulative count at entry to Zebra's post-NU6.3 combined verifier, even
if called under a different job kind. Every frame, including close, must
report zero. Native guard refusal is not a consensus verdict.
 
`tools/ironwood_local_controls.py` consumes the pinned configured H0–428
history and its selected H429 sibling, checks fresh residuals for the
covered cases and replays local historical and retained workers. Pass
`--fork DIR` containing the retained mined H420–427 siblings; for fixture
generation pass `--mine historical-nu5-fixture`. The fork retains the exact
signed transaction bodies and recomputes mined headers against its own
history roots. Its shorter tip must beat ordinary H428 by cumulative work.
Pass `--signature-controls DIR` with `binding-auth.raw` and `spend-auth.raw`.
Their mined headers commit to the one-byte signature changes at H420 and
H424. Each must reach the matching terminal `completion/native_invalid`
receipt, leave the parent unchanged and admit the healthy continuation.
Use `--readback PACKET` to recheck detached inputs, receipt schedules,
full branch state and the worker observations without running the binaries.
 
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

For retained capsule verification and evidence export, see
[Read a sealed handoff](qualification.md#read-a-sealed-handoff).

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

### V5 ZIP 244 digest observer

Build the bounded V5 probe and native comparison helpers from the project
root. For a source-only extraction, first provision the exact Zebra pin
with `python3 -B tools/zpoon.py vendor zebra`; the gate checks the checksum
of `zebra-test/src/zip0244.rs` before consuming its literals.

```sh
(cd lean && lake build historical_v5_digest_probe Zcash.Validation.Historical.V5PreparedEndpointProofs)
cargo build --locked --offline --release -p zebra-oracle --bin zip244-zebra-observe --bin blake2b256-batch
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/zip244" v5-zip244-digests \
  --zebra-zip244 "${CARGO_TARGET_DIR:-target}/release/zip244-zebra-observe" \
  --blake-backend "${CARGO_TARGET_DIR:-target}/release/blake2b256-batch"
```

`zip244-zebra-observe` is a typed shared-domain comparison of final V5 TxID,
authorizing-data commitment, and requested signature digest. It is not a
block validator, Script executor, signature/proof verifier, RPC endpoint, or
V6 implementation. Its reports distinguish typed-reader refusal,
observer-precondition refusal, and operational failure; none is recast as a
Lean contextual-admission result.

For the out-of-range `SINGLE` case specifically, the observer-precondition
refusal is the required native outcome. The SDK helper's separate
empty-output `SINGLE` fallback is lower-level behavior, not a successful
checked digest or evidence that the signing context is valid. The staged
BLAKE helper comparison checks request/reply shape and finite observations;
it does not discharge the Truthful primitive premise.

### Transparent Script and signature operations

Authority: the accepted `fe4349d6a619e05226c261a9b2517c86a5fe18bf`
source union, protocol `a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8`
(unchanged from `d8c80085`). See `protocol.tex` labels `scripts`, `bips`,
`consensusfrombitcoin`, `txnencoding`, transaction and block rules, the
recorded [BIP 16](https://github.com/bitcoin/bips/blob/master/bip-0016.mediawiki)
reference and `zips/zip-0256.md`. BIP 16 applies from genesis, not Bitcoin's
activation date. ZIP 256 records conformance fixes, not a new activation.
The operational details below are recovered from the pinned helpers, not
inferred from current Bitcoin policy.

| Operation | Source and implementation | Observation |
|---|---|---|
| Frame | Both zcashd `src/script/script.h`, `CScript::GetOp2` | One opcode, direct 0–75 or PUSHDATA1/2/4 with unsigned little-endian length. Preserve empty and nonminimal pushes. No normalization or allocation by an unvalidated length. |
| Static count | `src/script/script.cpp`, `GetSigOpCount(bool)` | Stop before the first incomplete instruction, retaining the prefix. CHECKSIG and CHECKSIGVERIFY each cost one; CHECKMULTISIG and CHECKMULTISIGVERIFY cost 20 except in accurate mode immediately after OP_1…OP_16, when they cost that integer. Count both branches, never payload bytes. Disabled CODESEPARATOR remains forbidden to execute. |
| P2SH | `IsPayToScriptHash`, guarded `GetSigOpCount(scriptSig)` | Exactly `a9 14 <20 bytes> 87`. Complete nonempty unlocking scan, all opcodes ≤ `60` hex, including RESERVED. Count the last parser payload accurately, not the evaluated value. OP_0, OP_1NEGATE and small integer opcodes have empty payload. No hash check here. Missing, malformed or non-push-only selection contributes zero. |
| Block | zcashd `src/main.cpp`, era `Header`/`Scripts` and `PrimitiveBridge::One` | Charge every serialized input and output in legacy mode, even coinbase and skipped outputs. Additional charges only on ordinary P2SH spends in resolved order. The legacy bridge formerly returned the default zero even after successful verification; it now calls the same guarded helper. No public-chain failure is inferred. |
| Zebra | `534549fe6b4c851b4785515fd03380cbea9e1a23`, `zebra-script/src/lib.rs`, offline-native lock | `Sigops::sigops` uses `libzcash_script` 0.2.0 C++ legacy counting (comparison interpreter off). `CachedFfiTransaction::p2sh_sigops` uses `p2sh_input_sigop_count`, typed extraction and `zcash_script` 0.6.0 accurate counting. `Session::scripts` calls `is_valid` first. |

On supplied **invalid** P2SH spends the helpers can differ. `50 01 ac`
counts one in zcashd and zero in Zebra (RESERVED); `4d 09 02` followed
by 521 `ac` bytes counts 521 versus zero (push-size refusal). Zebra also
materializes small-integer stack values instead of empty payloads, with
zero charge either way. The model uses zcashd parser payloads. Its result
does not assert interpreter success, hash satisfaction or signature validity.
The comparator compiles unchanged `script.h` and `script.cpp` from zcashd
`0512e9eb00f97172346e0fac854625d59771e4f7` and
`6d856869e9c4cb9e6f3332db6fb04b956bb9fd3d`, with non-Script support
headers and `uint256`/string encoding units from the locked Cargo archive.
These helper observations are not adapter tests. The Zebra legacy helper
shares C++ ancestry.

The separate legacy lane links the Script receipt implementation used by
`PrimitiveBridge::One` against the selected `0512e9eb` SDK. It requires a
successful nonzero P2SH receipt, ordered previous outputs, coinbase, an
interpreter refusal and a non-P2SH spend whose previous locking script
contains an unexecuted `CHECKSIG`. Resetting the successful return count
to zero loses the P2SH charge; removing the P2SH guard adds a spurious
charge to that non-P2SH spend. Both mutants still pass `VerifyScript`.
The successful receipts go through `decodeFinalizeFrame` and
`Sigops.checkRows` against the decoded V1 original. Evidence replay checks
the selected build, driver and decoder commands, input and output bytes,
driver digests and transfer paths. It is not remote attestation. A static
sigop in an unexecuted branch does **not** exercise ECDSA. This is not a
full node, a new proving run or qualification of all era adapters.

The checked mixed route compares every receipt role after the authorization
commitment and exact receipt checks. A disagreement is operational
`sigops_provider`, not a permanent header verdict. The existing completion
guard uses `maxBlockSigops` (20,000 inclusive). `initializeGenesis` still
checks the interpreted header separately. Compatibility finalization
without original wire certificates does not inherit the stronger result.

`Sigops.pre_limit_bound` needs only an exact supported block wire view and
successful plan construction on its own transactions and supplied contexts.
`block_fields_bound` uses consecutive counted records and transaction cursor
steps: the sums I and O of input and output script lengths occupy at most
the original block length B. Redeem payloads lie inside their unlocks;
previous locks select them but are not new serialized occurrences. Legacy
is at most 20(I+O), additional at most 20I, total at most 20(2I+O) ≤ 40B.
With B ≤ 2,000,000, `pre_limit_transport` gives ≤ 80,000,000, below both
2^32 and 2^64, before either verification or the count guard. The receipt
corollary additionally requires agreement with the plan. This proves
mathematical fit, not C++/Rust arithmetic or conversion correctness.
`transport_bound` remains the smaller post-limit consequence.

The dependency audit checks the general proofs separately from a native-
evaluated, exactly decoded 1,164-byte V1 example with 20,020 operations.
It is an over-limit structural example, not a valid mined block. The real
finalize reader must preserve representable counts (even over 20,000) and
reject negative, fractional or oversized values without narrowing. Sigops
is u32; history leaf count provides an independent u64 wire control. A
malformed frame is not a consensus-limit verdict.

Focused invocation (fresh output; `INPUTS` contains `corpora` and `sources`).
Set `ZPOON_LEGACY_SDK` to the provisioned legacy SDK. For a separate Linux
build host, `ZPOON_LEGACY_SSH_HOST` selects it and `ZPOON_LEGACY_FHS`
names its build environment. `ZPOON_LEGACY_ENV` optionally selects the
provisioned compiler environment script. Missing provisioning blocks the lane; it
does not fall back to the helper comparison.

```sh
(cd lean && lake build script_sigops_probe historical_worker mixed_block_commitments_probe Tests.ScriptSigopsDependencies)
cargo build --offline --locked -p zebra-oracle --bin sha256-batch --bin blake2b256-batch
cargo build --offline --locked --manifest-path crates/offline-native/Cargo.toml --bin historical-canopy-reference --bin script-sigops-observe
python3 tools/qualification.py --root . --output "$OUT" script-sigops --inputs "$INPUTS"
python3 tools/zpoon.py adversarial --tier fast --domain script-sigops
python3 tests/test_script_sigops_reference.py -v
python3 -m unittest discover -s tests -p test_script_sigops_reference.py -v
```

The configured fixture prefix uses `--sigops-prefix` only before NU5,
bound to the indexed original block and raw digest at each height. It
uses Zebra V1 history and pre-Canopy plaintext recovery where applicable.
No old receipt is imported. At NU5 the ordinary selected `--primitives`
service takes over. A compatibility worker reconstructs the parent;
the target, refused attempt, retry and successor use the raw staged mixed
route. NU5 H34 spends an earlier transaction's output, NU6.1 H396 spends
a mature parent P2SH coin, H300 includes a genuine invalid authorization
control, and NU7 H481 has both V6 and V5. Only the short NU5 prefix
also runs a raw checked actor from genesis through H35, with V1, V3,
V4 and V5. Effective V2 is structural only. Its H34 authorization mutation
and wrong count together must fail the combined commitment first.
These are configured examples only. The structural mixed-format
and completion-limit witnesses are not asserted to be authorized blocks.

The saved-evidence check consumes the same schedule without starting
providers. It derives complete batches from prepared jobs, pairs projection,
execute and finalize in order, and checks session close, probe dispositions,
original input identities and complete worker snapshots at all three cuts.
Worker totals count emitted jobs and consumed finalize receipts; the external
genesis header is counted at the prefix provider only. A failed batch may
return fewer receipts than submitted jobs. The rehashed transcript controls
run on a copy of the newly captured H396 campaign. They are evidence tests,
not additional native verifications.

### Mixed V1–V6 block commitments

The bounded suite runs this gate after the current configured NU5, NU6,
NU6.3 and NU7 lanes. Supplied-parent probes restore their prefix through the
compatibility worker (checked MMR with native note-tree receipts). Their raw
candidate and live continuation comparisons do not run that earlier prefix
through raw mixed preparation. The compatibility history comparisons also
omit dormant pool fields.

The full checked history case requires one live NU7-prefix actor from
initialization, raw mixed preparation and checked note/MMR installation at
every positive height, and exact readback of both pools even while dormant.
It reuses the bounded corpus's genuine associated authorization receipts,
not the compatibility worker's installed states. The independent history
reference shares native compression. Neither case authenticates public
ancestry or gives an unconditional cryptographic verification theorem.
An earlier pass cannot qualify a new source identity.

To build just the comparison tools:

```sh
(cd lean && lake build mixed_block_commitments_probe)
cargo build --locked --offline --release -p zebra-oracle --bin sha256-batch --bin blake2b256-batch
cargo build --locked --offline --release --manifest-path crates/offline-native/Cargo.toml \
  --bin mixed-block-zebra-observe --bin historical-canopy-reference
```

The raw completion probe needs `--note-tree NATIVE` for checked note
compression; the qualification command names that provider through
`--note-tree-backend`. A structural or prepare-only invocation does not
perform note-tree installation.

### Local personalized BLAKE2b-256 in the checked actor

`mixed_block_commitments_probe` keeps the native provider by default. The
opt-in `--concrete-blake-history` session starts at checked initialization,
not at a supplied projection. It uses the same original cursor, retained
parent, receipt jobs, `prepareExactM`, `finishM` and `publishState` as native
history. Selection is fixed before the first frame; neither a frame nor a
provider failure can change it.

| Checked call | Local selection | What still checks or supplies it |
| --- | --- | --- |
| V5/V6 identity and authorization, authorization parents, combined header | `ConcreteBlake.exchange` at the mixed actor's batch boundary | Original-byte schedules, message and frame limits, ordered full echo and width |
| Sapling authorization input | Same batch boundary, separate signing trace | Checked message and mandatory receipt comparison; not a proof of signatures or proofs |
| Dynamic Script trial | `ScriptTrace.capture` selects local batches **before** asking for ECDSA | Retain and compare the selected replies during checked replay; check exact consumption, including false trials |
| Parent and next ZIP 221 rounds | `ConcreteBlake.historyExchange` at the singleton boundary | Same phased plans, request bounds, response checks and round traces |

`ConcreteBlake.validateExact` fixes the pure hash too. The byte model, not
another provider's output, interprets these calls. Total function equality
does not remove operational limits or make the RFC counter bound vacuous.
The comparison lane can run a second, native actor for evidence; it never
supplies a missing local answer.

Pre-V5 SHA identities, SHA Merkle construction, Script hash opcodes and
ECDSA, foreign projection, proof and signature verification, Ironwood
recovery (including its internal hashes), Sinsemilla and Pedersen keep their
own boundaries. Native observers may hash internally. The local selection
does not authenticate ancestry, initial roots, deployment or profiles,
change `discrepancy:script-prohibited-message`, or enable NU8.

For ordinary use build the mixed actor and providers as above.
Use the same initialization and ordered
`request`/`receivedAt`/`finalize` JSON lines as `--checked-history`:

```sh
lean/.lake/build/bin/mixed_block_commitments_probe target/release/sha256-batch \
  target/release/blake2b256-batch --concrete-blake-history "$INITIALIZE" \
  --note-tree crates/offline-native/target/release/historical-canopy-reference < "$FRAMES"
```

The second positional argument is retained for CLI compatibility; no
covered operation may call it in this mode. Ordinary local validation
captures signing digests before ECDSA and checks replay and exhaustion,
without the additional pure Script check or verbose Script report.
An optional `{"command":"snapshot"}` line reads the full published state
without changing it. It counts toward the 1,024-frame limit, not the job number.

`--blake-audit HEIGHTS` enables per-step timing and Script diagnostics
throughout the session. At the comma-separated candidate heights it adds
full before/after snapshots and, on local success, a second pure validation
from the original bytes. The paired gate uses
`--script-history` for its native comparison. It requires the Script
manifest named below. Use the fresh primitive prerequisite for this pin:
`--fresh-algorithm` runs the baseline and all three offset/counter mutants
from the current source, or `--algorithm-evidence "$ALGORITHM_CAMPAIGN"`
requires the original reviewed BLAKE fast campaign `campaign.json`
(SHA-256 `a88a1f906dbd6fdd449bd78eeeaf1da20e752f294d7afb03ff6d9535d6e1b8ef`).
Fresh execution retains the edited sources, binaries, raw observations,
proof logs and scoped exports for detached comparison. It does not replace
or relabel the historical campaign.
The historical evidence names a different implementation and cannot
qualify the new package. The gate reconstructs modern Sapling traces for
pinned, previously successful Script frames from their exact source bytes;
these are supplied receipts, not new SDK observations. A changed last byte
in the H412 expansion must fail locally before authorization and tree work.

```sh
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/blake" concrete-blake \
  --sha-backend target/release/sha256-batch --blake-backend target/release/blake2b256-batch \
  --note-tree-backend crates/offline-native/target/release/historical-canopy-reference \
  --script-capsule "$ISSUED_SCRIPT_ROOT" --fresh-algorithm
python3 -B tools/script_vm_capsule.py --gate concrete-blake export "$RUN/blake" "$ARCHIVE"
python3 -B tools/script_vm_capsule.py --gate concrete-blake unpack "$ARCHIVE" "$ISSUED" \
  --manifest-sha256 "$DIGEST"
python3 -B tools/script_vm_capsule.py --gate concrete-blake verify --issued-root "$ISSUED" \
  --manifest-sha256 "$DIGEST" --vendor vendor/zebra
```

Use a new run directory outside the source inventory. The gate builds both
Lean executables and their audit imports itself, with no supplied mixed or
NU8 probe and no reuse of `lean/.lake`. Supply the native providers separately.
Export outside the checkout; pin the emitted v2 manifest digest as `DIGEST`
before unpacking. The verifier needs separately installed matching Python
tools and the matching external Zebra tree, not the original build directory.


### Historical JoinSplit integration

`scripts/build-historical-eras-adapters.sh` checks the selected SDK archive
and parameter hashes. `HISTORICAL_ERA_BUILD=legacy` requires both PHGR keys;
`modern` does not load PHGR. Both require the Sapling and Sprout Groth16 files.
`all` checks both full builds. These are daemon-linked adapters, not equivalence
proofs; a daemon version string or a standalone signature call is not a mixed
installation. Keep the actual link, launch, stream and profile identities.

The focused Linux x86_64 comparison uses 2.0.7 (`0512e9eb00f9`) for the
configured PHGR H101–H103 family and 4.1.1 (`6d856869e9c4`) for V4 Heartwood
H101 and Canopy H106. The latter cannot project the later H431 block. Do not
interpret that capability failure as a signature result. The linked Lean mixed
finisher and ancillary hash actors run separately on Darwin arm64. Readback of
an offline observation is not re-execution on the reader's host. See
[local signature modes](historical-validation.md#local-joinsplit-authorization).

### Sapling batch boundary

For [local proof comparison](public-api.md#individual-sapling-proofs),
a positive combined receipt is still required by the history worker but
is **not** interpreted as an individual proof result. The SDK individual
comparison is separate: `groth16` 0.2.2 verifies the decoded Spend or Output
against the corresponding `zcash_proofs` 0.31.0 key and ordered explicit
field elements. The Lean checker uses the original verifying-key prefixes,
not an SDK success bit, a setup regenerated from the circuit or an unverified
prepared key. Both native and local checks can reject; neither repairs the
other's result.

`historical-canopy-reference` compares the original Sapling interval with
the selected Zebra bundle before passing that bundle and the common ALL
message to `sapling-crypto` 0.9.0. `check_bundle` only queues; `validate`
uses fresh randomness and separate Spend and Output keys. Successful V5/V6
receipts expose public inputs and bytes; `saplingFailure` separates queue
from final batch rejection. Adapter errors and missing providers are not
consensus verdicts. For V4 the distinct `saplingV4Authorization` receipt
carries each original Spend anchor. Its ZIP 243 input has no resolved-coin
suffix. Before NU5 the canonical verifier can witness compatible success;
legacy-only nonce encodings unavailable to it are an operational gap, not
an invalid transaction. The old 4.1.1 direct FFI is not a batch observer.

The indexed pre-Canopy route requires the digest-bound sibling
`historical-pre-canopy-signature` built with the pinned libsodium 1.0.15
(`ZPOON_LEGACY_SODIUM_PREFIX`); absence or substitution is operational.
Canopy selects ZIP 215. `sproutSignature` covers one transaction, while
`sproutProof` records each proof's original bytes, verification key digest,
`hSig` inputs and nine multipacked scalars. The legacy and Groth16 capacities
are 253 and 254 bits. These observations bind calls, not security of the setup.
`tools/joinsplit_read.py` and `tools/v4_sapling_read.py` read the corresponding
issued histories without rerunning native code. Run identity and the final
consuming source are separate. A verifying-only legacy build is not a daemon.
The private vectors are reconstructed from the queued typed accessors and
the pinned `verifier.rs` formulas, not captured inside Bellman. Bellman
0.15.0 takes seven and five explicit BLS12-381 scalar elements respectively;
IC[0] supplies the implicit one. The Spend nullifier is split at bit 254.
Zebra's bundled `LocalTxProver` loads the verified parameter files through
`zcash_proofs` 0.31.0 and `wagyu-zcash-parameters` 0.2.0. The adapter labels
are SHA-256 of `VerifyingKey::write` prefixes, not provider attestations:

* Spend (8 IC, 1636 bytes): `e0e847a3937ce78989e3416e908439a1d853287863645095d5e2bbadeeec9869`.
* Output (6 IC, 1444 bytes): `d7a655f6f58745f17bf5344682d25d15967e39b575d072335e14ace0a871bd0c`.

The mandatory NU6.3 key test receives `ZPOON_SAPLING_PARAMS_DIR` from the
selected input directory. It verifies both complete files, checks the
role-specific prefixes and IC counts, and replaces a same-role IC element
without changing the length. It also exercises Zebra's bundled loader.
The pinned private wrappers expose preparation but not serialization or
equality. Correspondence with the objects used by `validate` therefore
depends on the retained constructors and loader path. The capsule includes
their exact registry source files, lock versions and checksums, not the
parameter files or a dynamic attestation.

Run the concrete matrix with `cd lean && lake build sapling_boundary &&
.lake/build/bin/sapling_boundary`. From the repository root, run
`python3 -B tools/sapling_mutations.py FAULT --output NEW_DIR` separately
for `later-spend`, `nonidentity`, `association` and `balance-sign`. Each
requires a healthy baseline and the expected behavioral failure, not a
build failure. `balance-sign` mutates only the source witness net.

The binding component replays the seeded H108/H412 coinbase, H425/H426
Output-only and V5/V6 H429 Spend factories through the locked builder's
padding, shuffle and trapdoor draws. The Sapling gate compares these SDK
commitments and independent openings with original observations, then
checks the installed Sapling balance on the worker and checked-history
routes. These are known test openings, not a signature or proof extractor.
H301 remains a separate V4 verification regression.

The bounded control retains the executable identities and both checked
histories. Its Python expectations share original bytes and the existing
digest reference, not the SDK field, point or key constructors. The
`historical-nu5-fixture --sapling-context PROFILE CORPUS NEW_DIR` factory
is test-only and requires the pinned configured NU6.3 prefix.

### Sapling state from accepted history

Use a fresh output directory and the issued Script root pinned below.
The native providers are the locked SHA and note-tree binaries built
[for the Sapling tree component](#sapling-note-tree-component). The gate
builds the mixed actor and proof imports in an isolated Lake project,
compares the semantic export to the selected contract, and checks the
downstream example. No previously built Lean actor is accepted.
`--sapling-inventory` on the audited local BLAKE actor emits both the keys
and values of the actual Sapling tables. It does not import any new state.

```sh
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/provenance" sapling-state-provenance \
  --sha-backend target/release/sha256-batch \
  --note-tree-backend crates/offline-native/target/release/historical-canopy-reference \
  --script-capsule "$ISSUED_SCRIPT_ROOT"
python3 -B tools/script_vm_capsule.py --gate sapling-state-provenance export "$RUN/provenance" "$ARCHIVE"
python3 -B tools/script_vm_capsule.py --gate sapling-state-provenance unpack "$ARCHIVE" "$ISSUED" \
  --manifest-sha256 "$DIGEST"
python3 -B tools/script_vm_capsule.py --gate sapling-state-provenance verify --issued-root "$ISSUED" \
  --manifest-sha256 "$DIGEST" --vendor "$PWD/vendor/zebra"
```

Keep the archive outside the checkout; `DIGEST` is the separately retained
manifest SHA-256 printed by export. Verification uses a trusted matching
reader and the checked external vendor tree, never the archived binaries.
See [claim and execution scope](qualification.md#sapling-state-from-accepted-history).

### Sapling note-tree component

The `sapling-tree-component` control needs the mixed actor, the bounded
component and the selected NU7 prefix. Use a new output directory. For a
portable run, use the issued Script campaign whose manifest SHA-256 is
`b77442ec93db2bfe8c956cb5fdcf275ae6d7b8166cc175597e3e8b48fa696b6a`.
This reuses its original blocks, initialization and production receipts,
not its acceptance results or any archived executable.

```sh
(cd lean && lake build historical_sapling_tree_component mixed_block_commitments_probe \
  +Tests.SaplingTreeDependencies +Tests.SaplingTreeFinisherMutationGuard +Tests.SaplingTreeCodecMutationGuard)
cargo build --offline --locked --release -p zebra-oracle --bin sha256-batch --bin blake2b256-batch
cargo build --offline --locked --release --manifest-path crates/offline-native/Cargo.toml \
  --bin historical-canopy-reference
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/tree" sapling-tree-component \
  --sapling-tree-component lean/.lake/build/bin/historical_sapling_tree_component \
  --mixed-probe lean/.lake/build/bin/mixed_block_commitments_probe \
  --sha-backend target/release/sha256-batch --blake-backend target/release/blake2b256-batch \
  --note-tree-backend crates/offline-native/target/release/historical-canopy-reference \
  --script-capsule "$ISSUED_SCRIPT_ROOT"
```

The live combined campaign instead uses
`--inputs "$INPUTS" --nu7-observation "$NU7_OBSERVATION"` on the last line.
This `current-nu7` lane requires the original stage, including its worker and
native captures, at verification time. Its observation metadata alone cannot
authenticate receipts. Detached export and verification of that lane are
refused. The retained Script lane does not qualify as a fresh NU7 capture.

Export outside the checkout. Pin the printed manifest digest separately.
The relocated reader requires identical installed checking tools and the
selected external Zebra tree, but does not execute archived code.

```sh
python3 -B tools/script_vm_capsule.py --gate sapling-tree-component export "$RUN/tree" "$ARCHIVE"
python3 -B tools/script_vm_capsule.py --gate sapling-tree-component unpack "$ARCHIVE" "$ISSUED" \
  --manifest-sha256 "$DIGEST"
python3 -B tools/script_vm_capsule.py --gate sapling-tree-component verify --issued-root "$ISSUED" \
  --manifest-sha256 "$DIGEST" --vendor vendor/zebra
```

### Orchard-protocol note-tree component

The bounded `note-tree-component` uses the locked `historical-canopy-reference`
binary with its fixture factory disabled. It needs no proving parameters,
historical adapters, or replay corpus. With the pinned sources and offline
dependencies provisioned, run:

```sh
(cd lean && lake build historical_note_tree_component +Tests.NoteTreeDependencies)
cargo build --locked --offline --release --no-default-features \
  --manifest-path crates/offline-native/Cargo.toml --bin historical-canopy-reference
python3 -B tools/qualification.py --root "$PWD" --output "$RUN/note-tree" note-tree-component \
  --note-tree-component lean/.lake/build/bin/historical_note_tree_component \
  --note-tree-backend "${CARGO_TARGET_DIR:-crates/offline-native/target}/release/historical-canopy-reference"
```

The observer uses `incrementalmerkletree` 0.9.0, `zcash_primitives` 0.31.0
and selected production Zebra tree methods. It compares exact SDK
frontier-v1 bytes, not RPC serialization. The live per-node transport
uses the native `sinsemilla` 0.2.0 implementation; the bounded
small-depth model instead tests the tree structure with an order-sensitive
merge. Component evidence reconstructs the exact parent and output tree
from the ordered primitive exchanges, including a refused parent prefix
or the healthy retry after a wire fault. This checks what the execution
consumed, not whether the native primitive is correct. The component
does not establish genuine mixed-block acceptance. See
[the qualification boundary](qualification.md#orchard-and-ironwood-note-trees).

The proof-consumer target is required on a cold project cache. The gate
executes it before testing whether reintroduced whole-append truth is
detected; the component executable alone does not build that import closure.

To retain a completed component directory, export its **unchanged** receipt
and witnesses. Use the receipt digest recorded by the producing run:

```sh
python3 -B tools/historical_review_capsule.py export-note-tree \
  "$RUN/note-tree" "$RUN/component-capsule" --expected-receipt-sha256 "$RECEIPT_SHA256"
python3 -B tools/historical_review_capsule.py verify-note-tree \
  "$RELOCATED_CAPSULE" --expected-manifest-sha256 "$MANIFEST_SHA256"
```

The exporter prints the manifest digest to pin separately. The capsule can
be compressed for transfer. Verification resolves the retained witnesses
relative to the capsule, checks their hashes, and reconsumes the reference
comparisons without running Lean or a native provider. Absolute source,
toolchain, and executable paths in the original receipts are provenance
only, not restore prerequisites.
