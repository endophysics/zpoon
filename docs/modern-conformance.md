# Modern component comparison

Use [the selection](../decisions/modern-conformance.json) and [the scope of each discrepancy](../decisions/modern-review.json) together. The original source atlas, draft NU8 metadata and historical zcashd/Zebra execution still describe their original revisions. The independent modern source export is required for this comparison only. An assigned activation is not evidence that a public chain was observed. No service is started and no checkpoint or end-of-support check is bypassed.

From the repository root, with the original historical vendor provisioned and Python 3.11+:

```sh
mkdir -p artifacts
git clone https://github.com/ZcashFoundation/zebra.git artifacts/modern-zebra
git -C artifacts/modern-zebra checkout --detach ffb797028f9559fe330ee87f40d23068174cd834
git clone https://github.com/zcash/zips.git artifacts/modern-zips
git -C artifacts/modern-zips checkout --detach a2273ec795575a5d2e509fedec37b771c610b598
rustup toolchain install 1.100.0 --profile minimal
cargo +1.100.0 fetch --locked --manifest-path crates/modern-oracle/Cargo.toml
python3 -B tools/zpoon.py --expected-contract-digest "$REVIEWED_CONTRACT_SHA256" verify --suite modern --run-dir artifacts/modern-run
python3 -B tools/modern_conformance.py read artifacts/modern-run --receipt-sha256 "$REVIEWED_RECEIPT_SHA256"
```

Use a new run directory. Supply the original trusted receipt digest for reconsumption, not one obtained from a changed report. `read` checks the current source, exact original requests, expected and observed frames and build records; it does not execute or attest a new binary. `python3 -B tools/modern_conformance.py propose` prints a proposed ordered case inventory **without running the backend**. Changing the reviewed file is a separate review action, never a recovery step after disagreement. Historical bounded and integration suites do not select this backend.

The process uses a separate lock and a subset of the release packages. It checks the complete upstream source inventories, checksum-matched registry archives and unpacked files, and records the resolved features, compiler, generated outputs and actual executable. This does not certify the host linker, system libraries or the entire Zebra node. Discovery, exit, cutoff, operational failure, precondition, unsupported domain and returned component refusal are distinct. An `ok` observation can contain a negative verification result. A completed comparison means agreement with the **selected observation**, including a required divergence, not universal protocol agreement.

Use the standard rustup installation and crates.io sparse cache. Qualification copies only locked archives and index entries, uses new homes and an empty target, and permits only the reviewed repository Cargo configuration in the crate's ancestry. Both configuration filenames are checked. Host dev builds have no inherited wrappers, compiler flags or feature overrides. No compiled-cache qualification is offered. Earlier cached observations lack a sealed compilation origin; they remain observations, not fresh builds.

- `transaction`: Zebra's public codec, identities and ordered inventories on exact original extents, compared with independent Python readers. Epoch checks are first-party reconstructions; no full transaction verifier. Main selects V5/V6 only.
- `callback`: supplied, decoded legacy check events only. `build.rs` extracts the selected Zebra guard and flag selection, plus the 0.7.0 SDK flag check and missing-result conversion. Owned projections replace transaction, key and decoded modes; a mock result replaces signature verification. No scripts, signature bytes or transactions are supplied. This is not the unmodified interpreter entrypoint. The local terminal-demand rule is unchanged. See the [dated disposition](../decisions/modern-review.json) for the formats and epochs; NU8 observations belong only to the opt-in lane.
- `difficulty`: the unmodified Zebra state calculation compiled directly to reach its crate-private API. Configured Testnet target-only histories, not genesis or service admission. At H102 the source selects `03040000`; the required production observation is `0303e946`. H103 agrees at `0303ebaa`. Late activation excludes the *short-window cause* only with a well-sized retained context.

See the [generated discrepancy view](consensus-coverage.md#open-discrepancies) for unresolved authority choices. The catalog query includes dated implementation locators, conditions and affected claim IDs; local resolution is not an upstream status claim.
