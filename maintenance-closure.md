# Maintenance closure — Lean 4.37.1

**R1 and R2 fixed. Q1 partial. Q2 measured.** The original producer observations below are for main `7e959c64410d` and experimental NU8 `a58e05ad81ce`, not later reader, SHA, scenario or resource changes. See `maintenance/applicability.json` (origins, revisions, source-v2 and contract digests), `maintenance/turnaround.json` (raw samples) and `maintenance/index.json` (14 external `.tar.xz` capsules). Their original copies are under `delivery/` in the metadata supplement. Do not execute recorded commands or untrusted payloads.

## Corrections

- **NU8 only:** `examples/downstream/nu8_inventory.py` loads the repository Lean header parser. Fourteen registered controls exercise real imports, comments, fake imports, modifiers, omissions, substitutions, source and Lake-target identity, opt-in defaults and malformed headers. From `examples/downstream`: `python3 nu8_inventory.py`, `lake build NU8Consumer`, `python3 ../../tests/test_nu8_inventory.py -v`. The original and a nested-comment edit both compiled; hashes differ. See `nu8-checks:guard/` and `aggregate/`.
- **Both:** `identities-digests-script` now describes original V1, effective V2, V3–V6 execution on the maintained mixed acceptance/history route only. Reached trials bind original bytes and ordered resolved inputs. Interpreted primitives, generic staged BLAKE replies, older interfaces, ancestry and separate authorizations retain their boundaries. `recipes:r2/route-review.md` traces the consumers. The expanded selections differed only in this gap and the derived digest (`*-compiler:audit/decision.json`). Check the rendered view with `python3 tools/zpoon.py docs --check`; check the selected contract against the independently pinned digest. Neither check updates expectations. Rendering alone cannot detect an overclaim.

## Qualification boundary

- Built all registered Lean libraries, tracked modules, tests, exporters, metaprograms and applications from `de99d2e25130` / `da3077aa47ad`. Verified their exact Lean/configuration inputs against the selected trees and measured real Zebra/ZIP bytes. `*-compiler:build/project.json`, `audit/groups.json` and `audit/environment.json` bind the compiler, companion groups, application hashes, private bodies, statements, premises, axioms and runtime substitutions. All 17 elaborated mutation controls passed per branch. No suppressed partial-loop allowances.
- `*-checks`: fresh isolated **macOS** path and pinned local-Git installs; interpreted and linked clients, visibility and both primitive leaves. Pins `9eff00f7a0d0` / `a377283a683e` predate the backlog and final NU8 test-location cleanup, not client or Lean changes. Linux x86_64 ran process-supervision controls only. JSON transport, missing/stale companions, discovery versus executed cases and infrastructure classifications are separate from feature verdicts.
- Per branch: 569 original Script requests with 450 checked primitive exchanges, 410 VM requests, Sapling/Ironwood recovery with refusal and continuation, plus 478 accepted steps in each of native, local and ordinary histories (`*-mixed:mixed/observed.json`). NU8 adds V7 restrictions, acceptance and selection kernel audits, H642 local-future retry, failures, cross-activation and publication (`nu8-activation`). `nu8-concrete` covers BLAKE2b and BLAKE2s mutation witnesses and native/local Bonsai (45 hashes, 56 signatures, 11 VM cases, acceptance and selection through H602). Only identical isolated primitive inputs transfer to main; no duplicate execution credit. Main and NU8 each built the migration proof.
- **Not established:** no exact earlier full campaign was located for these maintained binaries. Five supplied Rust programs match the original `338ad48f05b6` build, not a fresh source-matched rebuild. See `native/providers.json` for source differences, including NU8 shielded code. Fresh locked Rust recovery and NU8 refusal tests do not close that gap. No full independent instrumented reference rerun, verified H1–105 prefix, public ancestry, cryptographic truth or new shielded/JoinSplit guarantee. These are configured-checkpoint observations.
- Historical `blake-retained` predates the EthLib removal; `sync-runtime-retained` is hash-only. `transition-retained` passed all 69 original queries with its independent 4.35.0-era reader, not current executables. Notes in `recipes:historical/` describe the original distributions, not present membership.
- Failed attempts are not passes. `recipes:before-*` and `guard-before-trivia-fix` preserve the loop-policy, inventory and test-location diagnostics. An NU8 catalog run overlapping the test-location documentation edit rejected a changed source binding (`extra/catalog-source-drift/`); only the frozen-source gate counts. The first cross read lacked the original fork H599 parent; `stages/cross-read.json` verifies the same worker responses with that input restored. Rust used the pinned project installation after a missing default component.

## Turnaround

Wall seconds on a shared Apple M3 Max, 16 cores, 64 GiB, Lean 4.37.1 `6be762c4573d`. One project build per condition, seven Lean threads, empty project `.lake` for clean, installed toolchain and OS caches warm, Lake downloads disabled. Edit trials used isolated baseline worktrees and the original client loop; cells are build / client / fresh private export. Full qualification was not repeated for each edit.

| Observation | Main | NU8 |
|---|---:|---:|
| Modules / apps | 864 / 40 | 1,248 / 63 |
| Clean / warm | 161.20 / 0.50 | 758.06 / 1.18 |
| Lake jobs built, clean / warm | 1,301 / 0 | 1,894 / 0 |
| Full environment export, inclusive | 518.23 | 2,184.26 |
| Implementation edit | 2.15 / 6.94 / 5.19 | 1.65 / 6.93 / 4.06 |
| Private proof edit | 1.26 / 9.81 / 13.51 | 0.72 / 6.22 / 4.80 |
| Comment edit | 1.64 / 6.30 / 3.69 | 0.83 / 6.00 / 4.85 |
| Warm client median, serial → bounded | 9.81 → 4.54 | 9.29 → 3.94 |

Implementation rebuilt Exec, Proofs, migration and the client. Private and comment edits rebuilt one proof-side job each and no client job. The private companion changed despite stable public `.olean`; all edits changed source identity. Every trial rechecked traces and private export and ran both client modes. Four independent `lean --deps` processes now overlap inside one Lake environment; no result cache. Three before and three after per track matched all 62 sources, 257 ordered bindings and the executable hash within each track. Raw wall, self and reaped-child CPU, setup, discovery, hashing, fixtures, native, reader and packing samples overlap; do not sum them as elapsed time or infer universal speedups.

## Review follow-up — retained evidence, not a new campaign

The 14 capsules, inventories, reports, index, original note, 20 logs and outer checksums are unchanged. `REPORT-REVISION.json` identifies the original report commits. The round-two reader is `maintenance/reader/` at main `6e6c6be9ede2c0b19e3e53d692cd99c8d5e5a77d` or NU8 `d6c9fc26042d4a35cee431256debd64ec8a595d3` over the original recipe Python files. `READER.json` lists the resulting files and hashes. The old `recipes` capsule remains historical data, not the acceptance reader.

- **Round one:** restored both complete source-v2 inventories and checked the compiler exports (45,726 / 65,912 declarations) and historical transition replay. The 14 NU8 inventory controls, header tests, authored/rendered/contract byte comparisons, `docs --check` and digest-pinned queries passed. The compiled nested-comment positive belongs to the original NU8 producer.
- **Round two:** reused that relocation and rechecked both common, native and mixed-history slices, NU8 activation/concrete, the 41-file delivery and the original reports (36 gates and unchanged timing tables). No new compilation, Linux supervisor execution, sandbox install, native campaign or performance sample. Q1 remains partial for the reasons above.
- **M4:** both consumers now validate the same registered schedules, sources, commands, discovery, transcripts and accounting. Catalog: 344/440 executions. Linux: one supervisor suite, ten mandatory identities and six inputs per track. Lean: 17 named mutations, including two credits from five upgrade unittests. The extra selection remains 6/49 executions.
- **M5:** the pristine build requires actual success, the absent target requires its specific failed build and diagnostic, and only the missing tool may fail before spawn. Saved commands and historical executable paths are data only.
- **Controls:** eight retained test groups passed. The original ten mutants and nine new variants per track failed at their intended checks; the latter also failed report comparison at the same checks. Separate synthetic main-checks capsules with the foreign ten-test suite (369 members) and failed pristine launch (365) passed relocation before semantic refusal. These are not original evidence. See `results/logs/{test-retained,diagnostics,report,finish}.log`, `old/`, `probes/`, `repack/` and per-track logs in `maintenance-review-results.tar.xz`. Original logs remain under `delivery/review-logs/`.

**C2 source only:** `FOLLOWUP-SOURCE.json` records both parent/target pairs (main `887155ad2c62` → `13d22e7c0098`, NU8 `013b7376239e` → `c9dcfaf724e0`). The shared `followup-source/tests/test_public_consumer.py` has SHA-256 `e0fa8ce3d69727cb7a8fc6c2b46e948904908d70e8ed2ec3ca4207da2f8461f4`. All 17 tests passed per track using this file. Fake Lake/Lean processes exercise out-of-order completion, importer associations, the four-child limit and no binding report on failure. The original catalogs still use the original 16-test file.

## Detached review

Start with independently trusted copies of this note and the selected reader. Use absolute paths, normal Python assertions and an empty `W`. Set `U` to the upload directory. Authenticate the upload ledger separately; its supplemental checksums are not the original producer ledger. Verify the following SHA-256 pins **before** extraction:

| File | SHA-256 |
|---|---|
| `maintenance-metadata.tar.xz` | `837bd25e14f38f07e9a355bc71e3320bcc82549fd3e7ff3f5deb70c994065cdd` |
| `maintenance-reader.tar.xz` | `a6e77485ae91c70f6b2c5a6b946d451def3e73521bbe16c8b32c1d43fc5c6498` |
| `maintenance-followup-source.tar.xz` | `63e49190fa94a767cb5416807055498692249248c5a736199abe03de4bc84f66` |
| `delivery/SHA256SUMS` (after extraction) | `67b83a5c0817cf7106adaa4f43e2950b82250c654dd90b6150d868f9557a7f5d` |

Prepare `M` and `N` as independent main and NU8 checkouts at the **original report** revisions `2bc3935639e08d209544ed6cfb605f3c3c5d1242` and `47def978b23d20bf5e11e067c8d3d7dec7a6f8b9`. These carry the selected code plus its reports. Provide complete `vendor/zebra` at `534549fe6b4c851b4785515fd03380cbea9e1a23` and the six pinned `atlas/source/zcash-zips-source/static/assets/fonts/` files per checkout. Match `index.json` external hashes. For the 28 historical omissions set `P` to the external directory with `zebra/` at `ffb797028f9559fe330ee87f40d23068174cd834` and `zips/` at `a2273ec795575a5d2e509fedec37b771c610b598`. Set `H` to the independently trusted transition reader (base `526eaf014d99cc525524e49fd332eac098ed553f`, reader tree `429a61d789da6506c8d989c54085972775230d84761c441bc923a12b808b1fc9`). No fonts or executable dependencies are supplied here.

```sh
set -eu
(cd "$U" && shasum -a 256 -c UPLOAD-SHA256SUMS)
tar -xJf "$U/maintenance-metadata.tar.xz" -C "$W"
tar -xJf "$U/maintenance-reader.tar.xz" -C "$W"
tar -xJf "$U/maintenance-followup-source.tar.xz" -C "$W"
tar -xJf "$U/maintenance-review-results.tar.xz" -C "$W"
D=$W/delivery R=$W/reader B=$W/readback
mkdir "$B"
cd "$N"
cmp maintenance/index.json "$D/index.json"
jq -r '.[].name' "$D/index.json" | while read -r name; do cp "$U/$name" "$D/"; done
python3 -B "$R/delivery_check.py" "$D"
(cd "$D" && shasum -a 256 -c SHA256SUMS)
relocate() {
    scope=$1; shift
    python3 -B "$R/relocate.py" "$D" "$D/index.json" "$B/$scope" "$scope" "$@"
}
for t in main nu8; do
    if [ "$t" = main ]; then cd "$M"; else cd "$N"; fi
    for s in source compiler checks mixed; do relocate "$t-$s"; done
done
cd "$N"
for s in nu8-activation nu8-concrete recipes; do relocate "$s"; done
relocate transition-retained "$P" "$H"
(cd "$M" && python3 -B "$R/readback.py" "$B" main project common native history)
python3 -B "$R/readback.py" "$B" nu8 project common native history activation
python3 -B "$R/report.py" "$W"
python3 -B "$R/finish.py" "$W" "$M" "$N"
python3 -B "$R/test_retained.py" "$W" "$M" -v
```

`report.py` compares the original reports in memory. `finish.py` also checks the two older supplements by exact membership and internal `SHA256SUMS`. Neither issues missing expectations. The last command perturbs temporary copies only. Stop on missing prerequisites; incomplete restoration is not a compiler or feature verdict.

Rerun the C2 test file against each trusted checkout without changing the historical test inputs (POSIX):

```sh
for t in main nu8; do
    if [ "$t" = main ]; then repo=$M; else repo=$N; fi
    c=$W/c2-$t
    mkdir -p "$c/tests"
    ln -s "$repo/tools" "$c/tools"
    cp "$W/followup-source/tests/test_public_consumer.py" "$c/tests/"
    (cd "$c" && python3 -B tests/test_public_consumer.py -v)
done
```
