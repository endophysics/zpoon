# NU7 source review handoff

The reviewed baseline was `5b243f9b492c96808a05e3cee723db888dd95f48`, source
closure `606dd957a7dbeb6d597e7f38a63bc1df1cc83a1f91beb1494bcc05e831d68d45`,
and selected contract `abc1b9505ed13bd88da130b0500d19d7226c5f69ad163cbc69fe4b0ae2652962`.
The current archive's `manifest.json` identifies the replacement commit and
closure separately. This handoff addresses defects in the review evidence and
proof scope; it does not report a discovered consensus execution defect.

## Reconstruct and rerun

The archive contains the exact tracked `source/` tree, including the selected
`requirements/current-contract.json`, the immutable atlas inputs, and the
pinned Zebra tree at `534549fe6b4c851b4785515fd03380cbea9e1a23`. The
source-closure calculation is `tools/observations.py:source_closure`. No Git
administration, runner build products, or local run directories are included.
`inputs/corpora/` contains the actual bounded manifests, indexes and indexed
raw bytes, including both NU7 lanes and their retained NU6.1/NU6.3 predecessors.
The pinned upstream archives in `inputs/sources/` are the exact run inputs.

Check the delivered archive SHA-256, then run `sha256sum --check --quiet SHA256SUMS`
from the extracted top level to verify regular files. The source closure also
binds the pinned Zebra symlink targets.

From the extracted `source/` directory:

```sh
export ZPOON_EXPECTED_CONTRACT_SHA256="$(python3 -c 'import json; print(json.load(open("../manifest.json"))["contractSha256"])')"
python3 -B tools/zpoon.py config check
python3 -B tools/zpoon.py docs --check
python3 -B tools/zpoon.py check
python3 -B tests/review_capsule_controls.py
python3 -B tests/lean_integrity_mutations.py
python3 -B tools/nu7_review_audit.py ../recompiled-audit.json
python3 -B tools/historical_review_capsule.py verify-nu7 ../evidence/capsule \
  --expected-manifest-sha256 "$(python3 -c 'import json; print(json.load(open("../manifest.json"))["capsuleManifestSha256"])')"
```

For native checks, provision the locked tools, parameters, zcashd SDKs and
adapters as in [native setup](native-checks.md). Full bounded validation also
requires Git metadata for the pinned Zebra revision. In the freshly extracted
source, attach that metadata without replacing the archive's vendor bytes:

```sh
git -C vendor/zebra init --quiet
git -C vendor/zebra fetch --depth=1 https://github.com/ZcashFoundation/zebra.git 534549fe6b4c851b4785515fd03380cbea9e1a23
git -C vendor/zebra update-ref HEAD FETCH_HEAD
git -C vendor/zebra read-tree HEAD
export INPUTS="$(realpath ../inputs)"
FAST=../recheck-fast
BOUNDED=../recheck-bounded
REVIEW_EVIDENCE=../recheck-evidence
python3 -B tools/zpoon.py verify --suite integration --profile configured-regtest-nu7 --inputs "$INPUTS"
python3 -B tools/zpoon.py verify --suite integration --profile configured-regtest-nu7-funding --inputs "$INPUTS"
python3 -B tools/zpoon.py adversarial --tier fast --run-dir "$FAST"
python3 -B tools/zpoon.py verify --suite bounded --inputs "$INPUTS" --run-dir "$BOUNDED"
python3 -B tools/nu7_review_evidence.py "$BOUNDED/observations.json" "$FAST/adversarial.json" "$REVIEW_EVIDENCE"
```

Use fresh directories for `FAST`, `BOUNDED`, and `REVIEW_EVIDENCE`. The archive
omits SDKs, adapter executables and proving parameters, not the exact identities
observed for them. `evidence/qualification.json` records those identities and
the required stage inventory. In portable receipts, `recorded:` names identify
non-delivered run files by their recorded hashes; `inputs/bin` and
`inputs/parameters` are the separately provisioned locations.

## Requirement → source → evidence

The atomic provision and claim owners are in `source/requirements/model.json`;
[coverage](consensus-coverage.md) is derived from that catalog. Evidence selectors
below refer to files under the archive's `evidence/` directory.

| Requirement | Implementation / ordinary check | Evidence selector |
|---|---|---|
| Final ZIP authority, upgrade selection and unsupported profiles | `atlas/source/source.lock.json`; `Zcash.Upgrades.Historical`; `check` and configured profile probes | `lean-audit.json`; `configured-regtest-nu7.json` → `nu7PublicParameterLedger` |
| Retained prefix and seed provenance | `tools/historical_nu7_evidence.py:qualify_nu7_ledger`; `SourceSeedToUnclaim` and `sourceScheduledSupplyBound` | `configured-regtest-nu7.json` → `nu7Ledger.prefix`, `landmarks.pre-activation`, `accounting`; read with the NU7 and NU6.3 raw indexes |
| Fee split, reissuance, seed handoff and monetary refinement | `Zcash/Accounting/Historical`, `Zcash/Chain/Historical/{AcceptanceProofs,LedgerProofs}`; paired policy observers and configured replay | Configured ledgers, paired supplied-context vectors in `nu7PublicParameterLedger`, compiled roots in `lean-audit.json`, and primary capsule transitions |
| Difficulty, header context, V4 retirement and decoded budgets | `Zcash/Header/Historical`, `Zcash/Upgrades/HistoricalShieldedLimits`, `Tests/HistoricalNu7Difficulty`; native profile tests and bounded controls | `public-headers.json`; `nu7Ledger.landmarks` and `controls`; `campaign-mandatory.json` |
| Inherited pools, native V5/V6, rejection, repair and cold replay | `crates/validation-runner/src/historical_replay.rs`; `qualify_nu7_ledger`; generic worker/refinement proofs | Both configured ledgers and `capsule/selection.json`; `lean-audit.json` for every finalization error |
| Live funding at activation, rotation, and exclusive end | `Zcash/Accounting/Historical/{Spec,Exec,Proofs}`; configured live-funding replay | `configured-regtest-nu7-funding.json` → `nu7FundingLedger.fundingPayments` and `controls`; funding negative and repair capsule exchanges |
| Q1 semantic capsule checks | `tools/historical_review_capsule.py`; `tests/review_capsule_controls.py` | `controls/catalog-integrity.json` → `review_capsule_controls.passedCases`; matching `.log` |
| Q2 five compiled genesis omissions, NU7 arithmetic countermodels, mandatory operator inventory | `tools/historical_genesis_mutants.py`, `tools/historical_nu7_accounting_mutants.py`, `tools/historical_cases.py`; full bounded gate | `campaign-mandatory.json` → `plannedCases`, `cases`, `selectedOperators`, `experiments`, `evidenceControls`; `compiled-witnesses/` and `controls/historical-adversarial.json` |
| Independent source ownership and generic execution-to-source proof chain | `tools/integrity.py`, `tests/lean_integrity_mutations.py`; ordinary `check` and bounded `lean-integrity` | `lean-audit.json`; `controls/lean-integrity.json` and `controls/lean_integrity_mutations.log` |

For the configured seed, `qualify_nu7_ledger` verifies each indexed original
through H479, sums scheduled issuance over positive heights H1–479, and
compares the six issued coordinates at the accepted H479 snapshot. It checks
240,625,000,000 minus 240,624,979,999 equals the 20,001-zatoshi logical seed.
The predecessor still stores zero. The public seed-to-underclaim relation is
an explicit premise, not a result of public parameter checks.

The capsule seals original bytes, ordered receipts, actual parent/child
comparisons and the selected Zebra routes. The old-branch mutation distinguishes
**native script authorization only**: it does not report a mutant worker commit.
Public vectors use supplied reserves and timestamp gaps. Neither they nor the
configured histories authenticate public-chain ancestry, verify Rust
cryptography, or imply snapshot import or reorganization support.
