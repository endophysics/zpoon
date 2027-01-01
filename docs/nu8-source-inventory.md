# NU8 source inventory

The primary source is the tracked export of [`zcash/zips` at `fe4349d6a619e05226c261a9b2517c86a5fe18bf`](https://github.com/zcash/zips/tree/fe4349d6a619e05226c261a9b2517c86a5fe18bf); the previous pin was `d8c8008515e3b2755072a2678f8bcabf3e4e84db`. Paths below link to the corresponding files in the local export. Digests are full SHA-256 of those files. Source IDs refer to the [requirements catalog](../requirements/model.json); protocol IDs name individual containers in the same source file. Status is the upstream header at this revision, not the catalog's project status.

The selected commit is dated `2026-12-11T08:50:00Z`, acquired on `2026-12-11`. It was current upstream main at acquisition; the refresh includes the numbered NU8 sources without a change to the protocol subtree.

Draft ZIP 280 specifies Testnet activation at height 4,726,000 and leaves Mainnet activation TBD.

## Deployment checklist

The disposition column describes the project boundary: future consensus proposals without a modeled rule are catalogued as *unresolved/incomplete*, not attached to existing proofs; *excluded* means the indicated wallet, peer or process service is outside the validator scope. Mixed documents must not have their consensus parts excluded with their service parts.

| Catalog source ID and exact selected source | SHA-256 | Raw status / revision | Relationship to Draft ZIP 280 and project disposition |
|---|---|---|---|
| [`source:protocol:networkupgrades`](../requirements/model.json), [`protocol/protocol.tex`](../atlas/source/zcash-zips-source/protocol/protocol.tex) | `a38687446ed5be85e54d82e8879fc8137e45546dfe96dea33b48290c76cac3a8` | Conditional source union; build Git description `v2026.9.1-194-gfe4349`, not a compiled edition or ZIP status | Listed primary source; selected historical consensus containers remain incomplete. No NU8 compiled edition or implementation follows from this listing. |
| [`source:zip:zip-0280-md`](../requirements/model.json), [`zip-0280.md`](../atlas/source/zcash-zips-source/zips/zip-0280.md) | `34d8406e65845979a2ceb5a0562f49b109e227a8a9b326ed9e9d1381d4a92db5` | Draft | Deployment proposal; future consensus source incomplete; network service separate and excluded. Draft branch and protocol constants are not modeled deployment. |
| [`source:zip:zip-0200-rst`](../requirements/model.json), [`zip-0200.rst`](../atlas/source/zcash-zips-source/zips/zip-0200.rst) | `ba6b7c05c1d2e4e005e0a95c1fa322514c4161a3112d0ed55d1f9358d6574892` | Final | Upgrade mechanism listed as primary source; consensus obligation incomplete, with existing claims limited to their selected eras. |
| [`source:zip:zip-0219-md`](../requirements/model.json), [`zip-0219.md`](../atlas/source/zcash-zips-source/zips/zip-0219.md) | `a994b2331342d131f552a9de3989b1c36a6edc8062f6c8b8b45ab5769492448d` | Draft | [Experimental sign and coinbase checks](qualification.md#experimental-zip-219) only. No public schedule, full admission or wallet migration. |
| [`source:zip:zip-0233-md`](../requirements/model.json), [`zip-0233.md`](../atlas/source/zcash-zips-source/zips/zip-0233.md) | `7ff27d5df2f87ed694e759041f95e983e5cfa4d6bc4a5ae11a9f5f7175da924c` | Draft | Listed funds-removal mechanism; future consensus incomplete. NU7 did not deploy it; that fact is not a blanket exclusion of this later proposal. |
| [`source:zip:zip-0248-rst`](../requirements/model.json), [`zip-0248.rst`](../atlas/source/zcash-zips-source/zips/zip-0248.rst) | `4d381fe5c007aa77771d289c2918c835ddf96bb07f5b3ecebfea21b8d1181cbf` | Draft | [Experimental V7 envelope](qualification.md#experimental-v7-envelope) and [selected shielded wire projections](qualification.md#experimental-v7-shielded-payloads). Future consensus incomplete; wallet scope distinct. |
| [`source:zip:zip-0273-md`](../requirements/model.json), [`zip-0273.md`](../atlas/source/zcash-zips-source/zips/zip-0273.md) | `ed110d49d8d5f9a2a58610331d770c3a435a9ca077e7c3c090aa6731d1367582` | Draft | [Experimental PQ authorization](qualification.md#experimental-v7-pq-authorization) for format 0, scheme 1 and variant 0; no wallet, relay or global block verdict. |
| [`source:zip:zip-0274-md`](../requirements/model.json), [`zip-0274.md`](../atlas/source/zcash-zips-source/zips/zip-0274.md) | `5a75c81eade1c9c4b911debcbb70f113f081b634a33ef0dc79bf7cdc7fd92560` | Draft | [Bonsai verification](qualification.md#experimental-v7-pq-authorization) under full-width hash interpretations and a pinned native implementation premise. No signature security or deployment claim. |
| [`source:zip:zip-1018-md`](../requirements/model.json), [`zip-1018.md`](../atlas/source/zcash-zips-source/zips/zip-1018.md) | `4dbba884ca85aa580e2cefba0a51ac5d91a7379357f6e43ee5a084f943634500` | Draft | Listed funding and removal proposal; future consensus incomplete, governance/process distinct. It declares amendments to ZIPs 207, 209, 214, 237, 1015 and 1016. |
| [`source:zip:zip-2002-rst`](../requirements/model.json), [`zip-2002.rst`](../atlas/source/zcash-zips-source/zips/zip-2002.rst) | `3916a2ddd8a322166a7c76abd6ce5112a2eb95fb849883e68c1e81f9f20da3c1` | Draft | Listed explicit v7 fees; future consensus incomplete. |
| [`source:zip:zip-0316-rst`](../requirements/model.json), [`zip-0316.rst`](../atlas/source/zcash-zips-source/zips/zip-0316.rst) | `eebbc0ece48aceba0286101bbfeeff475f0f110f4da0d7552559e19ef7333fa2` | [Revision 0] Active, [Revision 1] Withdrawn, [Revision 2] Draft | Listed updated unified addresses and viewing keys; wallet/standards service outside validator execution, not consensus proof. |
| [`source:zip:zip-0333-md`](../requirements/model.json), [`zip-0333.md`](../atlas/source/zcash-zips-source/zips/zip-0333.md) | `7a30510438a10ae7a2d0e5d61e3809e2f85bf390f40b61438e544d7775da4421` | Draft | Listed wallet key/address derivation; depends on ZIPs 274 and 316; wallet service outside validator execution. |
| [`source:zip:zip-0201-rst`](../requirements/model.json), [`zip-0201.rst`](../atlas/source/zcash-zips-source/zips/zip-0201.rst) | `072f70a6556b14f14bb7e654b61a20fcdc71bd2200480e64d7af63d6291da6bf` | Final | ZIP 280 applies its peer handshake/management; peer service excluded from validator scope. |
| [`source:zip:zip-0204-rst`](../requirements/model.json), [`zip-0204.rst`](../atlas/source/zcash-zips-source/zips/zip-0204.rst) | `acf3efa2390cf54b96e47c1fda0f93d52445e1e7a3498535ea23b70cfe51e809` | Draft | ZIP 280 references it for network protocol version assignment; P2P service excluded from validator scope. |

## Capability boundary and registries

Historical profiles accept `consensus.activations.nu8` as an optional cutoff strictly after scheduled NU7. Missing or `null` means unscheduled; neither setting imports the draft Testnet height. At and after an explicit cutoff, both preparation routes derive the next height from the retained parent and return `unsupported` (`nu8`) before provider dispatch or state changes. The original-byte route also refuses before consensus decoding. NU7 remains the last executable era.

[`Zcash.Network.NU8`](../lean/Zcash/Network/NU8.lean) records Draft ZIP 280's branch ID `0x42e13092`, Testnet peer minimum `170200`, Mainnet peer minimum `170210`, and Draft ZIP 248's V7 group ID `0x8787a320`. Public Mainnet activation is separately marked unpublished. Neither the peer metadata nor the draft availability of V5, V6 and V7 changes transaction acceptance.

The experimental V7 envelope, transparent and shielded projections do not use this metadata to authorize transactions. [Transaction digests](qualification.md#experimental-v7-transaction-digests) consume the original branch word and can check it against an independently supplied epoch. That comparison does not select a deployment, apply the registry, authenticate spent coins or admit a transaction. The accounting and Sapling balance components remain separate from complete NU8 acceptance.

| Registry | Selected draft source |
|---|---|
| V7 bundle pair | ZIP 248:358–396 registers `(0,0)` through `(6,0)`; ZIP 280:73–87 selects exactly those seven. Fees `(5,0)` and NSM removal `(6,0)` carry value deltas only; Coinbase `(1,0)` carries no authorization bundle. |
| Sighash variant | ZIP 280:89–92 selects variant `0` for Transparent, Sapling, Orchard and Ironwood. The separately proposed variant `1` is not selected. |
| Provisional pairs | ZIP 248:411–432 illustrates `(2,1)`, `(3,1)`, `(3,2)`, and `(4,1)` without assigning or activating them. The lockbox-disbursement bundle type remains unassigned. |
| Lockbox identifier | ZIP 248:2184–2206 assigns `0` to `DEFERRED_POOL` and `1` to `FDLDF_POOL`. The latter assignment does not activate a funding stream or permit a deposit absent an active stream. |

Enabling NU8 requires a separate inherited-rule audit, including NU7's era-keyed shielded-budget check. The cutoff deliberately does not choose V7 parsing, Sapling deposit restrictions, PQ verification, explicit fees, or new funding/balance rules.

## Funding and related proposals

ZIP 1018's `Updates` header identifies the six historical sources below. Its proposed amendments are not automatically incorporated into their Final/Active texts or covered by their existing claims. The consensus funding and accounting portions remain incomplete; governance and process are separate from validator execution.

| Catalog source ID and exact selected source | SHA-256 | Raw status / revision | Relationship and disposition |
|---|---|---|---|
| [`source:zip:zip-0207-rst`](../requirements/model.json), [`zip-0207.rst`](../atlas/source/zcash-zips-source/zips/zip-0207.rst) | `81eddb21b06aa8762c2031ffdfaace4d9880ac98ab044c280dedd41e30b8a20d` | [Revision 0: Canopy, Revision 1: NU6, Revision 2: NU7] Final | ZIP 1018 funding-stream amendment; historical consensus incomplete. |
| [`source:zip:zip-0209-rst`](../requirements/model.json), [`zip-0209.rst`](../atlas/source/zcash-zips-source/zips/zip-0209.rst) | `18447c7ee47f3c6f3283bbddde633ba639b7a5735eddcad85517015cc33e74e1` | Final | ZIP 1018 pool accounting amendment; consensus incomplete. Historical balance claims do not cover the proposed amendment. |
| [`source:zip:zip-0214-rst`](../requirements/model.json), [`zip-0214.rst`](../atlas/source/zcash-zips-source/zips/zip-0214.rst) | `a79637fc1a534a672d972a21c3758c3b1c37922e60de3dd897650e5af0428343` | [Revision 0: Canopy, Revision 1: NU6, Revision 2: NU6.1, Revision 3: NU7] Final | ZIP 1018 stream amendment; historical consensus incomplete; governance separate. |
| [`source:zip:zip-0237-md`](../requirements/model.json), [`zip-0237.md`](../atlas/source/zcash-zips-source/zips/zip-0237.md) | `fae0e26ebcc595d36b4f3bedc0636248eb068e7b27ba6b93ceb8b4f538f5143f` | Final | ZIP 1018 NSM accounting amendment; historical consensus incomplete. |
| [`source:zip:zip-1015-rst`](../requirements/model.json), [`zip-1015.rst`](../atlas/source/zcash-zips-source/zips/zip-1015.rst) | `e6d0958362e46932a4022ad6cbad21e6b8c86a50457997b0fa57f2d30073a062` | Active | ZIP 1018 funding/governance amendment; historical consensus incomplete, governance excluded. |
| [`source:zip:zip-1016-md`](../requirements/model.json), [`zip-1016.md`](../atlas/source/zcash-zips-source/zips/zip-1016.md) | `6e6b6b43829d8ab7539047a5100e73c05e5f303270a70f8404f1afa7af115a86` | Active | ZIP 1018 funding/governance amendment; historical consensus incomplete, governance excluded. |
| [`source:zip:zip-0223-md`](../requirements/model.json), [`zip-0223.md`](../atlas/source/zcash-zips-source/zips/zip-0223.md) | `dba10a9462dd8e240c02a20ac01896ee61eeae92ec3b7e49a51ca31377e54897` | Draft | Separate post-NU7 faster-block proposal, not listed by ZIP 280; deployment and funding schedule amendments unresolved. No NU8 applicability inferred. |
| [`source:zip:zip-0234-md`](../requirements/model.json), [`zip-0234.md`](../atlas/source/zcash-zips-source/zips/zip-0234.md) | `ba57f18846a49820ca1b8a3a7d60899af89a2e99b844e01b123bbcefb5e74f5e` | Draft | Not deployed by NU7 or listed by ZIP 280; proposal says deployment at or after ZIP 233, with height TBD. No NU8 applicability inferred. |
| [`source:zip:zip-1017-md`](../requirements/model.json), [`zip-1017.md`](../atlas/source/zcash-zips-source/zips/zip-1017.md) | `6513b8d17b7de50989457ab4647ef478084529786ec880a13f7ab0d7e102f50f` | Draft | Separate ZCG wind-down/funding proposal, not a ZIP 280 dependency; consensus/process unresolved and unimplemented. |
| [`source:zip:zip-1019-md`](../requirements/model.json), [`zip-1019.md`](../atlas/source/zcash-zips-source/zips/zip-1019.md) | `63235b6b47a512c317852cc4cacdf0557db53e442f4830c740504d9639421259` | Draft | Separate adoption-pool proposal discussing ZIPs 1017 and 1018, not a ZIP 280 dependency; consensus/process unresolved and unimplemented. |

## Gaps and source identity

* ZIP 280's selected-revision link to ZIP 219 resolves to the actual Draft [`zip-0219.md`](../atlas/source/zcash-zips-source/zips/zip-0219.md). The old revision's [Reserved `zip-0219.rst`](https://github.com/zcash/zips/blob/d8c8008515e3b2755072a2678f8bcabf3e4e84db/zips/zip-0219.rst) had SHA-256 `0f00c4166c0c58c1e4bade97964c3df23c3bb532d022da733557565249601333`; it is not the selected text. The separately published `draft-valargroup-sapling-disable-deposits.md` is absent from both exported revisions. Its website/search presence alone does not establish an immutable revision or identity with ZIP 219, so it is not silently imported or substituted. ZIP 219 itself says proposed for NU8 and identifies unresolved mining and funding-stream migration issues.
* ZIP 280 lists ZIPs 233 and 1018. ZIP 1018 requires the deployment ZIP to identify the removal mechanism per network, and requires ZIP 233 if active; ZIP 280 lists both but does not expressly make that selection. Treat the cross-document deployment detail as unresolved, not an inferred fallback. ZIP 233 also flags a possible issuance terminology conflict; ZIP 248 has a TBD lockbox-disbursement registry entry, and ZIP 2002 contains a TBD section. Draft status and these open items do not establish deployed behavior.
* The previous unnumbered [`draft-mcgee-future-dev-legal-defense-fund.md`](https://github.com/zcash/zips/blob/d8c8008515e3b2755072a2678f8bcabf3e4e84db/zips/draft-mcgee-future-dev-legal-defense-fund.md), SHA-256 `827e6706f8552cdc62e465c1163cbc5df753186b1b1fd717d79fff34f2f5403f`, is the prior unassigned funding proposal now numbered ZIP 1018; source ID changes from `source:zip:draft-mcgee-future-dev-legal-defense-fund-md` to `source:zip:zip-1018-md`. The former unassigned wind-down and ZAP drafts similarly correspond to ZIPs 1017 and 1019; do not retain stale filename-derived IDs. These are source identity mappings, not claims that all text stayed identical.
* The selected checklist documents and ZIP 1018's named amendments are present; no secondary source pin is required for them. References to proposals outside the selected tree are gaps, not evidence that the primary export contains them. Current source-grounded planning is not safe deployment by itself.

## Experimental V7 monetary scope

The reference is the source union at `fe4349d6a619e05226c261a9b2517c86a5fe18bf`.
The `[NU7 onward]` amendment labels in ZIP 2002:111–123 and ZIP 233:148–156
do not schedule V7. ZIP 233:205–208 explicitly excludes NU7; ZIP 2002:148–152
ties deployment to V7. ZIP 280:48–104 selects both for proposed NU8. Only
an explicitly configured post-NU7 research successor selects the accounting
component. An unpublished Mainnet height is not a configured omission. Neither
a branch word nor the encoded coinbase height selects a schedule.

| Quantity and stage | Pinned provision | Selected check |
|---|---|---|
| Map representation | ZIP 248:358–396, 498–563, 603–697, 759–815; ZIP 280:73–87 | Original full-width key, variant and span; absent means zero, signed wire zero forbidden. Check permissions and effect presence separately. |
| Fee, voluntary | ZIP 2002:82–123; ZIP 233:99–176 | Absolute value through `MAX_MONEY` in mathematical integers, including on `INT64_MIN`; sign by effecting coinbase identity. Removal counts index zero, not a physical output. |
| Local balance, public flows | ZIP 248:906–951, 1062–1072, 1138–1175, 1731–1757; ZIP 219:132–176 | Every map separately sums to zero without a prefix bound. Bound effects require typed shielded pairs, signed money, nonnegative Orchard and the Sapling policy. A transparent effect remains unresolved even for a balanced declaration. |
| Bundle directions | Protocol:14102–14105; ZIP 248:716–736, 920–950 | Each present Orchard or Ironwood bundle must enable spends or outputs, even at zero balance. Cross-address permission alone does not count. This bound check is separate from transaction-wide alternatives and from raw payload decoding. |
| Gross values | Protocol §§3.4, 7.1.2; ZIP 248:911–918,1194–1208; ZIP 256:69–120 | Preserve legacy checked stages. V7 requires exact map balance and source constraints on operands, directions, resolved inputs and outputs, fees and removals. Record physical turnover without an aggregate release/deposit cap. Ordered pool prefixes, settlement and issued supply remain bounded; no inference of private backing. |
| Ordinary fees, miner remainder | ZIP 248:829–862; ZIP 235:123–159; protocol:15295–15312 | Ordinary suffix only, gross amount in money range. Floor six tenths once over the batch, without bounding the intermediate product by `MAX_MONEY`. |
| Coinbase | ZIP 248:862–912, 2098–2206; ZIP 236:111–125; ZIP 233:158–176 | Exact height, subsidy and every ordered positive assigned deposit, sum at most subsidy. Signed `S − D − C`, even when negative; gross collection `F`. Bound available amount `S + M`; voluntary consumption belongs on the output side. Legacy claim retains the checked deferred schedule and exact miner entitlement. |
| Reserve | ZIP 237:162–228, 287–367; ZIP 235:114–159; ZIP 233:130–139 | Interpreted stored parent only, no second seed. Retain all checked signed stages and fee-only successor; add the nonnegative voluntary sum once and check final reserve. No independent cap on aggregate donations is inferred from a transaction rule. |
| Issuance | Protocol:7841–7990; ZIP 248:2184–2206 | Distinguish signed block changes from installed balances; see the modern decision below. Reserve is not issued. No combined history bound without budget and seed provenance. |

Lockbox 1 is assigned, not scheduled. Supplied maps are expectations for a
specific cut, not authenticated schedules. A separate lockbox never occupies
the existing deferred coordinate. ZIP 1018 does not automatically contribute
50,000 ZEC. The no-other-mechanism slice cannot establish that its scope is
exhaustive. The source deltas remain available for ZIP 2002:126–139 and ZIP
233:178–186; no authorization, signature digest or V7 transaction ID follows.

## Post-activation header decision (configured NU8 only)

Protocol §§5.4.1.11 and 7.7.1 govern the unframed generator input and the
solution relation. The opt-in modern route reuses the supported `(200,9)`
and `(48,5)` verifier and its variable-output BLAKE model. The acceptance
request carries the original full header and the validated parent's
parameters. Only the original 140 bytes through the nonce enter the
generator; canonical CompactSize framing and the payload are not generator
input. The full header remains the source of the SHA identity and target
predicate. Target, expected difficulty, median time, parent, commitment,
and chain-work checks are unchanged. Historical and modern Equihash
realization are separately scoped across activation.

## Modern monetary stages (configured NU8 only)

`decision:nu8-conformance-2026-12-21` selects ZIPs `a2273ec795575a5d2e509fedec37b771c610b598`
and Zebra v8.0.1 `ffb797028f9559fe330ee87f40d23068174cd834`. Neither replaces the
historical pin or the inherited framing cut. For V5, V6 and V7 in the configured
NU8 interval, let M be MAX_MONEY. All arithmetic below is exact before checking.

* Transaction: keep checked legacy inputs, outputs, fees and claim stages. Check
  signed shielded balances in [−M,M], directions, nonnegative money operands,
  exact V7 zero sum and appropriate fee/removal signs (ZIP 248:847–918,1194–1248).
  No map-order prefix constraint or separate V7 gross release/deposit cap.
  The sums are exact. V5/V6 retain their checked transparent sums. This
  distinction does not establish historical backing for a supplied inventory.
* Block: for **operational** agreement, start each of the five physical deltas
  at zero. Add each complete transaction's deposit minus release, coinbase first,
  checking [−M,M] after every addition. This is the negation of Zebra's
  transaction-balance fold (`zebra-chain/src/block.rs:297–374`,
  `value_balance.rs:624–640`, `amount.rs:558–560`), not a new ZIP rule or
  an extension of the historical deployment switch. Lockboxes are set separately.
  Gross ordinary fees and ZIP 233 removals start at zero and are nonnegative:
  bounding their sums bounds every prefix. For removals this follows from the
  nonnegative post-fee reserve and the bounded final reserve.
* Install once: require the parent and final physical and both lockbox balances
  in [0,M], and each issued sum in [0,M], excluding NSM (ZIP 256:69–120,
  ZIP 1018:116–141; Zebra `value_balance.rs:212–229,394–418`,
  `zebra-state/src/service/non_finalized_state/chain.rs:2664–2674` and
  `finalized_state/zebra_db/chain.rs:264–276`). No intermediate parent-plus-row
  bound. Reserve starts at the retained parent in [0,M]; subtract its additional
  subsidy, add the aggregate rounded contribution, then all voluntary removals,
  retaining the checked signed arithmetic and nonnegative money bounds. No reseed.
* Supplied discriminator: parent transparent M−104166683; block changes
  +104166685, −3. Signed prefixes fit; temporary M+2 is **not** installed.
  Final M−1 and reserve 19985 pass. In contrast a signed prefix M+1 or −M−1
  fails the selected operational stage even after cancellation. Neither
  arithmetic nor a backed local inventory demonstrates public reachability.

## Change impact

The [upstream comparison](https://github.com/zcash/zips/compare/d8c8008515e3b2755072a2678f8bcabf3e4e84db...fe4349d6a619e05226c261a9b2517c86a5fe18bf) identifies both immutable revisions. Digests below are abbreviated when both paths are identical.

| Old → new source | Changed or moved provision | Effect on current catalog |
|---|---|---|
| ZIP 143 `.rst`, `6258ae013b56` → `1bfd7ac32776`; ZIP 243 `.rst`, `ebec7b044ffe` → `22d3892e3fe7` | Test-vector examples now explicitly say randomized transactions need not be valid. All 16 referenced digest slices retain bytes, coordinates and enclosing applicability. | V3/V4 digest rules and signing operations unchanged. Neither the examples nor digest refinement establish admission or authorization. |
| ZIP 221 `.rst`, `e931c0961314` → `48daf75aec97` | “Tree Node specification” replaces the containing block's epoch with the covered blocks' epoch and explicitly selects the prior epoch for the header root at post-Heartwood activation. The unchanged historical metadata (`332–358` → `334–360`) and Heartwood sentinel (`595–596` → `597–598`) moved. | Record `discrepancy:zip221-activation-personalization`. Rebind the Canopy, NU5, NU6.2 and NU6.3 history-root provisions, NU5 transition operation and note-tree leaf binding. The selected execution already checks the retained prior root before installing the candidate epoch. No new proof or primitive premise. |
| ZIP 219 Reserved `.rst` → Draft `.md` | Replaced stub with a substantive Sapling proposal, not a byte-identical rename. | New `source:zip:zip-0219-md` only; no claim migrates from the stub. |
| ZIP 248 `.rst`, `db175d8e6d53` → `4d381fe5c007`; new ZIPs 273, 274, 280 and 333 | Draft V7 bundles, digests, lockbox entries and miner signaling; new deployment, PQ and wallet sources. | Future-only consensus gaps or wallet scope as above. The new unnumbered miner poll is a separate ecosystem service; the deferred-broadcast draft's sighash variant 1 is not selected by ZIP 280. |
| Unassigned wind-down, legal-defense and ZAP drafts → ZIPs 1017, 1018 and 1019 | Numbering changes the filename-derived IDs. The 1018 text now specifies later funding and NSM-removal amendments. | Only ZIP 1018 is listed in Draft 280; no historical coverage migrates. There were no incoming rule or provision references to the retired draft IDs. |
| ZIPs 32, 316, 320 and 374, same paths | Wallet key-subtree registration, unified addresses and RPC, address conversion, and partially created transaction interchange. ZIP 316 retains its revision-qualified status. | Wallet and interoperability scope only; no existing atomic validator provision changed. |

ZIPs 230 and 246 remain Withdrawn and are catalogued as superseded; ZIP 229 remains the selected V6 authority. The unchanged protocol §4.10 NU5 literal `0xF919A198` still conflicts with ZIP 252's `0xc2d6d0b4`; the discrepancy remains unresolved and the implemented branch word is unchanged. The protocol subtree and ZIP 229 are byte-identical to the prior snapshot, including the Orchard Action authorization sources. The independent Action expectation advances only its approved commit. Prior runtime evidence remains bound to its original source and contract.

## Refresh procedure

Resolve upstream main once with `git ls-remote https://github.com/zcash/zips refs/heads/main`. Fetch that full SHA into a separate local Git repository, then use that fixed object throughout. Obtain the upstream tags and sufficient ancestry to apply the selected Makefile's `git describe --tags --abbrev=6` and suffix cleanup; do not infer a compiled edition. For this snapshot, from the project root:

```sh
python3 -B tools/zip_source.py stage \
  --checkout "$zip_git" --commit fe4349d6a619e05226c261a9b2517c86a5fe18bf \
  --output "$staged_package" --acquired-on 2026-12-11 \
  --protocol-version v2026.9.1-194-gfe4349 \
  --rationale 'Current upstream main resolved to this immutable commit for the December ZIP/protocol source refresh and NU8 planning. The protocol subtree is unchanged; the version label is the build Git description, not a compiled edition.'
python3 -B tools/zip_source.py check "$staged_package"
```

`$staged_package` must not exist and must be outside the active source tree. Staging checks the commit and tracked export before publishing it. After verification, replace the export directory, lock, and manifest together in a maintenance worktree (including upstream deletions). Reconcile the catalog before running `tools/catalog.py check`, regenerate the coverage view, and review `tools/zpoon.py contract diff` before deliberately selecting any new contract. Ordinary source checks are offline and never advance the pin.
