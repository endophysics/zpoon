# Historical NU7 proof boundary

This is the current boundary for explicit historical NU7 opt-ins. The catalog
pins the immutable ZIP revision `d8c8008515e3b2755072a2678f8bcabf3e4e84db`;
its atomic source provisions are the canonical record in
[`requirements/model.json`](../requirements/model.json), not a second ledger.
They cover deployment (ZIP 259), spacing, difficulty, block budgets and
scheduled issuance (ZIP 218), V4 retirement and frozen Sprout value (ZIP 2003),
aggregate fee splitting (ZIP 235), NSM reserve, seed and payout (ZIP 237), and
funding revisions and direct P2PKH payment (ZIP 207r2/214r3/2008 plus the
protocol specification).

## Selection and legacy separation

`Zcash.Upgrades.Historical.eraAt_matches_source` is the source/executable era
selection equality. `Zcash.Upgrades.Historical.selectAt_nu7` selects NU7 only
for a valid activation with a valid `Nu7Parameters` object. The retained
`selectAt_nu7_unsupported` and the `noSource*atOrAfterNu7` theorems apply only
to a scheduled profile whose NU7 parameter object is absent. They do not
limit an opt-in profile and do not define a synthetic NU8.

The two required configured witness selectors are
`configured-regtest-nu7` and `configured-regtest-nu7-funding`. Their names do
not claim a public Regtest deployment: the former's selected address network
is Testnet, and neither selected profile authenticates public-chain ancestry.
The funding selector is a separate live-funding continuation, not evidence
that the primary prefix contains public funding history.

## Kernel-checked source/executable statements

The registered declarations are:

- `Zcash.Upgrades.Historical.eraAt_matches_source` and
  `Zcash.Upgrades.Historical.selectAt_nu7`;
- `Zcash.Header.Historical.nu7ActiveAt_matches_source`,
  `targetSpacingAt_refines_source`, `averagingWindowAt_refines_source`,
  `testnetMinimumDifficultyDelayAt_refines_source`,
  `expectedBits_matches_source`, and `retainHeaders_size_eq`;
- `Zcash.Upgrades.Historical.checkNu7ShieldedBudget_iff_source` and
  `validBranch_v5_v6_noJoinSplits`;
- `Zcash.Accounting.Historical.checkedNsmTransition_iff_source`,
  `sourceNsmChange_fee_conservation`, `sourceNsmChange_reserve_delta`,
  `sourceNsmChange_reserve_conservation`,
  `sourceNsmChange_additionalSubsidy_independent_of_currentFees`,
  `nsmAdditionalSubsidy_positive_of_checkedTrace`, and
  `nsmLogicalReserve_seed_handoff`;
- `Zcash.Chain.Historical.SourcePreparedStep.nsm_installation`,
  `stored_nsm_delta`, `logical_nsm_delta`, `nsm_conservation_delta`, and
  `nsm_conservation_combined_delta`;
- `Zcash.Chain.Historical.SourcePreparedStep.sprout_frozen_at_nu7`;
- `Zcash.Chain.Historical.SourceAcceptedHistory.monetary_sound` and
  `sourceScheduledSupplyBound`; and
- `Zcash.Chain.Historical.acceptedStep_nsm_recurrence`,
  `workerFinalize_rejection_nsm_nonmutation`, and
  `Zcash.Validation.Historical.acceptPrepared_success_funding`.

The accounting equality is over its validated parameter, amount, and signed
intermediate domains. It specifies one aggregate floor fee contribution, the
parent-reserve additional subsidy, and the child reserve; it neither clamps nor
accepts a caller-selected reserve. The ledger theorems use the source logical
parent reserve at activation. Zebra's stored `nsm_value_balance_before` is a
representation premise for the handoff, not a competing monetary rule.

For every `finalizePrepared` error the worker preserves its committed state,
including the stored reserve. Malformed receipt vectors keep the pending
certificate; all other finalization rejections clear it. The reserve theorem
projects the two whole-state lemmas, independent of the certificate's contents.

The ordinary integrity gate binds the registered specification owners to
`Zcash.Spec` and checks their transitive elaborated import routes against
executable and runtime layers. The compiled audit reports source definition
bodies and actual type/value/proof-term dependencies for selected roots; it
is not a second independence policy. The required `acceptPrepared` alias
control exercises the same gate, not merely a compiled name search. See the
[review handoff](nu7-review-handoff.md) for the audit and control receipts.

Funding stream ranges, recipient period/index selection, exact occurrences,
and direct P2PKH outputs are source specifications with native decoding and
script-projection premises. No theorem claims a public recipient profile
version, public parameter profile, or public chain prefix.

For an early configured Testnet activating at H102, a supplied 25-second
history at `0x03040000` distinguishes the published threshold from pinned
Zebra's `0x0303e946`. Both give `0x0303ebaa` at H103. The source keeps the
published threshold; no early configured native agreement is claimed. Both
required histories activate at H480, outside this discrepancy.

## Trusted roles and witness matrix

| Layer | What is established | Remaining premise |
|---|---|---|
| Lean source relations and declarations above | Atomic source arithmetic, policy, header, budget, and ledger properties | Lean kernel and the explicitly audited axioms |
| Checked Lean executors | Refinement/equality where a registered declaration says so | Parsed values and projections faithfully represent the block |
| Pinned Zebra and native observer | Branch/crypto dispatch, header/policy observations, direct payment and checked amount behavior | Pinned source, native parsing, cryptography, trees, history, and adapter bindings |
| Primary configured lane | Activation, reserve/reissuance/halving, context capacity, inherited pools/history reset, repair and cold replay | Supplied genesis-derived prefix and full retained context |
| Funding configured lane | Funding payment, recipient rotation and exclusive obligation end, plus repair and cold replay | Separate supplied prefix; no public ancestry |
| Public/extreme parameter tests | Actual parameters, supplied reserve/funding observations, and integer crossovers | Not a history or public-profile proof |

The byte-identical primary prefix has zero Sprout value by H479. A separate
completion component supplies a nonzero inherited Sprout balance and checks
that it is still issued after the NU7 reset. It does not claim raw ancestry.

The required families are recorded against the two selectors in the catalog.
Paired supplied-context vectors check the public and configured coefficients
at a reserve of $10^{10}$ and exercise aggregate fees 0–19 with nearby
rejected claims. The adversarial gate compiles exact source countermodels
for fee partition rounding, the wrong positive coefficient and public/configured
coefficient mix-up, current-fee reissuance, and reserve identity. Missing a NU7
family, native witness, state comparison, source countermodel, or null-scope
evidence fails closed.

## Scope exclusions and reselection

ZIP 201 P2P behavior and ZIPs 233 and 234 are outside this deployed consensus
boundary. ZIP 223 and every future upgrade are likewise outside it; no
synthetic NU8 transition is present. Wallet/recovery behavior is outside it as
well. There is no unresolved source-versus-native monetary rule in the
activation seed handoff; the remaining public-seed and public-prefix questions
are explicit premises, not silently discharged claims.

When the Lean upgrade identity source changes, run
`python3 tools/zpoon.py config generate --refresh-upgrades`. The expected
reselection is the canonical source inventory/closure, atomic-provision
mapping, rule-claim links, and selector requirements; regenerate
`current-contract.json` and `consensus-coverage.md` through the canonical CLI.
Do not hand-edit either derived file or treat reselection as a new qualification
observation.
