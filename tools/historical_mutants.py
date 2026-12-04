"""Exact declaration-scoped changes to historical validation, never to expectations."""
from __future__ import annotations

from dataclasses import dataclass

from historical_mutation import Edit
from nullifier_cases import CANOPY_CROSS_POOL


@dataclass(frozen=True)
class ProofRejection:
    claim: str
    location: str
    diagnostic: str
    evidence: tuple[str, ...] = ()


@dataclass(frozen=True)
class Operator:
    name: str
    domain: str
    experiment: str
    probe: str
    witness: str
    edits: tuple[Edit, ...]
    proof: str | None = None
    height: int | None = None
    wrong: object = None
    proof_rejection: ProofRejection | None = None
    proof_only: bool = False
    source_obligation: str | None = None
    baseline: object = None
    obligation: str | None = None

    @property
    def required_outcome(self) -> str:
        return "proof-kill" if self.proof_only else "behavioral-kill"


EXEC = "Zcash/Validation/Historical/Exec.lean"
STATE_SPEC = "Zcash/Validation/Historical/StateInvariantSpec.lean"
STATE_PROOFS = "Zcash/Validation/Historical/StateInvariant.lean"
REWARD = "Zcash/Accounting/Historical.lean"
AMOUNTS = "Zcash/Accounting/Historical/Exec.lean"
REWARD_SPEC = "Zcash/Accounting/Historical/Spec.lean"
UPGRADE = "Zcash/Upgrades/Historical.lean"
PROFILE = "Zcash/Network/Historical.lean"
UTXO = "Zcash/Pools/Transparent/Historical/Exec.lean"
TRANSACTION = "Zcash/Transaction/Historical.lean"
SPEC = "Zcash/Validation/Historical/Spec.lean"
PREPARE = "def prepareBlock ("
ACCEPT = "def acceptPrepared ("
ORDINARY = "def applyOrdinary ("
COINBASE = "def coinbaseOutputValue ("
CLAIM = "def coinbaseClaim ("
MATCH = "def fundingSatisfied ("
ORDINARY_GUARD = (
    "  require (blockPoolPrefixInRange state.profile height transparentDelta sproutDelta saplingDelta\n"
    "    orchardDelta ironwoodDelta) .amount\n"
)
POOL_SCOPE = ("  !checkedChainPoolsAt profile height ||\n"
              "    signedPoolAmounts profile.consensus transparent sprout sapling orchard ironwood\n")
_LEGACY_VERSION_GUARD = (
    "  | .legacy => !overwintered && 0 < version && version < 2147483648 && group = 0 && expiry = 0\n"
)
_LEGACY_VERSION_CAP = (
    "  | .legacy => !overwintered && (version = 1 || version = 2) && group = 0 && expiry = 0\n"
)
_LEGACY_SOURCE_GUARD = "        (0 < transaction.version ∧ transaction.version < 2147483648) ∧\n"
_LEGACY_SOURCE_CAP = "        (transaction.version = 1 ∨ transaction.version = 2) ∧\n"



def signed_operators() -> tuple[Operator, ...]:
    sapling = "  let sapling ← checkedSignedSub consensus transparent coinbase.saplingBalance\n"
    orchard = "  let orchard ← checkedSignedSub consensus sapling (Zcash.Pools.Orchard.Historical.balance coinbase.orchard)\n"
    return tuple(Operator(f"coinbase-{pool}-{action}", "monetary", "implementation-only", "policy", f"{pool}Only",
                          (Edit(AMOUNTS, COINBASE, before, after),), height=280, wrong=550_000_000 - loss)
                 for pool, before, action, after, loss in (
                     ("sapling", sapling, "omit", "  let sapling := transparent\n", 17),
                     ("sapling", sapling, "reverse", sapling.replace("checkedSignedSub", "checkedSignedAdd"), 34),
                     ("orchard", orchard, "omit", "  let orchard := sapling\n", 19),
                     ("orchard", orchard, "reverse", orchard.replace("checkedSignedSub", "checkedSignedAdd"), 38)))


SIGNED = signed_operators()
CLAIMS = (
    Operator("nu6-underclaim-allowed", "monetary", "implementation-only", "policy", "underclaim", (
        Edit(REWARD, CLAIM, "coinbaseValue + deferredNetChange rules consensus height totalSubsidy =\n",
             "coinbaseValue + deferredNetChange rules consensus height totalSubsidy ≤\n"),), height=280, wrong=True),
    Operator("pre-nu6-exact-claim", "monetary", "implementation-only", "policy", "underclaim", (
        Edit(REWARD, CLAIM, "else coinbaseValue ≤ totalSubsidy + minerFees",
             "else coinbaseValue = totalSubsidy + minerFees"),), height=279, wrong=False),
    Operator("coinbase-use-precomputed-claim", "monetary", "oracle-expectation", "policy", "signedNegative", (
        Edit("Zcash/Runtime/Historical/PolicyObserver.lean", "private def claim (",
             "  let derived := if inputInRange then coinbaseOutputValue consensus coinbase else none\n",
             "  let derived := if inputInRange then some (subsidy - deferred + fees) else none\n"),),
        height=280, wrong=550_000_000),
)


POOL = (
    Operator("pool-drop-ordinary-prefix", "monetary", "implementation-only", "pool", "overshoot-then-cancel", (
        Edit(EXEC, ORDINARY, ORDINARY_GUARD, ""),), wrong=True),
    Operator("pool-prefix-final-only", "monetary", "implementation-only", "pool", "overshoot-then-cancel", (
        Edit(EXEC, ORDINARY, ORDINARY_GUARD, ""),
        Edit(EXEC, "def applyOrdinaries (", "  | fold, [] => .ok fold\n", """  | fold, [] => do
      require (blockPoolPrefixInRange state.profile height fold.transparentValueDelta fold.sproutValueDelta
        fold.saplingValueDelta fold.orchardValueDelta fold.ironwoodValueDelta) .amount
      pure fold
""")), wrong=True),
    Operator("pool-check-addition-before-spend", "monetary", "implementation-only", "pool",
             "balanced-transaction-staging", (
        Edit(EXEC, ORDINARY, "  let transparentDelta := fold.transparentValueDelta + (added - transparentInputs)\n",
             """  require (!checkedChainPoolsAt state.profile height ||
    (checkedSignedAdd state.profile.consensus fold.transparentValueDelta added).isSome) .amount
  let transparentDelta := fold.transparentValueDelta + (added - transparentInputs)
"""),), wrong=False),
    Operator("pool-strict-signed-upper-bound", "monetary", "implementation-only", "pool", "transparent-min", (
        Edit(AMOUNTS, "def signedMoneyRange (", "  -consensus.subsidy.maxMoney ≤ value && value ≤ consensus.subsidy.maxMoney\n",
             "  -consensus.subsidy.maxMoney ≤ value && value < consensus.subsidy.maxMoney\n"),), wrong=False),
    *tuple(Operator(f"pool-skip-{pool}", "monetary", "implementation-only", "pool", f"{pool}-above-max", (
        Edit(EXEC, "def blockPoolPrefixInRange (", POOL_SCOPE,
             POOL_SCOPE.replace(pool, "0", 1)),), wrong=True)
           for pool in ("transparent", "sprout", "sapling", "orchard")),
    Operator("pool-skip-installed-total", "monetary", "implementation-only", "pool", "installed-total-bound", (
        Edit(EXEC, ACCEPT, """      moneyRange before.profile.consensus nextSaplingBalance &&
      nextTransparentBalance + nextSproutBalance + nextSaplingBalance + nextOrchardBalance +
        nextIronwoodBalance + nextDeferredBalance ≤ before.profile.consensus.subsidy.maxMoney)) .amount
""", "      moneyRange before.profile.consensus nextSaplingBalance)) .amount\n"),), wrong=True),
    Operator("pool-check-total-before-deferred", "monetary", "implementation-only", "pool", "installed-total-bound", (
        Edit(EXEC, ACCEPT, "nextIronwoodBalance + nextDeferredBalance ≤ before.profile.consensus.subsidy.maxMoney",
             "nextIronwoodBalance ≤ before.profile.consensus.subsidy.maxMoney"),), wrong=True),
    Operator("pool-skip-installed-transparent", "monetary", "implementation-only", "pool", "installed-negative-transparent", (
        Edit(EXEC, ACCEPT, "    (moneyRange before.profile.consensus nextTransparentBalance &&\n"
             "      moneyRange before.profile.consensus nextSproutBalance &&\n",
             "    (moneyRange before.profile.consensus nextSproutBalance &&\n"),), wrong=True),
    Operator("pool-activate-guard-late", "monetary", "implementation-only", "pool", "canopy-guard-active", (
        Edit(UPGRADE, "def checkedChainPoolsAt (", "  profile.zebraCompatible && activeAt profile.consensus.activations.canopy height\n",
             "  profile.zebraCompatible && activeAt profile.consensus.activations.nu5 height\n"),), wrong=False),
    Operator("pool-ignore-validated-zcashd-scope", "monetary", "implementation-only", "pool", "zcashd-only-prefix-unchanged", (
        Edit(UPGRADE, "def checkedChainPoolsAt (", "  profile.zebraCompatible && activeAt profile.consensus.activations.canopy height\n",
             "  activeAt profile.consensus.activations.canopy height\n"),), wrong=False),
    Operator("pool-prefix-implementation-only-with-proof", "monetary", "implementation-only", "pool",
             "overshoot-then-cancel", (
        Edit(EXEC, "def blockPoolPrefixInRange (", POOL_SCOPE, POOL_SCOPE.rstrip("\n") + " || true\n"),),
        proof="Zcash.Validation.Historical.StateInvariant", wrong=True,
        proof_rejection=ProofRejection("blockPoolPrefixInRange_source",
                                       "Zcash/Validation/Historical/StateInvariant.lean:355:", "Type mismatch")),
    Operator("pool-prefix-always-in-range", "monetary", "coupled-source-execution", "pool", "overshoot-then-cancel", (
        Edit(EXEC, "def blockPoolPrefixInRange (", POOL_SCOPE, POOL_SCOPE.rstrip("\n") + " || true\n"),
        Edit(STATE_SPEC, "def SourceBlockPoolPrefix (", """  SourceZebraPoolScope profile height →
    SourceSignedPoolAmounts profile.consensus (-fold.transparentValueDelta) (-fold.sproutValueDelta)
      (-fold.saplingValueDelta) (-fold.orchardValueDelta) (-fold.ironwoodValueDelta)
""", "  SourceZebraPoolScope profile height → True\n"),
        Edit(STATE_PROOFS, "private theorem blockPoolPrefixInRange_source (", """  intro scope
  have enabled := (checkedChainPoolsAt_source profile height).mpr scope
  apply (sourceSignedPoolAmounts_neg_iff _ _ _ _ _ _).mpr
  apply (signedPoolAmounts_source _ _ _ _ _ _).mp
  simpa [blockPoolPrefixInRange, enabled] using accepted
""", "  intro _\n  trivial\n"),), proof="Zcash.Validation.Historical.StateInvariant", wrong=True),
)


def _neutral(name: str, domain: str, case: str, wrong: dict, *edits: Edit,
             experiment: str = "implementation-only", proof: str | None = None) -> Operator:
    return Operator(name, domain, experiment, "neutral", case, edits, proof=proof, wrong=wrong)


_PAYMENTS = "        { streamId := obligation.streamId, recipient, value := obligation.value } :: payments\n"
_COLLAPSED_PAYMENTS = (
    "        if payments.any (fun prior => prior.recipient == recipient && prior.value == obligation.value) then payments\n"
    "        else { streamId := obligation.streamId, recipient, value := obligation.value } :: payments\n"
)
_FUNDING_PERIOD = "  | _ => stream.recipients[fundingPeriodIndex consensus stream height]?\n"
_STREAM_RANGE = "  stream.startHeight ≤ height && height < stream.endHeight\n"
_MATURE_CHECK = "utxo.originHeight + consensus.subsidy.coinbaseMaturity > height then"
_MATURE_SPEC = "utxo.originHeight + consensus.subsidy.coinbaseMaturity ≤ height\n"
_SPEND = "def spendInputs ("
_SPEND_RESOLUTION = (
    "  let (spent, previous, transparentInputs, spentCoinbase) ← spendInputs state.profile.consensus height transaction fold.utxos transaction.inputs\n"
)
_POSITION = "addOutputs transaction height coinbase (index + 1) next (added + output.value) outputs"
_OK_UTXO = {"stage": "state-preparation", "outcome": "accept"}
_OK_FUNDING = {"stage": "funding-payments", "outcome": "accepted"}
_OK_RECEIPT = {"stage": "receipt-validation", "outcome": "accept"}
_COINBASE_CONSUME = "  fun obligations => (remove obligations).getD obligations\n"

_FEES = "  let fees := fold.fees + (valueIn - valueOut)\n"
_DEFERRED = "  let nextDeferredBalance := before.deferredValueBalance + prepared.deferredNetChange\n"
MONEY = (
    *tuple(_neutral(f"fees-{name}", "monetary", "monetary-fees-positive-own-fees-and-multiple-transactions",
                   {"stage": "ordinary-fee-fold", "outcome": "accepted", "feeTotal": fee},
                   Edit(EXEC, ORDINARY, _FEES, f"  let fees := {formula}\n"))
           for name, formula, fee in (("omit", "fold.fees", 0), ("double", "fold.fees + 2 * (valueIn - valueOut)", 22))),
    _neutral("pool-reverse-sapling-chain-sign", "monetary", "monetary-ordinary-fold-transaction-and-chain-signs-multipool",
             {"stage": "ordinary-fee-fold", "outcome": "accepted", "feeTotal": 8, "saplingDelta": 3},
             Edit(EXEC, ORDINARY, "  let saplingDelta := fold.saplingValueDelta - transaction.saplingBalance\n",
                  "  let saplingDelta := fold.saplingValueDelta + transaction.saplingBalance\n")),
    *tuple(_neutral(f"deferred-{name}", "funding", "funding-deferred-recurrence-expiry-zero-tail",
                   {"stage": "deferred-recurrence", "outcome": "accepted", "balances": balances},
                   Edit(EXEC, ACCEPT, _DEFERRED, f"  let nextDeferredBalance := {formula}\n"))
           for name, formula, balances in (
               ("omit", "before.deferredValueBalance", [7, 7, 7]),
               ("double", "before.deferredValueBalance + 2 * prepared.deferredNetChange", [31, 55, 55]),
               ("credit-per-transaction", "before.deferredValueBalance + prepared.deferredNetChange * prepared.block.transactions.length",
                [43, 55, 55]),
               ("reset-at-expiry", "if prepared.deferredNetChange = 0 then 0 else before.deferredValueBalance + prepared.deferredNetChange",
                [19, 31, 0]),
           )),
)

NU7 = (
    Operator(
        "nu7-current-fee-reissuance", "monetary", "implementation-only", "nu7",
        "nu7-current-fee-reissuance",
        (Edit(
            AMOUNTS,
            "def checkedNsmAccounting (",
            "          checkedNsmResult consensus scheduled fees parentReserve\n",
            "          checkedNsmResult consensus scheduled fees (parentReserve + nsmFeeContribution fees)\n",
        ),),
        wrong={"stage": "nsm-parent-reserve", "outcome": "accepted",
               "additionalIndependentOfCurrentFees": False},
        baseline={"stage": "nsm-parent-reserve", "outcome": "accepted",
                  "additionalIndependentOfCurrentFees": True},
        obligation="rule:accounting:nu7-parent-reserve-reissuance",
    ),
    Operator(
        "nu7-gross-fee-coinbase", "monetary", "implementation-only", "nu7",
        "nu7-gross-fee-coinbase",
        (Edit(
            AMOUNTS,
            "def checkedCoinbaseClaimAndDelta (",
            "    claim := coinbaseClaim rules consensus height totalSubsidy coinbaseValue nsm.minerFees\n",
            "    claim := coinbaseClaim rules consensus height totalSubsidy coinbaseValue fees\n",
        ),),
        wrong={"stage": "nu7-coinbase-entitlement", "outcome": "rejected", "minerFeeEntitled": False},
        baseline={"stage": "nu7-coinbase-entitlement", "outcome": "accepted", "minerFeeEntitled": True},
        obligation="rule:accounting:nu7-coinbase-miner-fee-entitlement",
    ),
    Operator(
        "nu7-seed-double-credit", "monetary", "implementation-only", "nu7",
        "nu7-seed-double-credit",
        (Edit(
            AMOUNTS,
            "def nsmLogicalParentReserve (",
            "      if height = activation then parameters.initialNsmValueBalance else storedParentReserve\n",
            "      if height = activation then\n"
            "        parameters.initialNsmValueBalance + parameters.initialNsmValueBalance\n"
            "      else storedParentReserve\n",
        ),),
        wrong={"stage": "nsm-seed-interpretation", "outcome": "accepted", "seedInstalledExactlyOnce": False},
        baseline={"stage": "nsm-seed-interpretation", "outcome": "accepted", "seedInstalledExactlyOnce": True},
        obligation="rule:accounting:nu7-seed-storage-interpretation",
    ),
    Operator(
        "nu7-header-old-window", "header", "implementation-only", "nu7",
        "nu7-header-window-selection",
        (Edit(
            "Zcash/Header/Historical/Exec.lean",
            "def expectedBitsAt (",
            "  let window := averagingWindowAt consensus height\n",
            "  let window := consensus.pow.averagingWindow\n",
        ),),
        wrong={"stage": "header-difficulty", "outcome": "accepted", "usesNu7Window": False},
        baseline={"stage": "header-difficulty", "outcome": "accepted", "usesNu7Window": True},
        obligation="rule:header:nu7-candidate-window-selection",
    ),
    Operator(
        "nu7-shared-shielded-budget-bypass", "transaction", "coupled-source-execution", "nu7",
        "nu7-shared-shielded-budget",
        (
            Edit(
                "Zcash/Upgrades/HistoricalShieldedLimits.lean",
                "def SourceNu7ShieldedBudget (",
                "        counts.joinSplits = 0 ∧ counts.sharedActions ≤ 330\n",
                "        counts.joinSplits = 0 ∧ True\n",
            ),
            Edit(
                "Zcash/Upgrades/HistoricalShieldedLimits.lean",
                "def checkNu7ShieldedBudget (",
                "      decide (counts.joinSplits = 0) && decide (counts.sharedActions ≤ 330)\n",
                "      decide (counts.joinSplits = 0) && true\n",
            ),
            # Without the shared bound, these same per-pool conclusions follow
            # from the still-required individual checks, not from redundancy.
            Edit(
                "Zcash/Upgrades/HistoricalShieldedLimits.lean",
                "theorem sourceNu7ShieldedBudget_global_implies_orchardBound (",
                "  nu7SharedBudget_implies_orchardBound _ accepted.2.2.2.2\n",
                "  accepted.1\n",
            ),
            Edit(
                "Zcash/Upgrades/HistoricalShieldedLimits.lean",
                "theorem sourceNu7ShieldedBudget_global_implies_ironwoodBound (",
                "  nu7SharedBudget_implies_ironwoodBound _ accepted.2.2.2.2\n",
                "  accepted.2.1\n",
            ),
        ),
        wrong={"stage": "shielded-budget", "outcome": "accepted", "accepted": True},
        baseline={"stage": "shielded-budget", "outcome": "rejected", "accepted": False},
        obligation="rule:transactions:nu7-shared-shielded-budget",
    ),
    Operator(
        "nu7-history-reset-omitted", "history", "implementation-only", "nu7",
        "nu7-history-reset-selection",
        (Edit(
            UPGRADE,
            "def historyResets (",
            "    (consensus.nu7.isSome && consensus.activations.nu7 = some height)\n",
            "    false\n",
        ),),
        wrong={"stage": "history-reset", "outcome": "accepted", "resetsAtNu7": False},
        baseline={"stage": "history-reset", "outcome": "accepted", "resetsAtNu7": True},
        obligation="rule:history:nu7-reset-selection",
    ),
    Operator(
        "nu7-sprout-balance-erasure", "monetary", "implementation-only", "nu7", "nu7-inherited-sprout",
        (Edit(EXEC, ACCEPT, "      valueBalance := nextSproutBalance\n",
              "      valueBalance := if prepared.era = .nu7 then 0 else nextSproutBalance\n"),),
        wrong={"stage": "installed-pools", "outcome": "accepted", "sprout": 0, "issued": 0},
        baseline={"stage": "installed-pools", "outcome": "accepted", "sprout": 202, "issued": 202},
        obligation="rule:transaction:nu7-v4-retirement-and-budgets",
    ),
)


_PREVIOUS_RECIPIENT = "a9140c0bcca02f3cba01a5d7423ac3903d40586399eb87"
_ROTATED_RECIPIENT = "a91471e1df05024288a00802de81e08c437859586c8787"


def _direct(stream: int, value: int, script: str) -> dict:
    return {"streamId": stream, "value": value, "recipient": {"kind": "transparent", "scriptPubKey": script}}


_SHARE_ASSIGNMENT = "    { streamId := stream.id, recipient, value := fundingShare totalSubsidy stream }\n"
_ROUNDED_TOGETHER = """    let grouped := consensus.subsidy.fundingStreams.toList.filter fun item =>
      item.denominator == stream.denominator && fundingStreamActive item height
    let rate := grouped.foldl (init := (0 : Int)) (fun total item => total + Int.ofNat item.numerator)
    let sumFloors := (grouped.map (fundingShare totalSubsidy)).sum
    let residual : Int := if (grouped.head?.map (·.id)) == some stream.id then
      (totalSubsidy * rate) / stream.denominator - sumFloors else 0
    { streamId := stream.id, recipient, value := fundingShare totalSubsidy stream + residual }
"""
_CHECK_FUNDING = (
    "  require (fundingSatisfied prepared.effective.rewards before.profile.consensus height prepared.totalSubsidy\n"
    "    coinbase completion.recovered) .funding\n"
)
_FEE_INCLUSIVE_FUNDING = _CHECK_FUNDING.replace("height prepared.totalSubsidy",
    "height (prepared.totalSubsidy + prepared.feeTotal)")


FUNDING = (
    _neutral("funding-reuse-matched-output", "funding", "funding-multiset-reduced-exhaustive-1-identical-outputs",
             _OK_FUNDING, Edit(AMOUNTS, "def consumeCoinbaseOutputMatch (", _COINBASE_CONSUME,
                "  fun obligations => obligations.filter (fun obligation => !predicate obligation)\n")),
    _neutral("funding-collapse-identical-requirements", "funding", "funding-multiset-reduced-exhaustive-1-identical-outputs",
             _OK_FUNDING, Edit(REWARD, "def activeFundingPayments (", _PAYMENTS, _COLLAPSED_PAYMENTS),
             Edit(REWARD_SPEC, "def sourceActiveFundingPayments (", _PAYMENTS, _COLLAPSED_PAYMENTS),
             experiment="coupled-source-execution", proof="Zcash.Validation.Historical.CompletionProofs"),
    _neutral("funding-reject-permitted-duplicate-output", "funding", "funding-multiset-reduced-exhaustive-3-identical-outputs",
             {"stage": "funding-payments", "outcome": "rejected"},
             Edit(AMOUNTS, MATCH, "  afterTransparent.isEmpty\n", "  afterTransparent.isEmpty && noDuplicates coinbase.outputs\n")),
    _neutral("funding-treat-deferred-as-direct", "funding", "funding-deferred-is-typed-non-payment",
             {"stage": "funding-payments", "outcome": "rejected"},
             Edit(REWARD, "def activeFundingPayments (", "    | .deferred => payments\n",
                  "    | .deferred => ⟨obligation.streamId, ⟨.transparent, \"\", ByteArray.empty⟩, obligation.value⟩ :: payments\n")),
    _neutral("funding-use-pre-halving-subsidy", "funding", "funding-halving-subsidy-basis",
             {"stage": "funding-subsidy-basis", "outcome": "accepted", "shares": [
                 {"height": 281, "streamId": 2, "value": 50_000_000}, {"height": 281, "streamId": 3, "value": 75_000_000},
                 {"height": 282, "streamId": 2, "value": 50_000_000}, {"height": 282, "streamId": 3, "value": 75_000_000}]},
             Edit(REWARD, "def activeFundingObligation (", _SHARE_ASSIGNMENT,
                  _SHARE_ASSIGNMENT.replace("fundingShare totalSubsidy",
                      "fundingShare (blockSubsidy rules.emission consensus.subsidy (height - 1))"))),
    _neutral("funding-late-activation", "funding", "funding-half-open-start",
             {"stage": "funding-selection", "outcome": "accepted", "obligations": []},
             Edit(PROFILE, "def fundingStreamActive (", _STREAM_RANGE, _STREAM_RANGE.replace("≤ height", "< height"))),
    _neutral("funding-inclusive-expiry", "funding", "funding-half-open-expiry",
             {"stage": "funding-selection", "outcome": "accepted", "deferredContribution": 37_500_000},
             Edit(PROFILE, "def fundingStreamActive (", _STREAM_RANGE, _STREAM_RANGE.replace("height < stream.endHeight", "height ≤ stream.endHeight"))),
    _neutral("funding-nudge-recipient-period", "funding", "funding-recipient-before-actual-rotation",
             {"stage": "funding-selection", "outcome": "accepted", "directPayments": [_direct(2, 25_000_000, _ROTATED_RECIPIENT)]},
             Edit(PROFILE, "def fundingRecipientAt (", _FUNDING_PERIOD,
                  _FUNDING_PERIOD.replace("stream height", "stream (height + 1)"))),
    _neutral("funding-retain-rotated-recipient", "funding", "funding-recipient-at-actual-rotation",
             {"stage": "funding-selection", "outcome": "accepted", "directPayments": [_direct(2, 25_000_000, _PREVIOUS_RECIPIENT)]},
             Edit(PROFILE, "def fundingRecipientAt (", _FUNDING_PERIOD, "  | _ => stream.recipients[0]?\n")),
    _neutral("funding-decrement-direct-rate", "funding", "funding-round-each-stream-not-aggregate",
             {"stage": "funding-selection", "outcome": "accepted", "directPayments": [_direct(10, 7, "aa"), _direct(11, 12, "bb")]},
             Edit(REWARD, "def fundingShare (", "  (totalSubsidy * stream.numerator) / stream.denominator\n",
                  "  (totalSubsidy * (if stream.id = 10 then stream.numerator - 1 else stream.numerator)) / stream.denominator\n")),
    _neutral("funding-round-aggregate-before-splitting", "funding", "funding-round-each-stream-not-aggregate",
             {"stage": "funding-selection", "outcome": "accepted", "directPayments": [_direct(10, 9, "aa"), _direct(11, 12, "bb")]},
             Edit(REWARD, "def activeFundingObligation (", _SHARE_ASSIGNMENT, _ROUNDED_TOGETHER)),
    Operator("funding-include-fees-in-basis", "funding", "implementation-only", "pool",
             "funding-basis-excludes-positive-fees", (
        Edit(EXEC, ACCEPT, _CHECK_FUNDING, _FEE_INCLUSIVE_FUNDING),), wrong=False),
)

_LOCKBOX_DEBIT = "      let next ← checkedSignedSub consensus total disbursement.value\n"
_CHECKED_DELTA_ADD = "  let _ ← checkedSignedAdd consensus coinbaseValue deferredNetChange\n"
_LOCKBOX_SCHEDULE = (
    "  if consensus.activations.nu6_1 = some height then consensus.subsidy.lockboxDisbursements.toList else []\n"
)
_OUTPUT_OBLIGATIONS = (
    "  (activeFundingPayments rules consensus height totalSubsidy).map .funding ++\n"
    "    (if rules.exactCoinbase then (scheduledLockboxDisbursements consensus height).map .lockbox else [])\n"
)
_SOURCE_OUTPUT_OBLIGATIONS = (
    "  (sourceActiveFundingPayments consensus height totalSubsidy).map .funding ++\n"
    "    (if sourceActiveAt consensus.activations.nu6 height then\n"
    "      (sourceScheduledLockboxDisbursements consensus height).map .lockbox else [])\n"
)
_ORCHARD_RESTRICTION_START = "  activeAt consensus.orchardRestrictionStart height &&\n"
_ORCHARD_LENGTH = "  require (!selected.orchardCanonicalProofs || canonicalProofLengthValid transaction.orchard) .orchardProofLength\n"
_TX_CHECKS = "def transactionChecks ("
_ORCHARD_RESTRICTION = "  require (!selected.orchardForbidden || actionCount transaction.orchard = 0) .orchardRestricted\n"

NU61 = (
    _neutral("nu61-lockbox-debit-sign", "monetary", "monetary-nu61-checked-net-deferred-order",
             {"stage": "coinbase-claim", "outcome": "constructor-rejected"},
             Edit(AMOUNTS, "def checkedSubtractLockboxDisbursements (", _LOCKBOX_DEBIT,
                  "      let next ← checkedSignedAdd consensus total disbursement.value\n")),
    _neutral("nu61-lockbox-debit-omit", "monetary", "monetary-nu61-checked-net-deferred-order",
             {"stage": "coinbase-claim", "outcome": "constructor-rejected"},
             Edit(AMOUNTS, "def checkedSubtractLockboxDisbursements (", _LOCKBOX_DEBIT,
                  "      let next := total\n")),
    _neutral("nu61-lockbox-debit-double", "monetary", "monetary-nu61-checked-net-deferred-order",
             {"stage": "coinbase-claim", "outcome": "accepted", "deferredNetChange": -3},
             Edit(AMOUNTS, "def checkedSubtractLockboxDisbursements (", _LOCKBOX_DEBIT,
                  "      let next ← checkedSignedSub consensus (total - disbursement.value) disbursement.value\n")),
    _neutral("nu61-checked-claim-order", "monetary", "monetary-nu61-checked-net-deferred-order",
             {"stage": "coinbase-claim", "outcome": "constructor-rejected"},
             Edit(AMOUNTS, "def checkedCoinbaseClaimAndDelta (", _CHECKED_DELTA_ADD,
                  "  let _ ← checkedSignedAdd consensus coinbaseValue (deferredContribution rules consensus height totalSubsidy)\n")),
    _neutral("nu61-double-installed-withdrawal", "funding", "funding-nu61-signed-deferred-recurrence",
             {"stage": "deferred-recurrence", "outcome": "accepted", "balances": [0, 3]},
             Edit(EXEC, ACCEPT, _DEFERRED,
                  "  let nextDeferredBalance := before.deferredValueBalance + prepared.deferredNetChange + min 0 prepared.deferredNetChange\n")),
    _neutral("nu61-output-membership", "funding", "funding-nu61-direct-payment-disbursement-occurrence-collision",
             _OK_FUNDING,
             Edit(AMOUNTS, MATCH, "  afterTransparent.isEmpty\n", "  true\n")),
    _neutral("nu61-payout-not-exactly-scheduled", "funding", "funding-nu61-no-postactivation-extra-payout",
             {"stage": "lockbox-selection", "outcome": "accepted", "disbursements": [
                 {"address": "lockbox-0", "scriptPubKey": "51", "value": 2}]},
             Edit(REWARD, "def scheduledLockboxDisbursements (", _LOCKBOX_SCHEDULE,
                  "  if activeAt consensus.activations.nu6_1 height then consensus.subsidy.lockboxDisbursements.toList else []\n")),
    _neutral("nu61-coupled-drop-lockbox-output-obligations", "funding",
             "funding-nu61-direct-payment-disbursement-occurrence-collision", _OK_FUNDING,
             Edit(REWARD, "def activeCoinbaseOutputObligations (", _OUTPUT_OBLIGATIONS,
                  "  (activeFundingPayments rules consensus height totalSubsidy).map .funding\n"),
             Edit(REWARD_SPEC, "def sourceActiveCoinbaseOutputObligations (", _SOURCE_OUTPUT_OBLIGATIONS,
                  "  (sourceActiveFundingPayments consensus height totalSubsidy).map .funding\n"),
             experiment="coupled-source-execution", proof="Zcash.Chain.Historical.LedgerProofs"),
    _neutral("nu61-orchard-restriction-start", "upgrade", "orchard-restriction-active-at-start",
             {"stage": "orchard-restriction", "outcome": "accepted", "disabled": False},
             Edit(PROFILE, "def orchardActionsDisabled (", _ORCHARD_RESTRICTION_START,
                  "  activeAt consensus.orchardRestrictionStart (height - 1) &&\n"),
             Edit(PROFILE, "def SourceOrchardRestriction (",
                  "  (∃ start, consensus.orchardRestrictionStart = some start ∧ start ≤ height) ∧\n",
                  "  (∃ start, consensus.orchardRestrictionStart = some start ∧ start ≤ height - 1) ∧\n"),
             experiment="coupled-source-execution", proof="Zcash.Validation.Historical.AdmissionProofs"),
)


NU62 = (
    _neutral("nu62-drop-orchard-length", "upgrade", "orchard-proof-length-nu62-coinbase-padded",
             {"stage": "transaction-checks", "outcome": "accept"},
             Edit(EXEC, _TX_CHECKS, _ORCHARD_LENGTH, "")),
    _neutral("nu62-delay-orchard-length-one-block", "upgrade", "orchard-proof-length-nu62-activation-short",
             {"stage": "transaction-checks", "outcome": "accept"},
             Edit(EXEC, _TX_CHECKS, _ORCHARD_LENGTH, _ORCHARD_LENGTH.replace(
                 "!selected.orchardCanonicalProofs ||", "!selected.orchardCanonicalProofs ||\n"
                 "    consensus.activations.nu6_2 = some height ||"))),
    _neutral("nu62-length-counts-only-enabled-spends", "upgrade", "orchard-proof-length-nu62-three-output-only-actions",
             {"stage": "transaction-checks", "outcome": "reject", "reason": "orchard-proof-length"},
             Edit(EXEC, _TX_CHECKS, _ORCHARD_LENGTH, """  require (!selected.orchardCanonicalProofs ||
    transaction.orchard.all fun bundle => bundle.proofLength ==
      Zcash.Pools.Orchard.Historical.canonicalProofLength
        (if bundle.enableSpends then bundle.actions.length else 0)) .orchardProofLength
""")),
    _neutral("nu62-orchard-restriction-ends-late", "upgrade", "orchard-proof-length-nu62-activation-exact",
             {"stage": "transaction-checks", "outcome": "reject", "reason": "orchard-restricted"},
             Edit(EXEC, _TX_CHECKS, _ORCHARD_RESTRICTION,
                  "  require ((!selected.orchardForbidden && consensus.activations.nu6_2 ≠ some height) ||\n"
                  "    actionCount transaction.orchard = 0) .orchardRestricted\n")),
    _neutral("nu62-history-retains-old-append-input", "transition", "transition-nu62-parent-commit-before-reset",
             {"stage": "job-planning", "outcome": "reject", "reason": "history-job-split",
              "commitmentHistoryInput": "parent-history", "appendHistoryInput": "parent-history"},
             Edit(EXEC, "def buildJobs (", "    let input := if selected.history.reset then none else state.history\n",
                  "    let input := if selected.history.reset && selected.era != .nu6_2 then none else state.history\n")),
    _neutral("nu62-history-reset-before-parent-commit", "transition", "transition-nu62-parent-commit-before-reset",
             {"stage": "job-planning", "outcome": "reject", "reason": "history-job-split",
              "commitmentHistoryInput": None, "appendHistoryInput": None},
             Edit(EXEC, "def buildJobs (", ".historyAuthCommitment 0 0 [] ByteArray.empty ByteArray.empty [] state.history]",
                  ".historyAuthCommitment 0 0 [] ByteArray.empty ByteArray.empty [] "
                  "(if selected.era == .nu6_2 && selected.history.reset then none else state.history)]")),
)


CONTEXT = (
    _neutral("transparent-parent-only-resolution", "transparent", "transparent-same-block-dependency",
             {"stage": "state-preparation", "outcome": "reject", "reason": "forward-or-missing-utxo"},
             Edit(EXEC, ORDINARY, _SPEND_RESOLUTION, _SPEND_RESOLUTION.replace("fold.utxos", "state.utxos"))),
    _neutral("transparent-resolve-forward-spend", "transparent", "transparent-forward-reference-rejected", _OK_UTXO,
             Edit(EXEC, "def applyOrdinaries (", "      let fold ← applyOrdinary state selected height time fold transaction\n",
                  """      let indexed := transactions.foldl (init := fold.utxos) fun table next =>
        (addOutputs next height false 0 table 0 next.outputs (by simpa using next.outputsBounded)).1
      let fold ← applyOrdinary state selected height time { fold with utxos := indexed } transaction
""")),
    _neutral("transparent-do-not-erase-spent", "transparent", "transparent-duplicate-use-rejected", _OK_UTXO,
             Edit(EXEC, _SPEND, "transaction (table.erase point) inputs\n", "transaction table inputs\n")),
    _neutral("transparent-mature-one-early", "transparent", "transparent-maturity-private-at-switch", _OK_UTXO,
             Edit(EXEC, _SPEND, _MATURE_CHECK, _MATURE_CHECK.replace("height then", "height + 1 then"))),
    _neutral("transparent-coupled-maturity-one-early", "transparent", "transparent-maturity-private-at-switch", _OK_UTXO,
             Edit(EXEC, _SPEND, _MATURE_CHECK, _MATURE_CHECK.replace("height then", "height + 1 then")),
             Edit("Zcash/Validation/Historical/Spec.lean", "def SourceMature (", _MATURE_SPEC, _MATURE_SPEC.replace("height\n", "height + 1\n")),
             Edit("Zcash/Validation/Historical/Proofs.lean", "theorem spendInputs_success_source (", _MATURE_SPEC,
                  _MATURE_SPEC.replace("height\n", "height + 1\n")),
             experiment="coupled-source-execution", proof="Zcash.Validation.Historical.StateInvariant"),
    _neutral("transparent-skip-unspendable-index", "transparent", "transparent-output-index-over-unspendable",
             {"stage": "state-preparation", "outcome": "accept", "createdIndices": [0, 1]},
             Edit(UTXO, "def addOutputs (", _POSITION + "\n        (by simp only [List.length_cons] at bound; omega)",
                  _POSITION.replace("(index + 1)", "(if unspendableOutput output then index else index + 1)") +
                  "\n        (by simp only [List.length_cons] at bound; split <;> omega)")),
    _neutral("transparent-drop-unspendable-value", "transparent", "transparent-output-index-over-unspendable",
             {"stage": "state-preparation", "outcome": "accept", "trackedOutputValue": "11"},
             Edit(UTXO, "def addOutputs (", _POSITION, _POSITION.replace("output.value", "(if unspendableOutput output then 0 else output.value)"))),
    _neutral("transparent-advance-created-origin-height", "transparent", "transparent-linked-coinbase-at-maturity",
             {"stage": "state-preparation", "outcome": "reject", "reason": "immature-coinbase",
              "state": "not-installed", "stateUnchanged": True, "createdIndices": [0, 2],
              "utxosCreated": [{"originHeight": 101}, {"originHeight": 101}]},
             Edit(UTXO, "def addOutputs (", "          originHeight := height\n", "          originHeight := height + 1\n")),
    _neutral("transparent-drop-created-coinbase-flag", "transparent", "transparent-linked-coinbase-one-before-maturity",
             {"stage": "state-preparation", "outcome": "accept", "spentCoinbase": False, "spentInputValue": "50"},
             Edit(UTXO, "def addOutputs (", "          coinbase\n", "          coinbase := false\n")),
    _neutral("transparent-store-wrong-surviving-value", "transparent", "transparent-output-index-over-unspendable",
             {"stage": "state-preparation", "outcome": "accept", "trackedOutputValue": "18", "createdIndices": [0, 2],
              "utxosAfter": [{"point": {"index": 0}, "output": {"value": "6"}},
                             {"point": {"index": 2}, "output": {"value": "7"}}]},
             Edit(UTXO, "def addOutputs (", "          output\n", "          output := { output with value := output.value + 1 }\n")),
    _neutral("transparent-allow-utxo-overwrite", "transparent", "transparent-existing-output-overwrite-rejected", _OK_UTXO,
             Edit(UTXO, "def noBip30Overwrite (", "    | some (point, _) => point.hash != transaction.hash\n",
                  "    | some _ => true\n")),
    Operator("upgrade-select-previous-height", "upgrade", "implementation-only", "neutral",
             "upgrade-context-at-nu6", (
        Edit(UPGRADE, "def selectAt (", "  else match eraAt consensus candidate.height with\n",
             "  else match eraAt consensus candidate.parent.height with\n"),),
        proof="Zcash.Upgrades.Historical", proof_only=True,
        proof_rejection=ProofRejection("selectAt_next", "Zcash/Upgrades/Historical.lean:228:", "unsolved goals",
                                       ("⊢ (match eraAt consensus parent", "match eraAt consensus (parent + 1)"))),
    _neutral("upgrade-ignore-v5-branch", "upgrade", "upgrade-v5-rejects-previous-branch",
             {"stage": "policy-selection", "outcome": "accept", "policy": {"branchId": "c8e71055"}},
             Edit("Zcash/Transaction/Historical.lean", "def validBranch (", "transaction.consensusBranchId = some branch",
                  "transaction.consensusBranchId.isSome")),
    _neutral("upgrade-dispatch-unsupported", "upgrade", "upgrade-nu7-false-height-no-native-dispatch",
             {"stage": "prepare", "outcome": "prepared", "nativeJobCount": 1},
             Edit(EXEC, "def workerPrepare (", "  | .error (.unsupported reason) => (worker, .unsupported reason)\n",
                  """  | .error (.unsupported reason) =>
      if reason == .nu7 then
        (worker, .prepared [baseJob state block .header 0 0 [] ByteArray.empty ByteArray.empty [] none])
      else (worker, .unsupported reason)
"""), experiment="native-boundary"),
    _neutral("history-commit-uses-reset-input", "transition", "transition-history-parent-commit-before-reset",
             {"stage": "job-planning", "outcome": "reject", "reason": "history-job-split",
              "commitmentHistoryInput": None, "appendHistoryInput": None},
             Edit(EXEC, "def buildJobs (", ".historyAuthCommitment 0 0 [] ByteArray.empty ByteArray.empty [] state.history]",
                  ".historyAuthCommitment 0 0 [] ByteArray.empty ByteArray.empty [] (if selected.history.reset then none else state.history)]")),
    _neutral("history-retain-append-input-at-reset", "transition", "transition-history-reset-append-input",
             {"stage": "job-planning", "outcome": "reject", "reason": "history-job-split",
              "commitmentHistoryInput": "parent-history", "appendHistoryInput": "parent-history"},
             Edit(EXEC, "def buildJobs (", "    let input := if selected.history.reset then none else state.history\n",
                  "    let input := state.history\n")),
    _neutral("history-reset-unrelated-deferred-state", "transition", "transition-history-reset-preserves-unrelated-state",
             {"stage": "state-installation", "outcome": "accept", "poolBalancesAfter": {"deferred": "0"}},
             Edit(EXEC, ACCEPT, "    deferredValueBalance := nextDeferredBalance\n",
                  "    deferredValueBalance := if prepared.effective.history.reset then 0 else nextDeferredBalance\n")),
)

SOURCE_DOMAIN = Operator(
    "source-admission-allow-unsupported-era", "upgrade", "source-only", "neutral",
    "upgrade-nu7-false-height-no-native-dispatch",
    (Edit("Zcash/Validation/Historical/AdmissionSpec.lean", "def SourceSupportedNext (",
          "  era ≠ .unsupportedNu7 ∧\n"
          "    match consensus.activations.nu7, consensus.nu7 with\n"
          "    | some cutoff, none => parent + 1 < cutoff\n"
          "    | _, _ => True\n",
          "  True\n"),),
    proof="Tests.HistoricalSourceDomain", proof_only=True,
    proof_rejection=ProofRejection("configuredNu7Excluded", "Tests/HistoricalSourceDomain.lean:54:",
                                   "Tactic `decide` proved that the proposition",
                                   ("¬True ∧ ¬True ∧ ¬True", "is false")),
)
LEGACY_VERSION_EXEC_CAP = Operator(
    "legacy-version-exec-cap", "transaction", "implementation-only", "execution", "legacy-raw-four",
    (Edit(TRANSACTION, "def Format.acceptsVersion (", _LEGACY_VERSION_GUARD, _LEGACY_VERSION_CAP),),
    proof="Tests.HistoricalLegacyVersionExecCap", proof_only=True,
    proof_rejection=ProofRejection(
        "legacy_version_exec_cap", "Tests/HistoricalLegacyVersionExecCap.lean:26:",
        "Tactic `decide` proved that the proposition", ("\nis false\n",)),
    source_obligation="operation:transaction:historical-version-format",
)

LEGACY_VERSION_COUPLED_CAP = Operator(
    "legacy-version-coupled-cap", "transaction", "coupled-source-execution", "source", "legacy-raw-four",
    (Edit(TRANSACTION, "def Format.acceptsVersion (", _LEGACY_VERSION_GUARD, _LEGACY_VERSION_CAP),
     Edit(SPEC, "def SourceTransactionFormat (", _LEGACY_SOURCE_GUARD, _LEGACY_SOURCE_CAP)),
    proof="Tests.HistoricalLegacyVersionCoupledCap", proof_only=True,
    proof_rejection=ProofRejection(
        "legacy_version_coupled_cap", "Tests/HistoricalLegacyVersionCoupledCap.lean:27:",
        "Application type mismatch", ("legacyAlias.version = 1 ∨ legacyAlias.version = 2",)),
    source_obligation="operation:transaction:historical-version-format",
)

_COMPACT = "Zcash/Header/Compact.lean"
_COMPACT_EXPONENT = Edit(
    _COMPACT, "def decodeCompact (", "  else if compactExponent bits > 34 then none\n",
    "  else if compactExponent bits > 32 then none\n",
)
COMPACT_EXPONENT_CONTROLS = (
    Operator(
        "compact-exec-exponent-cap", "header", "implementation-only", "execution", "compact-fitting-exponent-33",
        (_COMPACT_EXPONENT,), proof="Tests.HistoricalCompactExecCap", proof_only=True,
        proof_rejection=ProofRejection("exponent_33_decodes", "Tests/HistoricalCompactExecCap.lean:10:",
                                       "Tactic `decide` proved that the proposition", ("is false",)),
        source_obligation="operation:header:historical-compact-target",
    ),
    Operator(
        "compact-coupled-exponent-cap", "header", "coupled-source-execution", "source", "compact-fitting-exponent-33",
        (_COMPACT_EXPONENT,
         Edit(_COMPACT, "def SourceCompactTarget (", "\n  bits < 2 ^ 32 ∧\n",
              "\n  compactExponent bits ≤ 32 ∧ bits < 2 ^ 32 ∧\n")),
        proof="Tests.HistoricalCompactCoupledCap", proof_only=True,
        proof_rejection=ProofRejection("exponent_33_source_target", "Tests/HistoricalCompactCoupledCap.lean:11:",
                                       "Tactic `decide` proved that the proposition", ("is false",)),
        source_obligation="operation:header:historical-compact-target",
    ),
)


_FUNDING_EXEC_PHASE = (
    "  let phase : Int := (consensus.subsidy.postBlossomHalvingInterval : Int) -\n"
    "    fundingFirstHalvingHeight consensus\n"
)
_FUNDING_SOURCE_PHASE = "  let phase : Int := (consensus.subsidy.postBlossomHalvingInterval : Int) - first\n"


def _query_funding_first(fixed: str, active: str) -> str:
    return (
        "  let queryFirst := match consensus.nu7, consensus.activations.nu7 with\n"
        f"    | some _, some _ => {fixed}\n"
        f"    | _, _ => if {active} consensus.activations.blossom height then {fixed}\n"
        "      else consensus.subsidy.preBlossomHalvingInterval + consensus.subsidy.slowStartInterval / 2\n"
        "  let phase : Int := (consensus.subsidy.postBlossomHalvingInterval : Int) - queryFirst\n"
    )


_POST_BLOSSOM_INVERSE = (
    "consensus.subsidy.postBlossomHalvingInterval - "
    "2 * (blossom - consensus.subsidy.slowStartInterval / 2) + blossom"
)

FUNDING_PHASE_CONTROLS = (
    Operator(
        "funding-query-dependent-first-halving", "funding", "coupled-source-execution", "source",
        "funding-phase-before-blossom",
        (Edit(PROFILE, "def fundingAddressPeriod (", _FUNDING_EXEC_PHASE,
              _query_funding_first("fundingFirstHalvingHeight consensus", "activeAt")),
         Edit(REWARD_SPEC, "def sourceFundingPeriodNumerator (", _FUNDING_SOURCE_PHASE,
              _query_funding_first("first", "sourceActiveAt"))),
        proof="Tests.HistoricalFundingQueryPhase", proof_only=True,
        proof_rejection=ProofRejection("before_blossom_fixed_phase", "Tests/HistoricalFundingQueryPhase.lean:11:",
                                       "Tactic `decide` proved that the proposition", ("is false",)),
        source_obligation="operation:accounting:funding-address-period",
    ),
    Operator(
        "funding-unconditional-post-blossom-inverse", "funding", "coupled-source-execution", "source",
        "funding-late-blossom-active-rotation",
        (Edit(PROFILE, "def fundingFirstHalvingHeight (",
              "  | _, _, some blossom =>\n"
              "      if blossom < first then blossom + 2 * (first - blossom) else first\n",
              f"  | _, _, some blossom => {_POST_BLOSSOM_INVERSE}\n"),
         Edit(REWARD_SPEC, "def sourceFundingPeriodNumerator (", _FUNDING_SOURCE_PHASE,
              "  let selectedFirst : Nat := match consensus.nu7, consensus.activations.nu7, consensus.activations.blossom with\n"
              "    | some _, some _, _ => first\n"
              f"    | _, _, some blossom => {_POST_BLOSSOM_INVERSE}\n"
              "    | _, _, none => first\n"
              "  let phase : Int := (consensus.subsidy.postBlossomHalvingInterval : Int) - selectedFirst\n")),
        proof="Tests.HistoricalFundingLateBlossom", proof_only=True,
        proof_rejection=ProofRejection("late_blossom_rotates", "Tests/HistoricalFundingLateBlossom.lean:11:",
                                       "Tactic `decide` proved that the proposition", ("is false",)),
        source_obligation="operation:accounting:funding-period-index",
    ),
)


NU63_COINBASE_COUPLED = Operator(
    "nu63-coupled-omit-ironwood-coinbase", "monetary", "coupled-source-execution", "neutral",
    "upgrade-nu63-v6-at-activation",
    (Edit(AMOUNTS, COINBASE,
          "  checkedSignedSub consensus orchard (Zcash.Pools.Orchard.Historical.balance coinbase.ironwood)\n",
          "  pure orchard\n"),
     Edit("Zcash/Validation/Historical/Spec.lean", "def sourceCoinbaseOutputValue (",
          "  sourceCheckedSignedSub consensus orchard\n"
          "    (Zcash.Pools.Orchard.Historical.balance coinbase.ironwood)\n",
          "  pure orchard\n")),
    proof="Tests.HistoricalSourceDomain", proof_only=True,
    proof_rejection=ProofRejection("exactIronwoodClaim_checked", "Tests/HistoricalSourceDomain.lean:319:",
                                   "Tactic `decide` proved that the proposition",
                                   ("sourceCoinbaseOutputValue configured exactIronwoodClaim", "is false")),
)


_SPROUT_NULLIFIERS = "Zcash/Pools/Sprout/HistoricalExec.lean"
_SAPLING_NULLIFIERS = "Zcash/Pools/Sapling/HistoricalExec.lean"
_NS_SPROUT = "def addSproutNullifiers ("
_NS_SAPLING = "def addSaplingNullifiers ("
_NS_ORCHARD = "def addOrchardNullifiers ("
_NS_ORCHARD_CHECK = ("      if set.contains action.nullifier then .error .duplicateNullifier\n"
                     "      else .ok (set.insert action.nullifier action.nullifier)) set\n")
_TX_NULLIFIERS = "Zcash/Transaction/Historical.lean"
_NS_SPEC = "Zcash/Validation/Historical/Spec.lean"
_EXEC_SPROUT = "transaction.joinSplits.flatMap (fun js => [js.nullifiers.1, js.nullifiers.2])"
_EXEC_SAPLING = "transaction.saplingSpends.map Zcash.Pools.Sapling.Spend.nullifier"
_EXEC_SEPARATE = f"  noDuplicates ({_EXEC_SPROUT}) &&\n    noDuplicates ({_EXEC_SAPLING}) &&\n"
_EXEC_MERGED = f"noDuplicates (({_EXEC_SPROUT}) ++ ({_EXEC_SAPLING}))"
_SPEC_SPROUT = "transaction.joinSplits.flatMap (fun joinSplit =>\n    [joinSplit.nullifiers.1, joinSplit.nullifiers.2])"
_SPEC_SEPARATE = f"  ({_SPEC_SPROUT}).Nodup ∧\n    ({_EXEC_SAPLING}).Nodup ∧\n"
_NAMESPACE_REJECTION = {"stage": "ordered-nullifier-sequence", "outcome": "reject",
                        "ordered": {"stage": "transaction-checks", "outcome": "reject", "reason": "duplicate-nullifier"}}

PRE_NU5_NAMESPACE_MUTANT = "nullifier-merge-sprout-sapling-before-nu5"


def _nullifier_accept(*, sprout: tuple[str, ...] = (), sapling: tuple[str, ...] = (),
                      orchard: tuple[str, ...] = ()) -> dict:
    return {"stage": "ordered-nullifier-sequence", "outcome": "accept",
            "ordered": {"stage": "ordered-fold", "outcome": "accept",
                        "stateAfter": {"sprout": list(sprout), "sapling": list(sapling), "orchard": list(orchard)}}}


NULLIFIERS = (
    _neutral("nullifier-sprout-omit-membership", "transition", "nullifier-sprout-ordinary-prior-state",
             _nullifier_accept(sprout=("701", "702", "703", "704")),
             Edit(_SPROUT_NULLIFIERS, _NS_SPROUT,
                  "      if !freshNullifier nullifiers joinSplit.nullifiers.1 then .error duplicate\n", "")),
    _neutral("nullifier-sprout-omit-first-insertion", "transition", "nullifier-sprout-ordinary-duplicate-continuation",
             _nullifier_accept(sprout=("402", "403", "405")),
             Edit(_SPROUT_NULLIFIERS, _NS_SPROUT,
                  "      let nullifiers := nullifiers.insert joinSplit.nullifiers.1 joinSplit.nullifiers.1\n", "")),
    _neutral("nullifier-sapling-omit-membership", "transition", "nullifier-sapling-ordinary-prior-state",
             _nullifier_accept(sapling=("711", "712")),
             Edit(_SAPLING_NULLIFIERS, _NS_SAPLING,
                  "      if !freshNullifier nullifiers spend.nullifier then .error duplicate\n", "")),
    _neutral("nullifier-sapling-omit-insertion", "transition", "nullifier-sapling-ordinary-duplicate-continuation",
             _nullifier_accept(),
             Edit(_SAPLING_NULLIFIERS, _NS_SAPLING,
                  "      addSaplingNullifiers duplicate (nullifiers.insert spend.nullifier spend.nullifier) rest\n",
                  "      addSaplingNullifiers duplicate nullifiers rest\n")),
    _neutral("nullifier-orchard-omit-membership", "transition", "nullifier-orchard-disabled-ordinary-prior-state",
             _nullifier_accept(sapling=("1701", "1702"), orchard=("721", "722")),
             Edit(EXEC, _NS_ORCHARD, _NS_ORCHARD_CHECK,
                  "      .ok (set.insert action.nullifier action.nullifier)) set\n")),
    _neutral("nullifier-orchard-omit-insertion", "transition", "nullifier-orchard-disabled-ordinary-duplicate-continuation",
             _nullifier_accept(sapling=("1601", "1602", "1603")),
             Edit(EXEC, _NS_ORCHARD, _NS_ORCHARD_CHECK,
                  _NS_ORCHARD_CHECK.replace("(set.insert action.nullifier action.nullifier)", "set"))),
    _neutral("nullifier-share-legacy-namespace-at-nu6", "transition", "nullifier-nu6-cross-pool-same-value-separated",
             _NAMESPACE_REJECTION,
             Edit(_TX_NULLIFIERS, "def uniqueNullifiers (", _EXEC_SEPARATE,
                  f"  (if orchardApplicable then {_EXEC_MERGED} else\n"
                  f"    noDuplicates ({_EXEC_SPROUT}) && noDuplicates ({_EXEC_SAPLING})) &&\n")),
    _neutral(PRE_NU5_NAMESPACE_MUTANT, "transition", CANOPY_CROSS_POOL, _NAMESPACE_REJECTION,
             Edit(_TX_NULLIFIERS, "def uniqueNullifiers (", _EXEC_SEPARATE,
                  f"  (if orchardApplicable then\n"
                  f"    noDuplicates ({_EXEC_SPROUT}) && noDuplicates ({_EXEC_SAPLING})\n"
                  f"   else {_EXEC_MERGED}) &&\n"),
             Edit(_NS_SPEC, "def SourceNullifierDomain (", _SPEC_SEPARATE,
                  f"  (if era.hasOrchard then\n"
                  f"    ({_SPEC_SPROUT}).Nodup ∧ ({_EXEC_SAPLING}).Nodup\n"
                  f"   else (({_SPEC_SPROUT}) ++ ({_EXEC_SAPLING})).Nodup) ∧\n"),
             experiment="coupled-source-execution", proof="Zcash.Chain.Historical.LedgerProofs"),
)


_RECEIPT_GUARD = "  receipt.job = job && receipt.ok && receipt.code = .ok &&\n"
NATIVE = (
    *tuple(_neutral(f"receipt-ignore-{field.lower()}", "transition", f"transition-receipt-{field.lower()}-substitution",
                   _OK_RECEIPT, Edit(EXEC, "def successfulReceiptFor (", _RECEIPT_GUARD,
                                     _RECEIPT_GUARD.replace("receipt.job = job", f"{{ receipt.job with {field} := job.{field} }} = job")),
                   experiment="native-boundary")
           for field in ("height", "parentHash", "blockHash", "rawSha256", "profileSha256")),
    _neutral("receipt-match-kind-without-context", "transition", "transition-receipt-reordered", _OK_RECEIPT,
             Edit(EXEC, "def successfulReceiptFor (", _RECEIPT_GUARD,
                  _RECEIPT_GUARD.replace("receipt.job = job", "receipt.job.kind = job.kind")), experiment="native-boundary"),
    _neutral("receipt-ignore-foreign-transaction", "transition", "transition-receipt-foreign-job", _OK_RECEIPT,
             Edit(EXEC, "def successfulReceiptFor (", _RECEIPT_GUARD,
                  _RECEIPT_GUARD.replace("receipt.job = job", "{ receipt.job with txIndex := job.txIndex, blockHash := job.blockHash } = job")),
             experiment="native-boundary"),
    _neutral("receipt-accept-surplus-duplicate", "transition", "transition-receipt-duplicate", _OK_RECEIPT,
             Edit(EXEC, "def completeReceipts (", "  | [], [], sigops =>\n", "  | [], _, sigops =>\n"),
             Edit(EXEC, "def completeReceipts (", "  | [], _ :: _, _ => .error .receipt\n", ""),
             experiment="native-boundary"),
    _neutral("receipt-ignore-negative-primitive", "transition", "transition-receipt-negative-primitive", _OK_RECEIPT,
             Edit(EXEC, "def successfulReceiptFor (", _RECEIPT_GUARD, "  receipt.job = job &&\n"),
             experiment="native-boundary"),
    _neutral("receipt-allow-missing-work", "transition", "transition-receipt-missing", _OK_RECEIPT,
             Edit(EXEC, "def completeReceipts (", "  | [], [], sigops =>\n", "  | _, [], sigops =>\n"),
             Edit(EXEC, "def completeReceipts (", "  | _ :: _, [], _ => .error .receipt\n", ""),
             experiment="native-boundary"),
    _neutral("worker-partial-install-after-rejection", "transition", "transition-rejection-does-not-contaminate-continuation",
             {"stage": "worker-sequence", "outcome": "reject", "reason": "rejection-installed-state",
              "pending": "cleared", "stateUnchanged": False},
             Edit(EXEC, "def workerFinalize (", "  | .error reason => (.ready state none, .rejected .finalize reason)\n",
                  "  | .error reason => (.ready { state with utxos := prepared.candidateUtxos } none, .rejected .finalize reason)\n"),
             experiment="native-boundary"),
    _neutral("worker-retain-rejected-pending", "transition", "transition-rejection-does-not-contaminate-continuation",
             {"stage": "worker-sequence", "outcome": "reject", "reason": "bad-finalize-response",
              "pending": "retained", "stateUnchanged": True},
             Edit(EXEC, "def workerFinalize (", "  | .error reason => (.ready state none, .rejected .finalize reason)\n",
                  "  | .error reason => (worker, .rejected .finalize reason)\n"), experiment="native-boundary"),
)


WIRE_COUPLED_CONTROLS = (
    Operator("wire-le-coupled-big-endian", "transparent", "coupled-source-execution", "wire",
             "fixed_little_endian", (
        Edit("Zcash/Encoding/Fields/Spec.lean", "def LESpec (",
             "  cursor.Consumes next width ∧ value = littleEndianValue cursor.bytes cursor.position width\n",
             """  cursor.Consumes next width ∧ value = bigEndian cursor.bytes cursor.position width
where
  bigEndian (bytes : ByteArray) (offset : Nat) : Nat → Nat
    | 0 => 0
    | n + 1 => 256 ^ n * byteValue bytes offset + bigEndian bytes (offset + 1) n
"""),
        Edit("Zcash/Encoding/Fields/Exec.lean", "def readLEUnchecked :",
             "          | .ok (tail, next) => .ok (byte.toNat + 256 * tail, next)\n",
             "          | .ok (tail, next) => .ok (256 ^ width * byte.toNat + tail, next)\n"),),
        proof="Tests.WireEndianCoupled", proof_only=True, source_obligation="obligation:encoding:unsigned-le",
        proof_rejection=ProofRejection("fixed_little_endian", "Tests/WireEndianCoupled.lean:20:",
                                       "Tactic `decide` proved that the proposition",
                                       ("13330 = LESpec.bigEndian", "readValue = some 13330"))),
    # One shared field interpretation is used by both DerivedFrom and decode;
    # weakening it is one coupled experiment, not two independent controls.
    Operator("legacy-v1-projection-coupled-locktime", "transparent", "coupled-source-execution", "wire",
             "fixed_projected_locktime", (
        Edit("Zcash/Validation/Historical/V1ProjectionSpec.lean", "def fields (",
             "  lockTime := view.lockTime.toNat\n", "  lockTime := view.lockTime.toNat % 65_536\n"),),
        proof="Tests.WireV1ProjectionCoupled", proof_only=True,
        source_obligation="obligation:validation:legacy-v1-field-projection",
        proof_rejection=ProofRejection("fixed_projected_locktime", "Tests/WireV1ProjectionCoupled.lean:24:",
                                       "Tactic `decide` proved that the proposition",
                                       ("lockTime = 305419896", "decodedLockTime = some 305419896"))),
    Operator("header-coupled-time-bits-order", "transparent", "coupled-source-execution", "wire",
             "fixed_asymmetric_header_words", (
        Edit("Zcash/Header/Wire/Spec.lean", "def RawHeaderWireSpec (",
             "    Zcash.Encoding.Words.UInt32WireSpec afterCommitment view.time afterTime ∧\n"
             "    Zcash.Encoding.Words.UInt32WireSpec afterTime view.nBits afterBits ∧\n",
             "    Zcash.Encoding.Words.UInt32WireSpec afterCommitment view.nBits afterTime ∧\n"
             "    Zcash.Encoding.Words.UInt32WireSpec afterTime view.time afterBits ∧\n"),
        Edit("Zcash/Header/Wire/Exec.lean", "def decodePrefix (",
             "  let (time, afterTime) ← Zcash.Encoding.Words.readUInt32 afterCommitment\n"
             "  let (nBits, afterBits) ← Zcash.Encoding.Words.readUInt32 afterTime\n",
             "  let (nBits, afterTime) ← Zcash.Encoding.Words.readUInt32 afterCommitment\n"
             "  let (time, afterBits) ← Zcash.Encoding.Words.readUInt32 afterTime\n"),
        Edit("Zcash/Header/Wire/Exec.lean", "def append (",
             "  let out := Zcash.Encoding.Words.appendUInt32 out value.time\n"
             "  let out := Zcash.Encoding.Words.appendUInt32 out value.nBits\n",
             "  let out := Zcash.Encoding.Words.appendUInt32 out value.nBits\n"
             "  let out := Zcash.Encoding.Words.appendUInt32 out value.time\n"),),
        proof="Tests.WireHeaderCoupled", proof_only=True, source_obligation="obligation:header:raw-header-wire",
        proof_rejection=ProofRejection("fixed_asymmetric_header_words", "Tests/WireHeaderCoupled.lean:22:",
                                       "Tactic `decide` proved that the proposition",
                                       ("decodedTimeAndBits = some (305419896, 486604799)",))),
    # Both the source field interpretation and the executor share this restriction.
    Operator("v1-block-projection-coupled-extent", "transparent", "coupled-source-execution", "wire",
             "fixed_block_tx_extents", (
        Edit("Zcash/Validation/Historical/V1BlockProjectionSpec.lean", "def restrictedCursor (",
             "  { view.cursor with limit := view.span.stop }\n", "  view.cursor\n"),),
        proof="Tests.WireV1BlockCoupled", proof_only=True,
        source_obligation="obligation:validation:all-v1-block-projection",
        proof_rejection=ProofRejection("fixed_block_tx_extents", "Tests/WireV1BlockCoupled.lean:40:",
                                       "Tactic `decide` proved that the proposition",
                                       ("transactionBindings = some [(2578, 10), (2612, 10)]",))),
    Operator("sprout-joinsplit-coupled-vpub-order", "transparent", "coupled-source-execution", "wire",
             "fixed_vpub_association", (
        Edit("Zcash/Pools/Sprout/Wire/Spec.lean", "def ViewWireSpec (",
             "    UInt64WireSpec cursor view.vpubOld afterOld ∧\n"
             "    UInt64WireSpec afterOld view.vpubNew afterNew ∧\n",
             "    UInt64WireSpec cursor view.vpubNew afterOld ∧\n"
             "    UInt64WireSpec afterOld view.vpubOld afterNew ∧\n"),
        Edit("Zcash/Pools/Sprout/Wire/Exec.lean", "def read (",
             "  let (vpubOld, afterOld) ← readUInt64 cursor\n"
             "  let (vpubNew, afterNew) ← readUInt64 afterOld\n",
             "  let (vpubNew, afterOld) ← readUInt64 cursor\n"
             "  let (vpubOld, afterNew) ← readUInt64 afterOld\n"),
        Edit("Zcash/Pools/Sprout/Wire/Exec.lean", "def append (",
             "  let out := Zcash.Pools.Sprout.Fields.append out value.scalarFields\n",
             "  let scalars := value.scalarFields\n"
             "  let out := Zcash.Pools.Sprout.Fields.append out\n"
             "    { scalars with vpubOld := scalars.vpubNew, vpubNew := scalars.vpubOld }\n"),),
        proof="Tests.WireSproutCoupled", proof_only=True, source_obligation="obligation:sprout:bctv14-wire",
        proof_rejection=ProofRejection("fixed_vpub_association", "Tests/WireSproutCoupled.lean:19:",
                                       "Tactic `decide` proved that the proposition",
                                       ("publicValues = some (4660, 22136)",))),
    Operator("effective-v2-coupled-unconditional-auth", "transparent", "coupled-source-execution", "wire",
             "fixed_zero_count_endpoint", (
        Edit("Zcash/Transaction/JoinSplitAuthorization/Spec.lean", "def AuthorizationOptionWireSpec (",
             "  | [], none => next = cursor\n"
             "  | _ :: _, some tail => AuthorizationWireSpec cursor tail next\n"
             "  | _, _ => False\n",
             "  | [], some tail | _ :: _, some tail => AuthorizationWireSpec cursor tail next\n"
             "  | _, none => False\n"),
        Edit("Zcash/Transaction/JoinSplitAuthorization/Exec.lean", "def readAuthorizationOption (",
             "  if joinSplits.isEmpty then\n"
             "    pure (none, cursor)\n"
             "  else\n"
             "    let (tail, next) ← readAuthorization cursor\n"
             "    pure (some tail, next)\n",
             "  let (tail, next) ← readAuthorization cursor\n"
             "  pure (some tail, next)\n"),),
        proof="Tests.WireEffectiveV2Coupled", proof_only=True,
        source_obligation="obligation:transaction:effective-v2-wire",
        proof_rejection=ProofRejection("fixed_zero_count_endpoint", "Tests/WireEffectiveV2Coupled.lean:17:",
                                       "Tactic `decide` proved that the proposition",
                                       ("endsAfterZeroCount = true",))),
    Operator("v3-coupled-lock-expiry-order", "transparent", "coupled-source-execution", "wire",
             "fixed_lock_expiry_association", (
        Edit("Zcash/Transaction/V3/Spec.lean", "def ViewWireSpec (",
             "    Zcash.Encoding.Words.UInt32WireSpec afterOutputs view.lockTime afterLockTime ∧\n"
             "    view.expiryStart = afterLockTime.position ∧\n"
             "    Zcash.Encoding.Words.UInt32WireSpec afterLockTime view.expiryHeight afterExpiry ∧\n",
             "    Zcash.Encoding.Words.UInt32WireSpec afterOutputs view.expiryHeight afterLockTime ∧\n"
             "    view.expiryStart = afterOutputs.position ∧\n"
             "    Zcash.Encoding.Words.UInt32WireSpec afterLockTime view.lockTime afterExpiry ∧\n"),
        Edit("Zcash/Transaction/V3/Exec.lean", "def decodeSelected (",
             "  let (lockTime, afterLockTime) ← liftFieldError (Words.readUInt32 afterOutputs)\n"
             "  let (expiryHeight, afterExpiry) ← liftFieldError (Words.readUInt32 afterLockTime)\n",
             "  let (expiryHeight, afterLockTime) ← liftFieldError (Words.readUInt32 afterOutputs)\n"
             "  let (lockTime, afterExpiry) ← liftFieldError (Words.readUInt32 afterLockTime)\n"),
        Edit("Zcash/Transaction/V3/Exec.lean", "def decodeSelected (",
             "      expiryStart := afterLockTime.position\n",
             "      expiryStart := afterOutputs.position\n"),
        Edit("Zcash/Transaction/V3/Exec.lean", "def append (",
             "  let out := Words.appendUInt32 out value.lockTime\n"
             "  let out := Words.appendUInt32 out value.expiryHeight\n",
             "  let out := Words.appendUInt32 out value.expiryHeight\n"
             "  let out := Words.appendUInt32 out value.lockTime\n"),),
        proof="Tests.WireV3Coupled", proof_only=True,
        source_obligation="obligation:transaction:overwinter-v3-wire",
        proof_rejection=ProofRejection("fixed_lock_expiry_association", "Tests/WireV3Coupled.lean:18:",
                                       "Tactic `decide` proved that the proposition",
                                       ("scalarAssociation = some (4660, 22136)",))),
    Operator("v4-coupled-empty-sapling-balance", "transparent", "coupled-source-execution", "wire",
             "fixed_empty_sapling_signed_balance", (
        Edit("Zcash/Transaction/V4/Spec.lean", "def BodyWireSpec (",
             "    I64Spec afterExpiry view.saplingBalance afterBalance ∧\n",
             "    (∃ rawBalance, I64Spec afterExpiry rawBalance afterBalance ∧\n"
             "      view.saplingBalance = if view.spends.isEmpty && view.saplingOutputs.isEmpty then 0 else rawBalance) ∧\n"),
        Edit("Zcash/Transaction/V4/Exec.lean", "def readBody (",
             "  pure ({ cursor := origin, span :=",
             "  let saplingBalance := if spends.isEmpty && saplingOutputs.isEmpty then 0 else saplingBalance\n"
             "  pure ({ cursor := origin, span :="),
        Edit("Zcash/Transaction/V4/Exec.lean", "def append (",
             "  let out := appendI64 out value.saplingBalance\n",
             "  let balance := if value.spends.isEmpty && value.saplingOutputs.isEmpty then 0 else value.saplingBalance\n"
             "  let out := appendI64 out balance\n"),),
        proof="Tests.WireV4Coupled", proof_only=True, source_obligation="obligation:transaction:sapling-v4-wire",
        proof_rejection=ProofRejection("fixed_empty_sapling_signed_balance", "Tests/WireV4Coupled.lean:20:",
                                       "Tactic `decide` proved that the proposition",
                                       ("observedBalance = some (-513, false)",))),
    Operator("v4-coupled-binding-by-joinsplits", "transparent", "coupled-source-execution", "wire",
             "fixed_independent_binding_authorization", (
        Edit("Zcash/Transaction/V4/Spec.lean", "def BodyWireSpec (",
             "    BindingWireSpec (decide (view.spends.length + view.saplingOutputs.length ≠ 0))\n",
             "    BindingWireSpec (decide (view.joinSplits.length ≠ 0))\n"),
        Edit("Zcash/Transaction/V4/Spec.lean", "def Value.WellFormed (",
             "  BindingWellFormed (decide (value.spends.length + value.saplingOutputs.length ≠ 0)) value.bindingSig\n",
             "  BindingWellFormed (decide (value.joinSplits.length ≠ 0)) value.bindingSig\n"),
        Edit("Zcash/Transaction/V4/Exec.lean", "@[inline] def readTails (",
             "  let (bindingSig, next) ← readBinding saplingPresent afterAuthorization\n",
             "  let (bindingSig, next) ← readBinding (!joinSplits.isEmpty) afterAuthorization\n"),
        Edit("Zcash/Transaction/V4/Exec.lean", "def append (",
             "  appendBinding out value.bindingSig\n",
             "  appendBinding out (if value.joinSplits.isEmpty then none else value.bindingSig)\n"),),
        proof="Tests.WireV4Coupled", proof_only=True, source_obligation="obligation:transaction:sapling-v4-wire",
        proof_rejection=ProofRejection("fixed_independent_binding_authorization", "Tests/WireV4Coupled.lean:71:",
                                       "Tactic `decide` proved that the proposition",
                                       ("completeSaplingAuthorization = true",
                                        "completeJoinSplitAuthorization = true"))),
    Operator("v4-coupled-binding-by-joinsplits-handoff", "transparent", "coupled-source-execution", "wire",
             "fixed_independent_binding_authorization", (
        Edit("Zcash/Transaction/V4/Spec.lean", "def BodyWireSpec (",
             "    BindingWireSpec (decide (view.spends.length + view.saplingOutputs.length ≠ 0))\n",
             "    BindingWireSpec (decide (view.joinSplits.length ≠ 0))\n"),
        Edit("Zcash/Transaction/V4/Spec.lean", "def Value.WellFormed (",
             "  BindingWellFormed (decide (value.spends.length + value.saplingOutputs.length ≠ 0)) value.bindingSig\n",
             "  BindingWellFormed (decide (value.joinSplits.length ≠ 0)) value.bindingSig\n"),
        Edit("Zcash/Transaction/V4/Exec.lean", "def readBody (",
             "    readTails (!spends.isEmpty || !saplingOutputs.isEmpty) joinSplits afterJoinSplits\n",
             "    readTails (!joinSplits.isEmpty) joinSplits afterJoinSplits\n"),
        Edit("Zcash/Transaction/V4/Exec.lean", "def append (",
             "  appendBinding out value.bindingSig\n",
             "  appendBinding out (if value.joinSplits.isEmpty then none else value.bindingSig)\n"),),
        proof="Tests.WireV4Coupled", proof_only=True, source_obligation="obligation:transaction:sapling-v4-wire",
        proof_rejection=ProofRejection("fixed_independent_binding_authorization", "Tests/WireV4Coupled.lean:71:",
                                       "Tactic `decide` proved that the proposition",
                                       ("completeSaplingAuthorization = true",
                                        "completeJoinSplitAuthorization = true"))),
    Operator("pre-v5-coupled-single-sha", "transparent", "coupled-source-execution", "wire",
             "fixed_two_raw_sha_applications", (
        Edit("Zcash/Transaction/Identity/PreV5/Spec.lean", "def Identity (",
             "    first = sha bytes ∧ second = sha first.val ∧ Hash32.ofWireBytes second.val = some id\n",
             "    first = sha bytes ∧ second = first ∧ Hash32.ofWireBytes second.val = some id\n"),
        Edit("Zcash/Transaction/Identity/PreV5/Spec.lean", "def doubleDigest (",
             "  sha (sha bytes).val\n", "  sha bytes\n"),),
        proof="Tests.WirePreV5IdentityCoupled", proof_only=True, source_obligation="obligation:transaction:pre-v5-identity",
        proof_rejection=ProofRejection("fixed_two_raw_sha_applications", "Tests/WirePreV5IdentityCoupled.lean:18:",
                                       "Tactic `decide` proved that the proposition",
                                       ("observedWire =",))),
    Operator("transaction-merkle-coupled-early-pair", "transparent", "coupled-source-execution", "wire",
             "early_equal_siblings_not_mutation", (
        Edit("Zcash/Commitments/TransactionMerkle/Spec.lean", "def finalRealPair? ",
             "  | _ :: _ :: nodes => finalRealPair? nodes\n",
             "  | left :: right :: nodes =>\n"
             "    if left == right then some (left, right) else finalRealPair? nodes\n"),
        Edit("Zcash/Commitments/TransactionMerkle/Exec.lean", "def mutationAt ",
             "  | _ :: _ :: nodes => mutationAt nodes\n",
             "  | left :: right :: nodes => left == right || mutationAt nodes\n"),),
        proof="Tests.WireTransactionMerkleCoupled", proof_only=True,
        source_obligation="obligation:inherited:historical-tail-mutation",
        proof_rejection=ProofRejection("early_equal_siblings_not_mutation", "Tests/WireTransactionMerkleCoupled.lean:19:",
                                       "Tactic `decide` proved that the proposition",
                                       ("observedEarlySiblings = false",))),
    Operator("zip143-coupled-raw-word", "transparent", "coupled-source-execution", "wire",
             "fixed_full_raw_word", (
        Edit("Zcash/Transaction/SignatureDigest/V3/Spec.lean", "def FinalMessage (",
             "      UInt32Bytes context.rawHashType rawHashType ∧\n",
             "      UInt32Bytes (context.rawHashType &&& 0x9f) rawHashType ∧\n"),
        Edit("Zcash/Transaction/SignatureDigest/V3/Exec.lean", "def appendRawHashType (",
             "  appendUInt32 out rawHashType\n",
             "  appendUInt32 out (rawHashType &&& 0x9f)\n"),),
        proof="Tests.V3SignatureDigestCoupled", proof_only=True,
        source_obligation="obligation:transaction:v3-signature-digest",
        proof_rejection=ProofRejection("fixed_full_raw_word", "Tests/V3SignatureDigestCoupled.lean:29:",
                                       "Tactic `decide` proved that the proposition", ("observedRawWord =",))),
    Operator("zip143-coupled-empty-component", "transparent", "coupled-source-execution", "wire",
             "fixed_enabled_empty", (
        Edit("Zcash/Transaction/SignatureDigest/V3/Spec.lean", "def SelectedOutputMessage (",
             "    OutputsMessage view bytes\n", "    view.outputs ≠ [] ∧ OutputsMessage view bytes\n"),
        Edit("Zcash/Transaction/SignatureDigest/V3/Exec.lean", "def outputsActive (",
             "  else\n    true\n", "  else\n    !view.outputs.isEmpty\n"),),
        proof="Tests.V3SignatureDigestCoupled", proof_only=True,
        source_obligation="obligation:transaction:v3-signature-digest",
        proof_rejection=ProofRejection("fixed_enabled_empty", "Tests/V3SignatureDigestCoupled.lean:36:",
                                       "Tactic `decide` proved that the proposition", ("observedEnabledEmpty =",))),
    Operator("zip143-coupled-joinsplit-key", "transparent", "coupled-source-execution", "wire",
             "fixed_joinsplit_key", (
        Edit("Zcash/Transaction/SignatureDigest/V3/Spec.lean", "def JoinSplitsMessage (",
             "      OrderedJoin (descriptions ++ [publicKey]) bytes\n",
             "      OrderedJoin descriptions bytes\n"),
        Edit("Zcash/Transaction/SignatureDigest/V3/Exec.lean", "def joinSplitsMessage (",
             "  | some authorization => descriptions.fastAppend (authorization.publicKey.extract view.bytes)\n",
             "  | some _ => descriptions\n"),),
        proof="Tests.V3SignatureDigestCoupled", proof_only=True,
        source_obligation="obligation:transaction:v3-signature-original-fields",
        proof_rejection=ProofRejection("fixed_joinsplit_key", "Tests/V3SignatureDigestCoupled.lean:51:",
                                       "Tactic `decide` proved that the proposition", ("observedJoinSplitKey =",))),
    Operator("zip243-coupled-spend-signature", "transparent", "coupled-source-execution", "wire",
             "fixed_spend_commitment", (
        Edit("Zcash/Transaction/SignatureDigest/V4/Spec.lean", "inductive SaplingSpendFields ",
             "      bytes = view.bytes.extract spend.span.start (spend.span.stop - 64) →\n",
             "      bytes = view.bytes.extract spend.span.start spend.span.stop →\n"),
        Edit("Zcash/Transaction/SignatureDigest/V4/Exec.lean", "def saplingSpendsMessage (",
             "    (view.bytes.extract spend.span.start (spend.span.stop - Zcash.Pools.Sapling.WireV4.Spend.spendAuthSigBytes)))\n",
             "    (view.bytes.extract spend.span.start spend.span.stop))\n"),),
        proof="Tests.V4SignatureDigestCoupled", proof_only=True,
        source_obligation="obligation:transaction:v4-signature-original-fields",
        proof_rejection=ProofRejection("fixed_spend_commitment", "Tests/V4SignatureDigestCoupled.lean:38:",
                                       "Tactic `decide` proved that the proposition", ("observedSpend =",))),
    Operator("zip243-coupled-shielded-mode", "transparent", "coupled-source-execution", "wire",
             "fixed_shielded_under_none", (
        Edit("Zcash/Transaction/SignatureDigest/V4/Spec.lean", "def ComponentSelection (",
             "  (if view.joinSplits.isEmpty then joinSplits = zero\n"
             "    else ∃ bytes, JoinSplitsMessage view bytes ∧ joinSplits = hash joinSplitsPersonalization bytes) ∧\n"
             "  (if view.spends.isEmpty then saplingSpends = zero\n"
             "    else ∃ bytes, SaplingSpendsMessage view bytes ∧\n"
             "      saplingSpends = hash saplingSpendsPersonalization bytes) ∧\n"
             "  (if view.saplingOutputs.isEmpty then saplingOutputs = zero\n",
             "  (if view.joinSplits.isEmpty || isNone context.rawHashType then joinSplits = zero\n"
             "    else ∃ bytes, JoinSplitsMessage view bytes ∧ joinSplits = hash joinSplitsPersonalization bytes) ∧\n"
             "  (if view.spends.isEmpty || isNone context.rawHashType then saplingSpends = zero\n"
             "    else ∃ bytes, SaplingSpendsMessage view bytes ∧\n"
             "      saplingSpends = hash saplingSpendsPersonalization bytes) ∧\n"
             "  (if view.saplingOutputs.isEmpty || isNone context.rawHashType then saplingOutputs = zero\n"),
        Edit("Zcash/Transaction/SignatureDigest/V4/Exec.lean", "def componentMessages (",
             "  let joinSplits := if view.joinSplits.isEmpty then []\n"
             "    else [(.joinSplits, joinSplitsPersonalization, joinSplitsMessage view)]\n"
             "  let spends := if view.spends.isEmpty then []\n"
             "    else [(.saplingSpends, saplingSpendsPersonalization, saplingSpendsMessage view)]\n"
             "  let saplingOutputs := if view.saplingOutputs.isEmpty then []\n",
             "  let joinSplits := if view.joinSplits.isEmpty || isNone context.rawHashType then []\n"
             "    else [(.joinSplits, joinSplitsPersonalization, joinSplitsMessage view)]\n"
             "  let spends := if view.spends.isEmpty || isNone context.rawHashType then []\n"
             "    else [(.saplingSpends, saplingSpendsPersonalization, saplingSpendsMessage view)]\n"
             "  let saplingOutputs := if view.saplingOutputs.isEmpty || isNone context.rawHashType then []\n"),
        Edit("Zcash/Transaction/SignatureDigest/V4/Exec.lean", "def assembleFinalMessage (",
             "  let (joinSplits, remaining) ← takeComponent (!view.joinSplits.isEmpty) remaining\n"
             "  let (spends, remaining) ← takeComponent (!view.spends.isEmpty) remaining\n"
             "  let (saplingOutputs, remaining) ← takeComponent (!view.saplingOutputs.isEmpty) remaining\n",
             "  let (joinSplits, remaining) ← takeComponent (!(view.joinSplits.isEmpty || isNone context.rawHashType)) remaining\n"
             "  let (spends, remaining) ← takeComponent (!(view.spends.isEmpty || isNone context.rawHashType)) remaining\n"
             "  let (saplingOutputs, remaining) ← takeComponent (!(view.saplingOutputs.isEmpty || isNone context.rawHashType)) remaining\n"),),
        proof="Tests.V4SignatureDigestCoupled", proof_only=True,
        source_obligation="obligation:transaction:v4-signature-digest",
        proof_rejection=ProofRejection("fixed_shielded_under_none", "Tests/V4SignatureDigestCoupled.lean:53:",
                                       "Tactic `decide` proved that the proposition", ("observedShielded =",))),
    Operator("zip243-coupled-zero-balance", "transparent", "coupled-source-execution", "wire",
             "fixed_signed_balance", (
        Edit("Zcash/Transaction/SignatureDigest/V4/Spec.lean", "def FinalMessage (",
             "      I64Bytes view.saplingBalance balance ∧\n", "      I64Bytes 0 balance ∧\n"),
        Edit("Zcash/Transaction/SignatureDigest/V4/Exec.lean", "def finalPrefix (",
             "  let out := appendI64 out view.saplingBalance\n", "  let out := appendI64 out 0\n"),),
        proof="Tests.V4SignatureDigestCoupled", proof_only=True,
        source_obligation="obligation:transaction:v4-signature-digest",
        proof_rejection=ProofRejection("fixed_signed_balance", "Tests/V4SignatureDigestCoupled.lean:62:",
                                       "Tactic `decide` proved that the proposition", ("observedBalance =",))),
    Operator("zip243-coupled-joinsplit-key", "transparent", "coupled-source-execution", "wire",
             "fixed_joinsplit_commitment", (
        Edit("Zcash/Transaction/SignatureDigest/V4/Spec.lean", "def JoinSplitsMessage (",
             "      OrderedJoin (descriptions ++ [publicKey]) bytes\n",
             "      OrderedJoin descriptions bytes\n"),
        Edit("Zcash/Transaction/SignatureDigest/V4/Exec.lean", "def joinSplitsMessage (",
             "  | some authorization => descriptions.fastAppend (authorization.publicKey.extract view.bytes)\n",
             "  | some _ => descriptions\n"),),
        proof="Tests.V4SignatureDigestCoupled", proof_only=True,
        source_obligation="obligation:transaction:v4-signature-original-fields",
        proof_rejection=ProofRejection("fixed_joinsplit_commitment", "Tests/V4SignatureDigestCoupled.lean:67:",
                                       "Tactic `decide` proved that the proposition", ("observedJoinSplit =",))),
)
