# Historical NU6.3 proof boundary

The configured activation is H420 and this legacy profile's first unsupported successor is H480 because it has no NU7 opt-in parameters. Public NU7 cutoffs are H3,543,405 (Mainnet) and H4,465,026 (Testnet). These public numbers are parameter-initialization results, not accepted public ancestry. Sources: Zebra `534549fe6b4c851b4785515fd03380cbea9e1a23`, ZIP tree `1c3631b99d521c45e5fac7eb2c9acb8621d2b525`, Lean `v4.35.0`, Rust `1.91.0`. The retained H0–419 index SHA-256 is `f92eed3586dc37b443615d985f2a84f944d52479512e3098e6e223a77ed77ce5`.

## Kernel-checked statements

Namespaces are opened below to shorten types. The statements are the output of `#check` on the definitions in [`Domain.lean`](../lean/Zcash/Chain/Historical/Domain.lean), [`OrchardEffects.lean`](../lean/Zcash/Validation/Historical/OrchardEffects.lean), [`AdmissionProofs.lean`](../lean/Zcash/Validation/Historical/AdmissionProofs.lean), [`CompletionProofs.lean`](../lean/Zcash/Validation/Historical/CompletionProofs.lean), and [`LedgerProofs.lean`](../lean/Zcash/Chain/Historical/LedgerProofs.lean).

```lean
noSourceAdmission_atOrAfterNu7 {state : State} {block : Block}
  {receivedAt : Nat} {era : Era} {fees deferredNetChange totalSubsidy nextNsm : Int} {cutoff : Nat}
  (scheduled : state.profile.consensus.activations.nu7 = some cutoff)
  (legacy : state.profile.consensus.nu7 = none)
  (atOrAfter : cutoff ≤ state.height + 1) :
  ¬ SourceBlockAdmission state block receivedAt era fees deferredNetChange totalSubsidy nextNsm

noSourceTransition_atOrAfterNu7 {before after : State} {block : Block}
  {receivedAt : Nat} {receipts : List Receipt} {cutoff : Nat}
  (scheduled : before.profile.consensus.activations.nu7 = some cutoff)
  (legacy : before.profile.consensus.nu7 = none)
  (atOrAfter : cutoff ≤ before.height + 1) :
  ¬ SourceBlockTransition before block receivedAt receipts after

noSourceRawTransition_atOrAfterNu7 {primitives : HistoricalPrimitives} {raw : ByteArray}
  {before after : State} {block : Block} {receivedAt : Nat} {receipts : List Receipt}
  {cutoff : Nat} (scheduled : before.profile.consensus.activations.nu7 = some cutoff)
  (legacy : before.profile.consensus.nu7 = none)
  (atOrAfter : cutoff ≤ before.height + 1) :
  ¬ SourceRawBlockTransition primitives raw before block receivedAt receipts after

SourceAcceptedHistory.beforeNu7 {primitives : HistoricalPrimitives} {state : State}
  {cutoff : Nat} (history : SourceAcceptedHistory primitives state)
  (scheduled : state.profile.consensus.activations.nu7 = some cutoff)
  (legacy : state.profile.consensus.nu7 = none) (positive : 0 < cutoff) :
  state.height < cutoff

prepareBlock_success_admission (state : State) (block : Block) (receivedAt : Nat)
  (prepared : Prepared) (accepted : prepareBlock state block receivedAt = Except.ok prepared) :
  SourceBlockAdmission state block receivedAt prepared.era prepared.feeTotal prepared.deferredNetChange

acceptPrepared_success_installed_pool_amounts (prepared : Prepared) (completion : Completion)
  (after : State) (accepted : acceptPrepared prepared completion = Except.ok after) :
  SourceInstalledPoolAmounts prepared

acceptPrepared_success_ironwood (prepared : Prepared) (completion : Completion) (after : State)
  (accepted : acceptPrepared prepared completion = Except.ok after) :
  SourceIronwoodEffects prepared completion after ∧
    0 ≤ prepared.before.ironwood.valueBalance + prepared.ironwoodDelta ∧
      prepared.before.ironwood.valueBalance + prepared.ironwoodDelta ≤
        prepared.before.profile.consensus.subsidy.maxMoney

SourcePreparedStep.orchard_nonincrease {before : State} {block : Block}
  {receivedAt : Nat} {prepared : Prepared} {receipts : List Receipt} {after : State}
  (step : SourcePreparedStep before block receivedAt prepared receipts after)
  (postNu6_3 : prepared.era.hasIronwood = true) :
  after.orchard.valueBalance ≤ before.orchard.valueBalance

SourcePreparedStep.ledgerDelta {before : State} {block : Block} {receivedAt : Nat}
  {prepared : Prepared} {receipts : List Receipt} {after : State}
  (step : SourcePreparedStep before block receivedAt prepared receipts after) :
  SourceLedgerDelta before block prepared.feeTotal after

SourceGenesisState (profile : Profile) (block : Block) (state : State) : Prop
GenesisOrigin (profile : Profile) (block : Block) (state : State) : Prop

initializeGenesis_success_origin (profile : Profile) (block : Block)
  (receipt : Receipt) (state : State)
  (accepted : initializeGenesis profile block receipt = Except.ok state) :
  GenesisOrigin profile block state

GenesisOrigin.trackedLedgerValue_zero {profile : Profile} {block : Block} {state : State}
  (origin : GenesisOrigin profile block state) : trackedLedgerValue state = 0

SourceAcceptedHistory.monetary_sound (primitives : HistoricalPrimitives) (state : State)
  (history : SourceAcceptedHistory primitives state) :
  state.deferredValueBalance = scheduledTotal (sourceDeferredNetChange state.profile.consensus) state.height ∧
    ∃ losses, losses.length = state.height ∧ (∀ (loss : Int), loss ∈ losses → 0 ≤ loss) ∧
      trackedLedgerValue state =
        scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height - losses.sum

interpretedExecutionHistory_monetary_sound (primitives : HistoricalPrimitives) (state : State)
  (observed : InterpretedExecutionHistory primitives state) :
  SourceAcceptedHistory primitives state ∧
    state.deferredValueBalance = scheduledTotal (sourceDeferredNetChange state.profile.consensus) state.height ∧
      ∃ losses, losses.length = state.height ∧ (∀ (loss : Int), loss ∈ losses → 0 ≤ loss) ∧
        trackedLedgerValue state =
          scheduledTotal (sourceBlockSubsidy state.profile.consensus) state.height - losses.sum
```

`GenesisOrigin` fixes the profile, height zero, genesis identity and parent, and valid deployment. [`SourceGenesisState`](../lean/Zcash/Validation/Historical/Spec.lean) fixes the header record and compact-target work, UTXOs, trees and exact initial anchor maps, nullifier sets, active flags, history, all six balances, and the single genesis prefix entry without calling `genesisState` or `initializeGenesis`. The reviewed baseline allowed transparent value to be replaced by any integer; this was a source-history weakness, not a new executable verdict.

The local zero theorem uses only source genesis. The source-history monetary result composes the step ledger theorem with the independently specified installation of deferred change; the interpreted execution theorem is its refinement corollary. The integrity contract binds the production declarations to their elaborated dependencies. For each registered genesis omission, Lean checks the legitimate state on both sources, the exact refutation on the baseline, and the exact countermodel on the mutant. The audit allows only `propext`, `Classical.choice`, and `Quot.sound` and excludes interpreted genesis and executor dependencies. The unchanged negative theorem's expected failure is additional evidence; it cannot substitute for the compiled countermodel.

`beforeNu7` requires positivity for the separately initialized genesis case and applies only when the scheduled profile has no NU7 parameter object. Opt-in NU7 statements, their native premises, and their configured witness matrix are documented separately in the [current NU7 boundary](nu7-proof-boundary.md). The ledger-step result needs only the source certificate: its supported era, checked coinbase trace, ordered effects, pool installations, and deferred change are not independent assumptions. Orchard nonincrease uses the era carried by that certificate, no Orchard coinbase, and nonnegative Orchard transaction balances.

`SourceIronwoodEffects` installs only the bound Ironwood append result, inserts Ironwood nullifiers in their own namespace, and preserves inactive Ironwood. `trackedLedgerValue` contains transparent value (including unspendable outputs), Sprout, Sapling, Orchard, Ironwood, and deferred. The checked coinbase trace uses `Q = T - vS - vO - vI` before the signed deferred change; the exact claim is not a replacement for those arithmetic checks.

The interpreted-history result assumes canonical parsing and faithful projection, bound script/proof/signature and recovery results, note-tree and history operations, and hash/commitment correctness through `HistoricalPrimitives` and `InterpretedExecutionHistory`. These are ordinary theorem premises, not Lean axioms. The ZIP 229 V5 wording discrepancy does not remove either historical input/output presence check; the separately recorded deferred-debit ordering discrepancy still depends on the reserve invariant. See the generated [coverage view](consensus-coverage.md) for the obligation, test, and discrepancy inventory. General wallet recovery is outside this boundary; historical NU7 execution is covered only by the separate opt-in boundary.
